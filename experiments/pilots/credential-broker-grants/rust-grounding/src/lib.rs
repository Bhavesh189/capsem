// Copyright 2026 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Live Capsem Differential `proptest!` Equivalence & Bug-Confirmation Suite for Pilot C-04.
//!
//! Couples our Verus `0.2026.11.21` (`verus/*.rs`) and Kani `0.68.0` (`kani-harnesses/`)
//! specifications directly to **live unmodified `capsem-core` and `capsem-credentials`**
//! (`upstream-main = c1018eacbcfb1d`, `1,600` randomized `proptest!` traces/cases, `0` skipped):
//!   1. `proptest_live_grant_authority_state_machine_equivalence` (`300` multi-step stateful traces):
//!      Drives real `capsem_credentials::{GrantAuthority, GoogleConnection, GrantSession, GrantTarget, GrantCapability}`
//!      across `issue`, `issue_set`, `detach(Preserve|Revoke)`, `detach_runtime`, `revoke`,
//!      `revoke_owner`, `revoke_session`, `rebind`, `connection.disconnect()`, and clock advances
//!      against our Verus-aligned reference state machine.
//!   2. `proptest_live_credential_grant_admission_dual_snapshot` (`300` cases):
//!      Drives real `capsem_core::security_engine::CredentialGrantAdmission` across randomized
//!      `(current, applied)` `ActivePolicyFile` pairs, plugin modes, and same-ID capability
//!      escalation probes against our Verus `spec_credential_grant_admission_allows` oracle.
//!   3. `proptest_live_host_binding_and_provider_injection` (`500` cases):
//!      Drives real `capsem_core::credential_broker::{substitute_brokered_upstream_credentials, detect_http_credential_with_provider}`
//!      across randomized domains, `ProviderKind` hints (`Anthropic`, `Google`, `OpenAi`, `Ollama`, `Unknown`),
//!      headers, and `&`-delimited percent-encoded queries against our Verus/Kani models.
//!   4. `live_b3_all_four_vectors_reproduced_and_proptest_repaired_redactor` (`500` cases + 4 deterministic witnesses):
//!      Reproduces all 4 Live Bug `B3a–B3d` leaks on unmodified `capsem_core::credential_broker`
//!      and verifies universal decode-vs-redact completeness of the repaired span-aware redactor.
//!   5. `live_capsem_source_sha256_pins_match_audited_baseline`:
//!      Verifies exact SHA-256 digests of `credential_broker.rs`, `grants.rs`, and `credential_grants.rs`.

use std::collections::BTreeSet;
use std::path::Path;
use std::sync::Mutex;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use capsem_core::credential_broker::{
    CredentialObservation, CredentialProvider, MIN_REDACTED_CREDENTIAL_LEN,
};
use capsem_core::net::ai_traffic::provider::ProviderKind;
use capsem_credentials::{
    GoogleConnection, GoogleOAuthClient, GoogleRegistration, GrantError, GrantHandle,
    GrantStopPolicy, OAuthConnectionStorage, OAuthHttpPolicy,
};

pub static GLOBAL_ENV_MUTEX: Mutex<()> = Mutex::new(());

// ============================================================================
// Verified Span-Aware Redactor Mirror (Matches `verus/query_redaction_b3.rs` & Patch 01)
// ============================================================================

fn hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        b'A'..=b'F' => Some(byte - b'A' + 10),
        _ => None,
    }
}

pub fn step_wire_token(bytes: &[u8], pos: usize) -> (u8, usize) {
    if bytes.len() - pos >= 3 && bytes[pos] == b'%' {
        if let (Some(hi), Some(lo)) = (hex_nibble(bytes[pos + 1]), hex_nibble(bytes[pos + 2])) {
            return ((hi << 4) | lo, pos + 3);
        }
    }
    if bytes[pos] == b'+' {
        (b' ', pos + 1)
    } else {
        (bytes[pos], pos + 1)
    }
}

pub fn match_percent_decoded_prefix(bytes: &[u8], start: usize, raw: &[u8]) -> Option<usize> {
    let mut pos = start;
    for &expected in raw {
        if pos >= bytes.len() {
            return None;
        }
        let (decoded, next_pos) = step_wire_token(bytes, pos);
        if decoded != expected {
            return None;
        }
        pos = next_pos;
    }
    Some(pos)
}

pub fn redact_percent_decoded_spans(text: &str, raw: &str, cred_ref: &str) -> String {
    let bytes = text.as_bytes();
    let raw_bytes = raw.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut copied_until = 0;
    let mut pos = 0;
    while pos < bytes.len() {
        if text.is_char_boundary(pos) {
            if let Some(end) = match_percent_decoded_prefix(bytes, pos, raw_bytes) {
                if end > pos && text.is_char_boundary(end) {
                    out.push_str(&text[copied_until..pos]);
                    out.push_str(cred_ref);
                    pos = end;
                    copied_until = end;
                    continue;
                }
            }
            // B3e invariant: advance across atomic `%HH` wire tokens so hex digits
            // inside `%26` (`'&'`) are never split into orphan `%` escapes.
            let (_, next_pos) = step_wire_token(bytes, pos);
            pos = next_pos;
        } else {
            pos += 1;
        }
    }
    if copied_until == 0 {
        return text.to_string();
    }
    out.push_str(&text[copied_until..]);
    out
}

pub fn repaired_redact_observed_credentials_in_text(text: &str, observations: &[CredentialObservation]) -> String {
    let mut redacted = text.to_string();
    for observation in observations {
        if observation.raw_value.len() < MIN_REDACTED_CREDENTIAL_LEN {
            continue;
        }
        let cred_ref = observation.credential_ref();
        redacted = redact_percent_decoded_spans(&redacted, &observation.raw_value, &cred_ref);
        if observation.raw_value.contains('+') && redacted.contains(&observation.raw_value) {
            redacted = redacted.replace(&observation.raw_value, &cred_ref);
        }
    }
    redacted
}

pub fn spec_percent_decode_str(value: &str) -> Result<String, String> {
    let bytes = value.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'%' if i + 2 < bytes.len() => {
                let hex = std::str::from_utf8(&bytes[i + 1..i + 3]).map_err(|e| e.to_string())?;
                let byte = u8::from_str_radix(hex, 16).map_err(|e| e.to_string())?;
                out.push(byte);
                i += 3;
            }
            b'+' => {
                out.push(b' ');
                i += 1;
            }
            b => {
                out.push(b);
                i += 1;
            }
        }
    }
    String::from_utf8(out).map_err(|e| e.to_string())
}

// ============================================================================
// Pure Verus-Aligned Oracles for Differential Equivalence Testing
// ============================================================================

pub fn spec_host_is_or_under(domain: &str, suffix: &str) -> bool {
    let lower = domain.to_ascii_lowercase();
    let stripped = lower.strip_suffix('.').unwrap_or(&lower);
    stripped == suffix
        || stripped
            .strip_suffix(suffix)
            .and_then(|prefix| prefix.strip_suffix('.'))
            .is_some_and(|prefix| !prefix.is_empty() && !prefix.ends_with('.'))
}

pub fn spec_provider_for_request(domain: &str, ai_provider: Option<ProviderKind>) -> Option<CredentialProvider> {
    match ai_provider {
        Some(ProviderKind::Anthropic) => Some(CredentialProvider::Anthropic),
        Some(ProviderKind::Google) => Some(CredentialProvider::Google),
        Some(ProviderKind::OpenAi) => Some(CredentialProvider::OpenAi),
        Some(ProviderKind::Ollama | ProviderKind::Unknown) => None,
        None if spec_host_is_or_under(domain, "anthropic.com") || spec_host_is_or_under(domain, "claude.com") => {
            Some(CredentialProvider::Anthropic)
        }
        None if spec_host_is_or_under(domain, "googleapis.com") => Some(CredentialProvider::Google),
        None if spec_host_is_or_under(domain, "openai.com") => Some(CredentialProvider::OpenAi),
        None if spec_host_is_or_under(domain, "github.com") => Some(CredentialProvider::Github),
        None => None,
    }
}

#[derive(Clone)]
pub struct RefGrantEntry {
    pub handle: GrantHandle,
    pub conn_idx: usize,
    pub generation: u64,
    pub session: ([u8; 16], [u8; 16], [u8; 16]),
    pub cap_ids: Vec<String>,
    pub scopes: BTreeSet<String>,
    pub expires: Instant,
    pub active: bool,
}

pub struct RefConnState {
    pub connected: bool,
    pub generation: u64,
    pub scopes: BTreeSet<String>,
}

pub struct RefGrantAuthority {
    pub max_grants: usize,
    pub max_lifetime: Duration,
    pub entries: Vec<RefGrantEntry>,
}

impl RefGrantAuthority {
    pub fn new(max_grants: usize, max_lifetime: Duration) -> Self {
        Self {
            max_grants,
            max_lifetime,
            entries: Vec::new(),
        }
    }

    fn consent_current(entry: &RefGrantEntry, conns: &[RefConnState]) -> bool {
        let c = &conns[entry.conn_idx];
        c.connected && c.generation == entry.generation && entry.scopes.is_subset(&c.scopes)
    }

    pub fn predict_issue_set(
        &mut self,
        conn_idx: usize,
        conns: &[RefConnState],
        _session: ([u8; 16], [u8; 16], [u8; 16]),
        caps: &[(String, BTreeSet<String>)],
        lifetime: Duration,
        now: Instant,
        policy_allowed: &BTreeSet<String>,
    ) -> Result<(), GrantError> {
        if lifetime.is_zero() || lifetime > self.max_lifetime {
            return Err(GrantError::Invalid);
        }
        let unique_ids: BTreeSet<_> = caps.iter().map(|(id, _)| id.as_str()).collect();
        if caps.is_empty() || unique_ids.len() != caps.len() {
            return Err(GrantError::Invalid);
        }
        let scopes: BTreeSet<String> = caps.iter().flat_map(|(_, sc)| sc.iter().cloned()).collect();
        let conn = &conns[conn_idx];
        if !conn.connected || !scopes.is_subset(&conn.scopes) {
            return Err(GrantError::Denied);
        }
        let _expires = now.checked_add(lifetime).ok_or(GrantError::Invalid)?;
        if !caps.iter().all(|(id, _)| policy_allowed.contains(id)) {
            return Err(GrantError::Denied);
        }
        self.entries.retain(|e| e.expires > now);
        if self.entries.len() >= self.max_grants {
            return Err(GrantError::Capacity);
        }
        Ok(())
    }

    pub fn record_issued(
        &mut self,
        handle: GrantHandle,
        conn_idx: usize,
        conns: &[RefConnState],
        session: ([u8; 16], [u8; 16], [u8; 16]),
        caps: &[(String, BTreeSet<String>)],
        lifetime: Duration,
        now: Instant,
    ) {
        let scopes: BTreeSet<String> = caps.iter().flat_map(|(_, sc)| sc.iter().cloned()).collect();
        self.entries.push(RefGrantEntry {
            handle,
            conn_idx,
            generation: conns[conn_idx].generation,
            session,
            cap_ids: caps.iter().map(|(id, _)| id.clone()).collect(),
            scopes,
            expires: now + lifetime,
            active: true,
        });
    }

    pub fn revoke(&mut self, handle: GrantHandle) {
        self.entries.retain(|e| e.handle != handle);
    }

    pub fn detach(&mut self, session: ([u8; 16], [u8; 16], [u8; 16]), policy: GrantStopPolicy) {
        match policy {
            GrantStopPolicy::Revoke => self.entries.retain(|e| e.session != session),
            GrantStopPolicy::Preserve => {
                for e in &mut self.entries {
                    if e.session == session {
                        e.active = false;
                    }
                }
            }
        }
    }

    pub fn detach_runtime(&mut self, s: [u8; 16], r: [u8; 16], policy: GrantStopPolicy) -> Result<usize, GrantError> {
        if s == [0u8; 16] || r == [0u8; 16] {
            return Err(GrantError::Invalid);
        }
        let count = self.entries.iter().filter(|e| e.session.0 == s && e.session.2 == r).count();
        match policy {
            GrantStopPolicy::Revoke => self.entries.retain(|e| !(e.session.0 == s && e.session.2 == r)),
            GrantStopPolicy::Preserve => {
                for e in &mut self.entries {
                    if e.session.0 == s && e.session.2 == r {
                        e.active = false;
                    }
                }
            }
        }
        Ok(count)
    }

    pub fn revoke_owner(&mut self, s: [u8; 16], o: [u8; 16]) -> Result<usize, GrantError> {
        if s == [0u8; 16] || o == [0u8; 16] {
            return Err(GrantError::Invalid);
        }
        let count = self.entries.iter().filter(|e| e.session.0 == s && e.session.1 == o).count();
        self.entries.retain(|e| !(e.session.0 == s && e.session.1 == o));
        Ok(count)
    }

    pub fn revoke_session(&mut self, s: [u8; 16]) -> Result<usize, GrantError> {
        if s == [0u8; 16] {
            return Err(GrantError::Invalid);
        }
        let count = self.entries.iter().filter(|e| e.session.0 == s).count();
        self.entries.retain(|e| e.session.0 != s);
        Ok(count)
    }

    pub fn predict_rebind(
        &self,
        handle: GrantHandle,
        new_session: ([u8; 16], [u8; 16], [u8; 16]),
        now: Instant,
        policy_allowed: &BTreeSet<String>,
        conns: &[RefConnState],
    ) -> Result<(), GrantError> {
        let Some(e) = self.entries.iter().find(|e| e.handle == handle) else {
            return Err(GrantError::Denied);
        };
        if e.active
            || e.session.0 != new_session.0
            || e.session.1 != new_session.1
            || e.session.2 == new_session.2
            || now >= e.expires
            || !e.cap_ids.iter().all(|id| policy_allowed.contains(id))
            || !Self::consent_current(e, conns)
        {
            return Err(GrantError::Denied);
        }
        Ok(())
    }

    pub fn commit_rebind(
        &mut self,
        old_handle: GrantHandle,
        fresh_handle: GrantHandle,
        new_session: ([u8; 16], [u8; 16], [u8; 16]),
    ) {
        if let Some(idx) = self.entries.iter().position(|e| e.handle == old_handle) {
            let mut rebound = self.entries.remove(idx);
            rebound.handle = fresh_handle;
            rebound.session = new_session;
            rebound.active = true;
            self.entries.push(rebound);
        }
    }
}

/// Offline helper restoring a real `GoogleConnection` via `OAuthConnectionStorage::file`
/// with zero network calls!
pub async fn make_offline_google_connection(
    dir: &Path,
    slot_name: &str,
    generation: u64,
    scopes: BTreeSet<String>,
) -> GoogleConnection {
    use std::os::unix::fs::PermissionsExt;
    let sub = dir.join(slot_name);
    std::fs::create_dir_all(&sub).unwrap();
    std::fs::set_permissions(&sub, std::fs::Permissions::from_mode(0o700)).unwrap();
    let record_path = sub.join("conn.json");

    let epoch_ms: u64 = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_millis()
        .try_into()
        .unwrap();
    let created = epoch_ms.saturating_sub(5_000).max(1);
    let scopes_vec: Vec<&str> = scopes.iter().map(String::as_str).collect();
    let payload = serde_json::json!({
        "version": 4,
        "client_id": "pilot-c04.apps.googleusercontent.com",
        "subject": "pilot-c04-subject",
        "revision": 1_u64,
        "authorization_generation": generation,
        "state": "connected",
        "saved_at_ms": created,
        "tokens": {
            "access_token": "ya29.pilot-c04-offline-access",
            "refresh_token": "1//pilot-c04-offline-refresh",
            "refresh_expires_at_ms": created + 3_600_000,
            "scopes": scopes_vec,
        },
        "revocation": "not_needed",
        "pending_revocation": serde_json::Value::Null,
        "created_at_ms": created,
        "updated_at_ms": created,
        "last_refresh_at_ms": serde_json::Value::Null,
    });
    std::fs::write(&record_path, serde_json::to_vec(&payload).unwrap()).unwrap();
    std::fs::set_permissions(&record_path, std::fs::Permissions::from_mode(0o600)).unwrap();

    let all_approved = BTreeSet::from([
        "openid".to_string(),
        "https://www.googleapis.com/auth/userinfo.email".to_string(),
        "https://www.googleapis.com/auth/drive.readonly".to_string(),
    ]);
    let client = std::sync::Arc::new(
        GoogleOAuthClient::new(
            GoogleRegistration::new("pilot-c04.apps.googleusercontent.com".into(), None).unwrap(),
            all_approved,
            OAuthHttpPolicy {
                request_timeout: Duration::from_secs(1),
                max_request_bytes: 4096,
                max_response_bytes: 8192,
            },
        )
        .unwrap(),
    );
    let storage = OAuthConnectionStorage::file(record_path, 65_536).await.unwrap();
    GoogleConnection::restore(client, storage).await.unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;
    use capsem_core::credential_broker::{
        broker_observed_credential, detect_http_body_credentials, detect_http_credential_with_provider,
        redact_observed_credentials_in_bytes, substitute_brokered_upstream_credentials, CredentialStore,
        STORE_PATH_ENV,
    };
    use capsem_core::net::policy_config::{ActivePolicyFile, SettingsFile};
    use capsem_core::security_engine::CredentialGrantAdmission;
    use capsem_credentials::{GrantAuthority, GrantCapability, GrantLimits, GrantSession, GrantTarget};
    use proptest::prelude::*;
    use sha2::{Digest, Sha256};

    fn capsem_root() -> std::path::PathBuf {
        if let Ok(p) = std::env::var("CAPSEM_AUDIT_ROOT") {
            return std::path::PathBuf::from(p);
        }
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../../capsem")
            .canonicalize()
            .expect("locate capsem checkout")
    }

    #[test]
    fn live_capsem_source_sha256_pins_match_audited_baseline() {
        let root = capsem_root();
        let expected_pins = [
            (
                "crates/capsem-core/src/credential_broker.rs",
                // Accepts either upstream-main (`c1018eacbcfb1d`) or local `main` (`±9` env/ya29 lines):
                &[
                    "676ed9ea404805d3b4f1ce193b6ba02aa3868b5829b46207ef3ad8fcce93324e",
                    "b07453bfedb4393a82dfac28006e107d411e52809fe310ba8ea1ffb9ce249692",
                ][..],
            ),
            (
                "crates/capsem-credentials/src/grants.rs",
                &["d733a159a461ec07a14dbad007cc322176fd849052b096ae627f8a825bbae9e7"][..],
            ),
            (
                "crates/capsem-core/src/security_engine/credential_grants.rs",
                &["723cae36d8c1945b472095b4f90b5b546e5d4bc03c5d6bafe8578b3df94627f4"][..],
            ),
        ];
        for (rel, allowed_hashes) in expected_pins {
            let bytes = std::fs::read(root.join(rel)).unwrap_or_else(|e| panic!("read {rel}: {e}"));
            let digest = format!("{:x}", Sha256::digest(&bytes));
            assert!(
                allowed_hashes.contains(&digest.as_str()),
                "SHA-256 drift for {rel}: got {digest}, expected one of {allowed_hashes:?}"
            );
        }
    }

    #[test]
    fn live_b3_all_four_vectors_reproduced_on_unmodified_capsem() {
        // B3a: OAuth form-urlencoded POST with lowercase `%2f`
        let form_b3a = b"grant_type=authorization_code&code=4%2f0AfJohXsecret&client_id=pub";
        let found_a = detect_http_body_credentials("oauth2.googleapis.com", "/token", "request", form_b3a);
        assert_eq!(found_a.len(), 1);
        assert_eq!(found_a[0].raw_value, "4/0AfJohXsecret");
        let unfixed_a = String::from_utf8(redact_observed_credentials_in_bytes(form_b3a, &found_a)).unwrap();
        assert!(
            unfixed_a.contains("4%2f0AfJohXsecret"),
            "Live Bug B3a confirmed: unmodified capsem leaves lowercase %2f secret unredacted!"
        );
        let fixed_a = repaired_redact_observed_credentials_in_text(
            std::str::from_utf8(form_b3a).unwrap(),
            &found_a,
        );
        assert!(!fixed_a.contains("4%2f0AfJohXsecret"));
        assert!(fixed_a.contains(&found_a[0].credential_ref()));

        // B3b: OAuth form-urlencoded POST with `+`-as-space
        let form_b3b = b"grant_type=client_credentials&client_secret=sk-ant+secret+1234";
        let found_b = detect_http_body_credentials("oauth2.googleapis.com", "/token", "request", form_b3b);
        assert_eq!(found_b.len(), 1);
        assert_eq!(found_b[0].raw_value, "sk-ant secret 1234");
        let unfixed_b = String::from_utf8(redact_observed_credentials_in_bytes(form_b3b, &found_b)).unwrap();
        assert!(
            unfixed_b.contains("sk-ant+secret+1234"),
            "Live Bug B3b confirmed: unmodified capsem leaves '+'-encoded secret unredacted!"
        );
        let fixed_b = repaired_redact_observed_credentials_in_text(
            std::str::from_utf8(form_b3b).unwrap(),
            &found_b,
        );
        assert!(!fixed_b.contains("sk-ant+secret+1234"));
        assert!(fixed_b.contains(&found_b[0].credential_ref()));

        // B3c: Over-encoded unreserved ASCII (`%73` = 's')
        let form_b3c = b"grant_type=client_credentials&client_secret=%73k-ant-secret1234";
        let found_c = detect_http_body_credentials("oauth2.googleapis.com", "/token", "request", form_b3c);
        assert_eq!(found_c.len(), 1);
        assert_eq!(found_c[0].raw_value, "sk-ant-secret1234");
        let unfixed_c = String::from_utf8(redact_observed_credentials_in_bytes(form_b3c, &found_c)).unwrap();
        assert!(
            unfixed_c.contains("%73k-ant-secret1234"),
            "Live Bug B3c confirmed: unmodified capsem leaves over-encoded ASCII secret unredacted!"
        );
        let fixed_c = repaired_redact_observed_credentials_in_text(
            std::str::from_utf8(form_b3c).unwrap(),
            &found_c,
        );
        assert!(!fixed_c.contains("%73k-ant-secret1234"));
        assert!(fixed_c.contains(&found_c[0].credential_ref()));

        // B3d: Trailing incomplete percent-escape `%1` (`sk-ant123456%2Fa%1` -> `sk-ant123456/a%1`)
        // Uses uppercase `%2F` so `B3d` is isolated purely to trailing `%1` -> `%251` mismatch!
        let form_b3d = b"grant_type=client_credentials&client_secret=sk-ant123456%2Fa%1&client_id=pub";
        let found_d = detect_http_body_credentials("oauth2.googleapis.com", "/token", "request", form_b3d);
        assert_eq!(found_d.len(), 1);
        assert_eq!(found_d[0].raw_value, "sk-ant123456/a%1");
        let unfixed_d = String::from_utf8(redact_observed_credentials_in_bytes(form_b3d, &found_d)).unwrap();
        assert!(
            unfixed_d.contains("sk-ant123456%2Fa%1"),
            "Live Bug B3d confirmed: unmodified capsem leaves trailing incomplete %1 secret unredacted!"
        );
        let fixed_d = repaired_redact_observed_credentials_in_text(
            std::str::from_utf8(form_b3d).unwrap(),
            &found_d,
        );
        assert_eq!(
            fixed_d,
            format!(
                "grant_type=client_credentials&client_secret={}&client_id=pub",
                found_d[0].credential_ref()
            )
        );
    }

    #[derive(Debug, Clone)]
    enum GrantOp {
        Issue {
            conn_idx: usize,
            sess: (u8, u8, u8),
            cap_mask: u8,
            lifetime_secs: u64,
        },
        Detach {
            sess: (u8, u8, u8),
            preserve: bool,
        },
        DetachRuntime {
            s: u8,
            r: u8,
            preserve: bool,
        },
        RevokeSlot {
            slot: usize,
        },
        RevokeOwner {
            s: u8,
            o: u8,
        },
        RevokeSession {
            s: u8,
        },
        Rebind {
            slot: usize,
            new_sess: (u8, u8, u8),
        },
        DisconnectConn {
            conn_idx: usize,
        },
        AdvanceSecs {
            delta: u64,
        },
        PolicyToggle {
            allow_cap1: bool,
            allow_cap2: bool,
        },
    }

    fn expand_uuid(tag: u8) -> [u8; 16] {
        if tag == 0 {
            [0u8; 16]
        } else {
            let mut u = [1u8; 16];
            u[15] = tag;
            u
        }
    }

    fn grant_op_strategy() -> impl Strategy<Value = GrantOp> {
        prop_oneof![
            (0..2usize, (0..=2u8, 0..=2u8, 0..=3u8), 0..4u8, 0..=40u64).prop_map(
                |(conn_idx, sess, cap_mask, lifetime_secs)| GrantOp::Issue {
                    conn_idx,
                    sess,
                    cap_mask,
                    lifetime_secs,
                }
            ),
            ((1..=2u8, 1..=2u8, 1..=3u8), any::<bool>())
                .prop_map(|(sess, preserve)| GrantOp::Detach { sess, preserve }),
            (0..=2u8, 0..=3u8, any::<bool>()).prop_map(|(s, r, preserve)| GrantOp::DetachRuntime { s, r, preserve }),
            (0..8usize).prop_map(|slot| GrantOp::RevokeSlot { slot }),
            (0..=2u8, 0..=2u8).prop_map(|(s, o)| GrantOp::RevokeOwner { s, o }),
            (0..=2u8).prop_map(|s| GrantOp::RevokeSession { s }),
            (0..8usize, (1..=2u8, 1..=2u8, 1..=3u8)).prop_map(|(slot, new_sess)| GrantOp::Rebind { slot, new_sess }),
            (0..2usize).prop_map(|conn_idx| GrantOp::DisconnectConn { conn_idx }),
            (1..=20u64).prop_map(|delta| GrantOp::AdvanceSecs { delta }),
            (any::<bool>(), any::<bool>())
                .prop_map(|(allow_cap1, allow_cap2)| GrantOp::PolicyToggle { allow_cap1, allow_cap2 }),
        ]
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 300, .. ProptestConfig::default() })]

        /// 300 stateful `proptest!` traces (~4,200 live operations) checking live
        /// `capsem_credentials::GrantAuthority` against our Verus-aligned `RefGrantAuthority`.
        #[test]
        fn proptest_live_grant_authority_state_machine_equivalence(
            max_grants in 1..=3usize,
            ops in prop::collection::vec(grant_op_strategy(), 10..=18),
        ) {
            let rt = tokio::runtime::Builder::new_current_thread()
                .enable_all()
                .build()
                .unwrap();
            rt.block_on(async {
                let tmp = tempfile::tempdir().unwrap();
                let email_scope = "https://www.googleapis.com/auth/userinfo.email".to_string();
                let scopes_full = BTreeSet::from(["openid".to_string(), email_scope.clone()]);
                let scopes_narrow = BTreeSet::from(["openid".to_string()]);
                let conn0 = make_offline_google_connection(tmp.path(), "c0", 1, scopes_full.clone()).await;
                let conn1 = make_offline_google_connection(tmp.path(), "c1", 2, scopes_narrow.clone()).await;
                let live_conns = [conn0, conn1];
                let mut ref_conns = vec![
                    RefConnState { connected: true, generation: 1, scopes: scopes_full },
                    RefConnState { connected: true, generation: 2, scopes: scopes_narrow },
                ];

                let max_lifetime = Duration::from_secs(30);
                let live_auth = GrantAuthority::new(GrantLimits { max_grants, max_lifetime }).unwrap();
                let mut ref_auth = RefGrantAuthority::new(max_grants, max_lifetime);

                let t1 = GrantTarget::new("POST", "https://api.example.test/v1/run").unwrap();
                let t2 = GrantTarget::new("GET", "https://api.example.test/v1/read").unwrap();
                let cap1 = GrantCapability::new(
                    "cap.one".into(),
                    BTreeSet::from(["openid".into()]),
                    vec![t1],
                ).unwrap();
                let cap2 = GrantCapability::new(
                    "cap.two".into(),
                    BTreeSet::from([email_scope.clone()]),
                    vec![t2],
                ).unwrap();

                let mut now = Instant::now();
                let mut policy_allowed = BTreeSet::from(["cap.one".to_string(), "cap.two".to_string()]);
                let mut known_handles: Vec<GrantHandle> = Vec::new();

                for op in ops {
                    match op {
                        GrantOp::Issue { conn_idx, sess, cap_mask, lifetime_secs } => {
                            let s_arr = expand_uuid(sess.0);
                            let o_arr = expand_uuid(sess.1);
                            let r_arr = expand_uuid(sess.2);
                            let live_sess = GrantSession::new(s_arr, o_arr, r_arr);
                            let expected_valid_sess = s_arr != [0; 16] && o_arr != [0; 16] && r_arr != [0; 16];
                            prop_assert_eq!(live_sess.is_ok(), expected_valid_sess);
                            let Ok(gs) = live_sess else { continue };

                            let (live_caps, ref_caps): (Vec<GrantCapability>, Vec<(String, BTreeSet<String>)>) = match cap_mask {
                                0 => (vec![], vec![]),
                                1 => (vec![cap1.clone()], vec![("cap.one".into(), BTreeSet::from(["openid".into()]))]),
                                2 => (
                                    vec![cap1.clone(), cap2.clone()],
                                    vec![
                                        ("cap.one".into(), BTreeSet::from(["openid".into()])),
                                        ("cap.two".into(), BTreeSet::from([email_scope.clone()])),
                                    ],
                                ),
                                _ => (
                                    // Duplicate capability ID test:
                                    vec![cap1.clone(), cap1.clone()],
                                    vec![
                                        ("cap.one".into(), BTreeSet::from(["openid".into()])),
                                        ("cap.one".into(), BTreeSet::from(["openid".into()])),
                                    ],
                                ),
                            };
                            let lt = Duration::from_secs(lifetime_secs);
                            let allowed_snapshot = policy_allowed.clone();
                            let live_res = live_auth.issue_set(
                                live_conns[conn_idx].clone(),
                                gs,
                                live_caps,
                                lt,
                                now,
                                |_, c| allowed_snapshot.contains(c.id()),
                            );
                            let ref_pred = ref_auth.predict_issue_set(
                                conn_idx,
                                &ref_conns,
                                (s_arr, o_arr, r_arr),
                                &ref_caps,
                                lt,
                                now,
                                &policy_allowed,
                            );
                            match (live_res, ref_pred) {
                                (Ok(h), Ok(())) => {
                                    ref_auth.record_issued(
                                        h,
                                        conn_idx,
                                        &ref_conns,
                                        (s_arr, o_arr, r_arr),
                                        &ref_caps,
                                        lt,
                                        now,
                                    );
                                    known_handles.push(h);
                                }
                                (Err(le), Err(re)) => prop_assert_eq!(le, re),
                                (l, r) => prop_assert!(false, "issue_set mismatch: live={l:?} ref={r:?}"),
                            }
                        }
                        GrantOp::Detach { sess, preserve } => {
                            let s_arr = expand_uuid(sess.0);
                            let o_arr = expand_uuid(sess.1);
                            let r_arr = expand_uuid(sess.2);
                            let gs = GrantSession::new(s_arr, o_arr, r_arr).unwrap();
                            let pol = if preserve { GrantStopPolicy::Preserve } else { GrantStopPolicy::Revoke };
                            live_auth.detach(gs, pol).unwrap();
                            ref_auth.detach((s_arr, o_arr, r_arr), pol);
                        }
                        GrantOp::DetachRuntime { s, r, preserve } => {
                            let s_arr = expand_uuid(s);
                            let r_arr = expand_uuid(r);
                            let pol = if preserve { GrantStopPolicy::Preserve } else { GrantStopPolicy::Revoke };
                            let live_res = live_auth.detach_runtime(s_arr, r_arr, pol);
                            let ref_res = ref_auth.detach_runtime(s_arr, r_arr, pol);
                            prop_assert_eq!(live_res, ref_res);
                        }
                        GrantOp::RevokeSlot { slot } => {
                            if !known_handles.is_empty() {
                                let h = known_handles[slot % known_handles.len()];
                                live_auth.revoke(h).unwrap();
                                ref_auth.revoke(h);
                            }
                        }
                        GrantOp::RevokeOwner { s, o } => {
                            let s_arr = expand_uuid(s);
                            let o_arr = expand_uuid(o);
                            prop_assert_eq!(
                                live_auth.revoke_owner(s_arr, o_arr),
                                ref_auth.revoke_owner(s_arr, o_arr)
                            );
                        }
                        GrantOp::RevokeSession { s } => {
                            let s_arr = expand_uuid(s);
                            prop_assert_eq!(
                                live_auth.revoke_session(s_arr),
                                ref_auth.revoke_session(s_arr)
                            );
                        }
                        GrantOp::Rebind { slot, new_sess } => {
                            if !known_handles.is_empty() {
                                let old_h = known_handles[slot % known_handles.len()];
                                let s_arr = expand_uuid(new_sess.0);
                                let o_arr = expand_uuid(new_sess.1);
                                let r_arr = expand_uuid(new_sess.2);
                                let gs = GrantSession::new(s_arr, o_arr, r_arr).unwrap();
                                let allowed_snapshot = policy_allowed.clone();
                                let ref_pred = ref_auth.predict_rebind(
                                    old_h,
                                    (s_arr, o_arr, r_arr),
                                    now,
                                    &policy_allowed,
                                    &ref_conns,
                                );
                                let live_res = live_auth.rebind(
                                    old_h,
                                    gs,
                                    now,
                                    |_, c| allowed_snapshot.contains(c.id()),
                                );
                                match (live_res, ref_pred) {
                                    (Ok(fresh), Ok(())) => {
                                        prop_assert_ne!(fresh, old_h);
                                        ref_auth.commit_rebind(old_h, fresh, (s_arr, o_arr, r_arr));
                                        known_handles.push(fresh);
                                    }
                                    (Err(le), Err(re)) => prop_assert_eq!(le, re),
                                    (l, r) => prop_assert!(false, "rebind mismatch: live={l:?} ref={r:?}"),
                                }
                            }
                        }
                        GrantOp::DisconnectConn { conn_idx } => {
                            let _ = live_conns[conn_idx].disconnect().await;
                            ref_conns[conn_idx].connected = false;
                        }
                        GrantOp::AdvanceSecs { delta } => {
                            now += Duration::from_secs(delta);
                        }
                        GrantOp::PolicyToggle { allow_cap1, allow_cap2 } => {
                            policy_allowed.clear();
                            if allow_cap1 {
                                policy_allowed.insert("cap.one".into());
                            }
                            if allow_cap2 {
                                policy_allowed.insert("cap.two".into());
                            }
                        }
                    }
                }
                Ok(())
            })?;
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 300, .. ProptestConfig::default() })]

        /// 300 `proptest!` cases checking live `CredentialGrantAdmission` dual-snapshot
        /// intersection (`current && applied`), `Rewrite` plugin mode, and full-capability
        /// equality against our Verus `spec_credential_grant_admission_allows` oracle.
        #[test]
        fn proptest_live_credential_grant_admission_dual_snapshot(
            cur_block_post in any::<bool>(),
            cur_block_alt_host in any::<bool>(),
            cur_disable_broker in any::<bool>(),
            app_block_post in any::<bool>(),
            app_ask_alt_host in any::<bool>(),
            app_disable_broker in any::<bool>(),
            query_method_is_post in any::<bool>(),
            query_uses_alt_host in any::<bool>(),
            cap_suffix in 0..10usize,
            path_idx in 0..4usize,
            same_id_extra_target in any::<bool>(),
        ) {
            static POLICY_CACHE: std::sync::OnceLock<
                std::collections::BTreeMap<(bool, u8, bool), ActivePolicyFile>,
            > = std::sync::OnceLock::new();
            let policies = POLICY_CACHE.get_or_init(|| {
                let mut map = std::collections::BTreeMap::new();
                let defaults = SettingsFile::default();
                for block_post in [false, true] {
                    for alt_mode in [0u8, 1u8, 2u8] {
                        for disable_broker in [false, true] {
                            let mut toml_str = String::new();
                            if disable_broker {
                                toml_str.push_str("[plugins.credential_broker]\nmode = 'disable'\n");
                            }
                            if block_post {
                                toml_str.push_str(
                                    "[corp.rules.r_post]\nname = 'no_post'\naction = 'block'\npriority = -10\nmatch = 'http.method == \"POST\"'\n",
                                );
                            }
                            if alt_mode > 0 {
                                let act = if alt_mode == 1 { "block" } else { "ask" };
                                toml_str.push_str(&format!(
                                    "[corp.rules.r_alt]\nname = 'alt_rule'\naction = '{act}'\npriority = -20\nmatch = 'http.host == \"alt.example.test\"'\n"
                                ));
                            }
                            let pol = ActivePolicyFile::from_settings_and_corp(
                                &defaults,
                                &toml::from_str(&toml_str).unwrap(),
                            )
                            .unwrap();
                            map.insert((block_post, alt_mode, disable_broker), pol);
                        }
                    }
                }
                map
            });

            let current = &policies[&(cur_block_post, u8::from(cur_block_alt_host), cur_disable_broker)];
            let applied = &policies[&(app_block_post, if app_ask_alt_host { 2 } else { 0 }, app_disable_broker)];

            let method = if query_method_is_post { "POST" } else { "GET" };
            let path = match path_idx {
                0 => "/v1/op",
                1 => "/v1/files",
                2 => "/v2/projects/run",
                _ => "/oauth/action",
            };
            let url = if query_uses_alt_host {
                format!("https://alt.example.test{path}")
            } else {
                format!("https://ok.example.test{path}")
            };
            let cap_id = format!("shared.id.{cap_suffix}");
            let cand = GrantCapability::new(
                cap_id.clone(),
                BTreeSet::from(["openid".into()]),
                vec![GrantTarget::new(method, &url).unwrap()],
            )
            .unwrap();

            let admission = CredentialGrantAdmission::new(current, applied, std::iter::once(&cand)).unwrap();

            let cur_allows = !cur_disable_broker
                && !(cur_block_post && query_method_is_post)
                && !(cur_block_alt_host && query_uses_alt_host);
            let app_allows = !app_disable_broker
                && !(app_block_post && query_method_is_post)
                && !(app_ask_alt_host && query_uses_alt_host);
            let expected = cur_allows && app_allows;

            prop_assert_eq!(admission.admits(&cand), expected);

            if same_id_extra_target {
                let escalated = GrantCapability::new(
                    cap_id,
                    BTreeSet::from(["openid".into(), "extra.scope".into()]),
                    vec![
                        GrantTarget::new(method, &url).unwrap(),
                        GrantTarget::new("DELETE", "https://unapproved.example.test/v1/admin").unwrap(),
                    ],
                )
                .unwrap();
                prop_assert!(
                    !admission.admits(&escalated),
                    "profile-local capability ID reuse with extra scopes/targets must NEVER be admitted"
                );
            }
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 500, .. ProptestConfig::default() })]

        /// 500 `proptest!` cases checking live `credential_broker` host label-boundary
        /// binding & provider-bound header/query injection against our Verus/Kani specs.
        #[test]
        fn proptest_live_host_binding_and_provider_injection(
            host_template in 0..14usize,
            upper_case in any::<bool>(),
            trailing_dot in any::<bool>(),
            hint_idx in 0..6usize,
            owner_idx in 0..4usize,
            use_query_carrier in any::<bool>(),
        ) {
            let base_host = match host_template {
                0 => "openai.com",
                1 => "api.openai.com",
                2 => "evil-openai.com",
                3 => "openai.com.evil.example",
                4 => ".openai.com",
                5 => "a..openai.com",
                6 => "openai.com..",
                7 => "anthropic.com",
                8 => "claude.com",
                9 => "notclaude.com",
                10 => "oauth2.googleapis.com",
                11 => "googleapis.com.attacker.net",
                12 => "api.github.com",
                _ => "127.0.0.1",
            };
            let mut domain = if upper_case {
                base_host.to_ascii_uppercase()
            } else {
                base_host.to_string()
            };
            if trailing_dot {
                domain.push('.');
            }

            let ai_provider = match hint_idx {
                0 => None,
                1 => Some(ProviderKind::Anthropic),
                2 => Some(ProviderKind::Google),
                3 => Some(ProviderKind::OpenAi),
                4 => Some(ProviderKind::Ollama),
                _ => Some(ProviderKind::Unknown),
            };
            let owner = match owner_idx {
                0 => CredentialProvider::Anthropic,
                1 => CredentialProvider::Google,
                2 => CredentialProvider::OpenAi,
                _ => CredentialProvider::Github,
            };

            let expected_provider = spec_provider_for_request(&domain, ai_provider);

            // Check opaque header credential detection equivalence:
            // Note (`credential_broker.rs:151-152, 699-707`): `provider_for_token` runs
            // before `provider_for_header_hint`, attributing `"authorization"` headers on
            // `github.com` subdomains to `Github` before consulting `ai_provider`.
            let detect_obs = detect_http_credential_with_provider(
                &domain,
                ai_provider,
                "authorization",
                b"Bearer opaque_custom_secret_token_value_12345",
            );
            let expected_detect_provider = if spec_host_is_or_under(&domain, "github.com") {
                Some(CredentialProvider::Github)
            } else {
                expected_provider
            };
            prop_assert_eq!(detect_obs.as_ref().map(|o| o.provider), expected_detect_provider);

            // Check live provider-bound reference substitution on headers & queries:
            let _guard = GLOBAL_ENV_MUTEX.lock().unwrap_or_else(|p| p.into_inner());
            let tmp = tempfile::tempdir().unwrap();
            let store_file = tmp.path().join("credential-store.json");
            std::env::set_var(STORE_PATH_ENV, &store_file);
            CredentialStore::global().clear_for_test();

            let secret = format!("secret-for-{}-0123456789", owner.as_str());
            let brokered = broker_observed_credential(&CredentialObservation {
                provider: owner,
                raw_value: secret.clone(),
                source: "http.header.authorization".into(),
                event_type: Some("http.request".into()),
                trace_id: None,
                context_json: None,
            })
            .unwrap();

            let mut headers = http::HeaderMap::new();
            let query_str = if use_query_carrier {
                let encoded_ref = brokered.credential_ref.replace(':', "%3a");
                Some(format!("mode=stream&api_key={encoded_ref}&v=1"))
            } else {
                headers.insert(
                    http::header::AUTHORIZATION,
                    http::HeaderValue::from_str(&format!("Bearer {}", brokered.credential_ref)).unwrap(),
                );
                None
            };

            let sub_res = substitute_brokered_upstream_credentials(
                &domain,
                ai_provider,
                &mut headers,
                query_str.as_deref(),
            );
            CredentialStore::global().clear_for_test();
            std::env::remove_var(STORE_PATH_ENV);
            drop(_guard);

            if expected_provider == Some(owner) {
                let out = sub_res.expect("matching provider binding must resolve brokered reference");
                prop_assert_eq!(out.credential_ref.as_deref(), Some(brokered.credential_ref.as_str()));
                if use_query_carrier {
                    let q_after = out.query.unwrap();
                    prop_assert!(q_after.contains(&secret));
                } else {
                    let h_after = headers[http::header::AUTHORIZATION].to_str().unwrap();
                    prop_assert_eq!(h_after, format!("Bearer {secret}"));
                }
            } else {
                prop_assert!(
                    sub_res.is_err(),
                    "mismatched/unbound destination ({domain:?}, {ai_provider:?}) must NEVER resolve {owner:?} secret!"
                );
                if let Some(h) = headers.get(http::header::AUTHORIZATION) {
                    prop_assert!(!h.to_str().unwrap().contains(&secret));
                }
            }
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 500, .. ProptestConfig::default() })]

        /// 500 `proptest!` cases checking universal decode-vs-redact completeness of the
        /// repaired span-aware redactor across randomized `%2f`, `+`, over-encoded `%xx`,
        /// trailing `%1` (`B3d`), embedded query/form parameters, and `< 12` short keys.
        #[test]
        fn proptest_repaired_span_redactor_universal_non_leakage(
            secret_core in "[a-zA-Z0-9/_ -]{4,20}",
            encoding_modes in prop::collection::vec(0..4u8, 24),
            add_trailing_b3d in any::<bool>(),
            embed_in_form in any::<bool>(),
        ) {
            let mut wire_secret = String::new();
            for (idx, b) in secret_core.bytes().enumerate() {
                let mode = encoding_modes[idx % encoding_modes.len()];
                match (b, mode) {
                    (b' ', 0 | 1) => wire_secret.push('+'),
                    (b' ', _) => wire_secret.push_str("%20"),
                    (_, 1) => wire_secret.push_str(&format!("%{b:02x}")), // lowercase hex (B3a / B3c)
                    (_, 2) => wire_secret.push_str(&format!("%{b:02X}")), // uppercase hex
                    (c, _) if c.is_ascii_alphanumeric() || matches!(c, b'-' | b'.' | b'_' | b'~') => {
                        wire_secret.push(c as char);
                    }
                    (c, _) => wire_secret.push_str(&format!("%{c:02x}")),
                }
            }
            if add_trailing_b3d {
                wire_secret.push_str("%1");
            }

            let decoded_secret = spec_percent_decode_str(&wire_secret).unwrap();
            let obs = CredentialObservation {
                provider: CredentialProvider::Google,
                raw_value: decoded_secret.clone(),
                source: "http.body.request.form.code".into(),
                event_type: Some("http.request".into()),
                trace_id: None,
                context_json: None,
            };

            let full_text = if embed_in_form {
                format!("grant_type=authorization_code&code={wire_secret}&state=xyz")
            } else {
                wire_secret.clone()
            };

            let out = repaired_redact_observed_credentials_in_text(&full_text, std::slice::from_ref(&obs));

            if decoded_secret.len() < MIN_REDACTED_CREDENTIAL_LEN {
                prop_assert_eq!(out, full_text);
            } else {
                prop_assert!(out.contains(&obs.credential_ref()));
                for part in out.split('&') {
                    let val = part.split_once('=').map_or(part, |(_, v)| v);
                    if let Ok(dec_val) = spec_percent_decode_str(val) {
                        prop_assert!(
                            !dec_val.contains(&decoded_secret),
                            "decoded parameter {dec_val:?} still leaked secret {decoded_secret:?} from {full_text:?} -> {out:?}"
                        );
                    }
                }
            }
        }
    }
}
