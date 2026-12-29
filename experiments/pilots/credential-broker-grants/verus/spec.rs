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

//! Human-Audited Formal Specifications for Pilot C-04.
//!
//! Zero `assume`, zero `admit`, zero `external_body`, zero `unsafe`.
//! Covers:
//!   1. `capsem-credentials::grants` (`GrantAuthority`, `GrantSession`, `GrantTarget`,
//!      `GrantCapability`, `GoogleConnection` consent generations & `GoogleAccessLease`).
//!   2. `capsem-core::security_engine::credential_grants` (`CredentialGrantAdmission`).
//!   3. `capsem-core::credential_broker` (`host_is_or_under`, `credential_provider_for_request`,
//!      `substitute_brokered_upstream_credentials`, `percent_decode`, `percent_encode_query_value`,
//!      Live Bug `B3a–B3d`, and span-aware query/text redaction).

use vstd::prelude::*;

verus! {

pub const MIN_REDACTED_CREDENTIAL_LEN: usize = 12;

// ============================================================================
// 1. Stateful `GrantAuthority` & OAuth Consent Generation Specifications
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum GrantError {
    Invalid,
    Denied,
    Capacity,
    Unavailable,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum GrantStopPolicy {
    Revoke,
    Preserve,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum GrantVisibility {
    Active,
    Preserved,
    Expired,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum HttpMethod {
    Get,
    Post,
    Put,
    Patch,
    Delete,
    Head,
    Options,
    InvalidMethod,
}

pub open spec fn spec_valid_http_method(m: HttpMethod) -> bool {
    match m {
        HttpMethod::InvalidMethod => false,
        _ => true,
    }
}

pub open spec fn spec_uuid_nonzero(u: Seq<u8>) -> bool {
    u.len() == 16 && exists|i: int| 0 <= i < 16 && #[trigger] u[i] != 0u8
}

pub struct SpecGrantSession {
    pub session: Seq<u8>,
    pub ownership: Seq<u8>,
    pub runtime: Seq<u8>,
}

pub open spec fn spec_valid_grant_session(s: SpecGrantSession) -> bool {
    spec_uuid_nonzero(s.session)
        && spec_uuid_nonzero(s.ownership)
        && spec_uuid_nonzero(s.runtime)
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct SpecGrantTarget {
    pub method: HttpMethod,
    pub is_https: bool,
    pub has_host: bool,
    pub has_userinfo: bool,
    pub has_fragment: bool,
    pub endpoint_id: u64,
}

pub open spec fn spec_valid_grant_target(t: SpecGrantTarget) -> bool {
    spec_valid_http_method(t.method)
        && t.is_https
        && t.has_host
        && !t.has_userinfo
        && !t.has_fragment
}

pub struct SpecGrantCapability {
    pub id: u64,
    pub scopes: Seq<u64>,
    pub targets: Seq<SpecGrantTarget>,
}

pub open spec fn spec_seq_contains_u64(s: Seq<u64>, x: u64) -> bool {
    exists|i: int| 0 <= i < s.len() && #[trigger] s[i] == x
}

pub open spec fn spec_scopes_subset(req: Seq<u64>, granted: Set<u64>) -> bool {
    forall|i: int| 0 <= i < req.len() ==> granted.contains(#[trigger] req[i])
}

pub open spec fn spec_cap_has_target(cap: SpecGrantCapability, target: SpecGrantTarget) -> bool {
    exists|i: int| 0 <= i < cap.targets.len() && #[trigger] cap.targets[i] == target
}

pub open spec fn spec_valid_grant_capability(c: SpecGrantCapability) -> bool {
    c.id != 0u64
        && c.scopes.len() > 0
        && c.targets.len() > 0
        && (forall|i: int| 0 <= i < c.targets.len() ==> spec_valid_grant_target(#[trigger] c.targets[i]))
}

pub struct SpecOAuthConn {
    pub connected: bool,
    pub denied: bool,
    pub revision: u64,
    pub generation: u64,
    pub granted_scopes: Set<u64>,
    pub token_value: u64,
    pub token_expires: u64,
}

#[derive(Copy, Clone)]
pub struct ExecAccessLease {
    pub revision: u64,
    pub authorization_generation: u64,
    pub lease_scopes_id: u64,
    pub token_value: u64,
    pub token_expires: u64,
}

/// Exact specification of `GrantAuthority::consent_current` (`grants.rs:266-271`):
/// Requires live connected OAuth state, exact `authorization.generation == grant.generation`,
/// and `grant.scopes ⊆ authorization.granted_scopes`.
pub open spec fn spec_consent_current(
    grant_gen: u64,
    grant_scopes: Seq<u64>,
    conn: SpecOAuthConn,
) -> bool {
    conn.connected
        && !conn.denied
        && conn.generation == grant_gen
        && spec_scopes_subset(grant_scopes, conn.granted_scopes)
}

pub struct SpecGrant {
    pub handle: u64,
    pub alloc_nonce: u64,
    pub generation: u64,
    pub session: SpecGrantSession,
    pub capabilities: Seq<SpecGrantCapability>,
    pub scopes: Seq<u64>,
    pub issued_at: u64,
    pub expires: u64,
    pub active: bool,
}

/// Exact specification of `GrantAuthority::admits` (`grants.rs:272-287`).
pub open spec fn spec_grant_admits(
    g: SpecGrant,
    caller: SpecGrantSession,
    target: SpecGrantTarget,
    now: u64,
    approved_cap_ids: Set<u64>,
    conn: SpecOAuthConn,
) -> bool {
    g.active
        && g.session == caller
        && now < g.expires
        && (exists|i: int|
            0 <= i < g.capabilities.len()
            && spec_cap_has_target(#[trigger] g.capabilities[i], target)
            && approved_cap_ids.contains(g.capabilities[i].id))
        && spec_consent_current(g.generation, g.scopes, conn)
}

/// Specification of `GoogleAccessLease::with_authorization` (`connection.rs:166-208`).
pub open spec fn spec_lease_admits(
    lease_rev: u64,
    lease_gen: u64,
    lease_token_expires: u64,
    grant_gen: u64,
    grant_scopes: Seq<u64>,
    checked_now: u64,
    conn: SpecOAuthConn,
) -> bool {
    grant_gen == lease_gen
        && conn.connected
        && !conn.denied
        && conn.revision == lease_rev
        && checked_now < lease_token_expires
        && spec_scopes_subset(grant_scopes, conn.granted_scopes)
}

// ============================================================================
// 2. `security_engine::CredentialGrantAdmission` Specifications
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SecurityPluginMode {
    Rewrite,
    Monitor,
    Ask,
    Block,
    Disable,
}

pub struct SpecPolicySnapshot {
    pub credential_broker_mode: SecurityPluginMode,
    pub other_plugin_blocks_or_asks: bool,
    pub allowed_targets: Set<SpecGrantTarget>,
}

/// Exact specification of `Snapshot::admits` (`credential_grants.rs:18-48`).
pub open spec fn spec_snapshot_admits_capability(
    snap: SpecPolicySnapshot,
    cap: SpecGrantCapability,
) -> bool {
    snap.credential_broker_mode == SecurityPluginMode::Rewrite
        && !snap.other_plugin_blocks_or_asks
        && (forall|i: int| 0 <= i < cap.targets.len() ==> snap.allowed_targets.contains(#[trigger] cap.targets[i]))
}

/// Exact specification of `CredentialGrantAdmission::new` + `admits` (`credential_grants.rs:62-84`):
/// Must be admitted by BOTH `current` and `applied` snapshots, AND matched by full
/// capability value `(id, scopes, targets)` rather than `id` alone!
pub open spec fn spec_credential_grant_admission_allows(
    current: SpecPolicySnapshot,
    applied: SpecPolicySnapshot,
    candidates: Seq<SpecGrantCapability>,
    query_cap: SpecGrantCapability,
) -> bool {
    exists|i: int|
        0 <= i < candidates.len()
        && #[trigger] candidates[i] == query_cap
        && spec_snapshot_admits_capability(current, query_cap)
        && spec_snapshot_admits_capability(applied, query_cap)
}

// ============================================================================
// 3. `host_is_or_under` & Provider-Bound Injection Specifications
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum CredentialProvider {
    Anthropic,
    Google,
    OpenAi,
    Github,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum ProviderKind {
    Anthropic,
    Google,
    OpenAi,
    Ollama,
    Unknown,
}

pub open spec fn ascii_lower_byte(b: u8) -> u8 {
    if b'A' <= b && b <= b'Z' {
        (b + 32) as u8
    } else {
        b
    }
}

pub open spec fn ascii_lower_seq(s: Seq<u8>) -> Seq<u8> {
    Seq::new(s.len(), |i: int| ascii_lower_byte(s[i]))
}

pub open spec fn strip_one_trailing_dot(s: Seq<u8>) -> Seq<u8> {
    if s.len() > 0 && s[s.len() - 1] == b'.' {
        s.subrange(0, s.len() - 1)
    } else {
        s
    }
}

pub open spec fn normalize_host(domain: Seq<u8>) -> Seq<u8> {
    strip_one_trailing_dot(ascii_lower_seq(domain))
}

/// Exact label-boundary specification of `host_is_or_under(domain, suffix)`
/// (`credential_broker.rs:616-624`) for arbitrary unbounded lengths.
pub open spec fn spec_host_is_or_under(domain: Seq<u8>, suffix: Seq<u8>) -> bool {
    let d = normalize_host(domain);
    d == suffix
        || (d.len() >= suffix.len() + 2
            && d.subrange(d.len() - suffix.len(), d.len() as int) == suffix
            && d[d.len() - suffix.len() - 1] == b'.'
            && d[d.len() - suffix.len() - 2] != b'.')
}

pub open spec fn spec_anthropic_domain() -> Seq<u8> {
    seq![b'a', b'n', b't', b'h', b'r', b'o', b'p', b'i', b'c', b'.', b'c', b'o', b'm']
}

pub open spec fn spec_claude_domain() -> Seq<u8> {
    seq![b'c', b'l', b'a', b'u', b'd', b'e', b'.', b'c', b'o', b'm']
}

pub open spec fn spec_googleapis_domain() -> Seq<u8> {
    seq![b'g', b'o', b'o', b'g', b'l', b'e', b'a', b'p', b'i', b's', b'.', b'c', b'o', b'm']
}

pub open spec fn spec_openai_domain() -> Seq<u8> {
    seq![b'o', b'p', b'e', b'n', b'a', b'i', b'.', b'c', b'o', b'm']
}

pub open spec fn spec_github_domain() -> Seq<u8> {
    seq![b'g', b'i', b't', b'h', b'u', b'b', b'.', b'c', b'o', b'm']
}

/// Exact specification of `credential_provider_for_request` (`credential_broker.rs:590-607`).
pub open spec fn spec_credential_provider_for_request(
    domain: Seq<u8>,
    ai_provider: Option<ProviderKind>,
) -> Option<CredentialProvider> {
    match ai_provider {
        Some(ProviderKind::Anthropic) => Some(CredentialProvider::Anthropic),
        Some(ProviderKind::Google) => Some(CredentialProvider::Google),
        Some(ProviderKind::OpenAi) => Some(CredentialProvider::OpenAi),
        Some(ProviderKind::Ollama) => None,
        Some(ProviderKind::Unknown) => None,
        None => {
            if spec_host_is_or_under(domain, spec_anthropic_domain())
                || spec_host_is_or_under(domain, spec_claude_domain())
            {
                Some(CredentialProvider::Anthropic)
            } else if spec_host_is_or_under(domain, spec_googleapis_domain()) {
                Some(CredentialProvider::Google)
            } else if spec_host_is_or_under(domain, spec_openai_domain()) {
                Some(CredentialProvider::OpenAi)
            } else if spec_host_is_or_under(domain, spec_github_domain()) {
                Some(CredentialProvider::Github)
            } else {
                None
            }
        }
    }
}

pub open spec fn spec_broker_ref_prefix() -> Seq<u8> {
    seq![
        b'c', b'r', b'e', b'd', b'e', b'n', b't', b'i', b'a', b'l', b':',
        b'b', b'l', b'a', b'k', b'e', b'3', b':'
    ]
}

pub open spec fn spec_is_lower_hex_byte(b: u8) -> bool {
    (b'0' <= b && b <= b'9') || (b'a' <= b && b <= b'f')
}

/// Exact specification of `capsem_proto::credential_reference::is_credential_reference`:
/// `"credential:blake3:"` followed by 64 lowercase hex digits (`82` bytes total).
pub open spec fn spec_is_broker_reference(s: Seq<u8>) -> bool {
    s.len() == 82
        && s.subrange(0, 18) == spec_broker_ref_prefix()
        && (forall|i: int| 18 <= i < 82 ==> spec_is_lower_hex_byte(#[trigger] s[i]))
}

pub uninterp spec fn spec_blake3_ref(provider: CredentialProvider, raw: Seq<u8>) -> Seq<u8>;

// ============================================================================
// 4. `percent_decode`, Live Bug `B3a–B3d` & Span-Aware Redaction Specifications
// ============================================================================

pub open spec fn spec_hex_val(b: u8) -> Option<u8> {
    if b'0' <= b && b <= b'9' {
        Some((b - b'0') as u8)
    } else if b'a' <= b && b <= b'f' {
        Some((b - b'a' + 10) as u8)
    } else if b'A' <= b && b <= b'F' {
        Some((b - b'A' + 10) as u8)
    } else {
        None
    }
}

/// Exact specification of `percent_decode` (`credential_broker.rs:626-650`).
/// Note `bytes.len() >= 3` (`i + 2 < bytes.len()`): trailing 1- or 2-byte `%` / `%1`
/// sequences fall through literally (`B3d`).
pub open spec fn spec_percent_decode(bytes: Seq<u8>) -> Option<Seq<u8>>
    decreases bytes.len(),
{
    if bytes.len() == 0 {
        Some(Seq::empty())
    } else if bytes[0] == b'%' && bytes.len() >= 3 {
        match (spec_hex_val(bytes[1]), spec_hex_val(bytes[2])) {
            (Some(hi), Some(lo)) => {
                let decoded_byte: u8 = ((hi as u8) * 16 + (lo as u8)) as u8;
                match spec_percent_decode(bytes.subrange(3, bytes.len() as int)) {
                    Some(rest) => Some(seq![decoded_byte] + rest),
                    None => None,
                }
            }
            _ => None,
        }
    } else if bytes[0] == b'+' {
        match spec_percent_decode(bytes.subrange(1, bytes.len() as int)) {
            Some(rest) => Some(seq![b' '] + rest),
            None => None,
        }
    } else {
        match spec_percent_decode(bytes.subrange(1, bytes.len() as int)) {
            Some(rest) => Some(seq![bytes[0]] + rest),
            None => None,
        }
    }
}

pub open spec fn is_unreserved_byte(b: u8) -> bool {
    (b'0' <= b && b <= b'9')
        || (b'A' <= b && b <= b'Z')
        || (b'a' <= b && b <= b'z')
        || b == b'-' || b == b'.' || b == b'_' || b == b'~'
}

pub open spec fn upper_hex_nibble(n: u8) -> u8 {
    if n < 10 { (b'0' + n) as u8 } else { (b'A' + (n - 10)) as u8 }
}

/// Exact specification of `percent_encode_query_value` (`credential_broker.rs:652-662`).
pub open spec fn spec_percent_encode_query_value(raw: Seq<u8>) -> Seq<u8>
    decreases raw.len(),
{
    if raw.len() == 0 {
        Seq::empty()
    } else {
        let b = raw[0];
        let tail = spec_percent_encode_query_value(raw.subrange(1, raw.len() as int));
        if is_unreserved_byte(b) {
            seq![b] + tail
        } else {
            seq![b'%', upper_hex_nibble((b / 16) as u8), upper_hex_nibble((b % 16) as u8)] + tail
        }
    }
}

/// Models unfixed `redact_observed_credentials_in_text` (`credential_broker.rs:283-296`)
/// on a query/form parameter value.
pub open spec fn spec_unfixed_redacts_query_value(wire: Seq<u8>, raw: Seq<u8>) -> bool {
    raw.len() >= MIN_REDACTED_CREDENTIAL_LEN
        && (wire == raw || wire == spec_percent_encode_query_value(raw))
}

/// Deterministic wire-token step used by the repaired span-aware redactor:
/// consumes `%HH` (3 bytes) when valid hex is present, `+` -> `' '` (1 byte),
/// or literal byte including trailing/delimited incomplete `%` (`B3d`, 1 byte).
pub open spec fn spec_step_wire_token(bytes: Seq<u8>, pos: int) -> (u8, int)
    recommends 0 <= pos < bytes.len(),
{
    if pos + 3 <= bytes.len() && bytes[pos] == b'%' {
        match (spec_hex_val(bytes[pos + 1]), spec_hex_val(bytes[pos + 2])) {
            (Some(hi), Some(lo)) => (((hi as u8) * 16 + (lo as u8)) as u8, pos + 3),
            _ => (b'%', pos + 1),
        }
    } else if bytes[pos] == b'+' {
        (b' ', pos + 1)
    } else {
        (bytes[pos], pos + 1)
    }
}

/// Matches `raw` (`raw.len() > 0`) starting at `pos` in `bytes` via `spec_step_wire_token`,
/// returning `Some(end)` (`pos < end <= bytes.len()`) iff the token sequence at `pos` decodes to `raw`.
pub open spec fn spec_match_decoded_prefix(bytes: Seq<u8>, pos: int, raw: Seq<u8>) -> Option<int>
    decreases raw.len(),
{
    if raw.len() == 0 {
        if 0 <= pos <= bytes.len() { Some(pos) } else { None }
    } else if pos < 0 || pos >= bytes.len() {
        None
    } else {
        let (decoded_byte, next_pos) = spec_step_wire_token(bytes, pos);
        if decoded_byte == raw[0] {
            spec_match_decoded_prefix(bytes, next_pos, raw.subrange(1, raw.len() as int))
        } else {
            None
        }
    }
}

/// Greedy left-to-right token-aligned span redactor specification over `bytes[pos..]`.
/// Advances by `spec_step_wire_token` on non-match (`B3e` invariant: never splits a 3-byte `%HH` token!).
pub open spec fn spec_redact_decoded_spans(
    bytes: Seq<u8>,
    pos: int,
    raw: Seq<u8>,
    cred_ref: Seq<u8>,
) -> Seq<u8>
    decreases bytes.len() - pos,
{
    if pos < 0 || pos >= bytes.len() || raw.len() < MIN_REDACTED_CREDENTIAL_LEN {
        if 0 <= pos <= bytes.len() {
            bytes.subrange(pos, bytes.len() as int)
        } else {
            Seq::empty()
        }
    } else {
        let (_, step_next) = spec_step_wire_token(bytes, pos);
        match spec_match_decoded_prefix(bytes, pos, raw) {
            Some(end) => {
                if end > pos && end <= bytes.len() {
                    cred_ref + spec_redact_decoded_spans(bytes, end, raw, cred_ref)
                } else {
                    bytes.subrange(pos, step_next) + spec_redact_decoded_spans(bytes, step_next, raw, cred_ref)
                }
            }
            None => bytes.subrange(pos, step_next) + spec_redact_decoded_spans(bytes, step_next, raw, cred_ref),
        }
    }
}

} // verus!
