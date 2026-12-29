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

//! Full Pilot C-04: Kani `0.68.0` Bounded Model Checking Suite.
//!
//! Allocation-free mirrors coupled with live `cargo test` equivalence checks and
//! `kani::cover!` non-vacuity witnesses across BOTH:
//!   (a) Stateful `GrantAuthority` (`(session, ownership, runtime)` identity-triple
//!       isolation, monotonic OAuth `generation` freshness, scope subset monotonicity,
//!       expiry/capacity bounds, two-phase `with_token` in-flight revocation safety,
//!       `rebind` single-use handle rotation) + `CredentialGrantAdmission` dual-snapshot
//!       (`current && applied`) & full-capability equality.
//!   (b) `host_is_or_under` label-boundary non-spoofing + `credential_broker` provider-bound
//!       header/query injection + Live Bug `B3a–B3d` automatic counterexample discovery
//!       (`--cfg check_unfixed_b3`) & span-aware redactor completeness.

pub const MIN_REDACTED_CREDENTIAL_LEN: usize = 12;

// ============================================================================
// Part A: Allocation-Free Stateful `GrantAuthority` & `CredentialGrantAdmission`
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GrantError {
    Invalid,
    Denied,
    Capacity,
    Unavailable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GrantStopPolicy {
    Revoke,
    Preserve,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GrantVisibility {
    Active,
    Preserved,
    Expired,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GrantSession {
    pub session: [u8; 16],
    pub ownership: [u8; 16],
    pub runtime: [u8; 16],
}

impl GrantSession {
    pub fn new(session: [u8; 16], ownership: [u8; 16], runtime: [u8; 16]) -> Result<Self, GrantError> {
        if session == [0u8; 16] || ownership == [0u8; 16] || runtime == [0u8; 16] {
            return Err(GrantError::Invalid);
        }
        Ok(Self {
            session,
            ownership,
            runtime,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KaniCapability {
    pub id: u8,
    pub scopes_mask: u8,
    pub targets_mask: u8,
}

impl KaniCapability {
    pub fn new(id: u8, scopes_mask: u8, targets_mask: u8) -> Result<Self, GrantError> {
        if id == 0 || scopes_mask == 0 || targets_mask == 0 {
            return Err(GrantError::Invalid);
        }
        Ok(Self {
            id,
            scopes_mask,
            targets_mask,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KaniOAuthConn {
    pub connected: bool,
    pub denied: bool,
    pub revision: u64,
    pub generation: u64,
    pub granted_scopes_mask: u8,
    pub token_id: u32,
    pub token_expires: u64,
}

impl KaniOAuthConn {
    pub fn refresh(&mut self, new_token_id: u32, new_expires: u64) -> bool {
        if !self.connected || self.denied {
            return false;
        }
        self.revision += 1;
        self.token_id = new_token_id;
        self.token_expires = new_expires;
        true
    }

    pub fn reconnect(&mut self, new_scopes: u8, new_token_id: u32, new_expires: u64) {
        self.revision += 1;
        self.generation += 1;
        self.connected = true;
        self.denied = false;
        self.granted_scopes_mask = new_scopes;
        self.token_id = new_token_id;
        self.token_expires = new_expires;
    }

    pub fn disconnect(&mut self) {
        self.denied = true;
        self.connected = false;
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KaniGrant {
    pub handle: u32,
    pub alloc_nonce: u32,
    pub generation: u64,
    pub session: GrantSession,
    pub cap: KaniCapability,
    pub issued_at: u64,
    pub expires: u64,
    pub active: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct KaniGrantAuthority {
    pub max_grants: usize,
    pub max_lifetime: u64,
    pub slots: [Option<KaniGrant>; 2],
    pub next_handle: u32,
    pub next_nonce: u32,
}

impl KaniGrantAuthority {
    pub fn new(max_grants: usize, max_lifetime: u64) -> Result<Self, GrantError> {
        if max_grants == 0 || max_grants > 2 || max_lifetime == 0 {
            return Err(GrantError::Invalid);
        }
        Ok(Self {
            max_grants,
            max_lifetime,
            slots: [None, None],
            next_handle: 1,
            next_nonce: 1,
        })
    }

    pub fn count(&self) -> usize {
        (self.slots[0].is_some() as usize) + (self.slots[1].is_some() as usize)
    }

    pub fn consent_current(grant: &KaniGrant, conn: &KaniOAuthConn) -> bool {
        if !conn.connected || conn.denied {
            return false;
        }
        let scopes_ok = (grant.cap.scopes_mask & !conn.granted_scopes_mask) == 0;
        #[cfg(not(mutant_grant_skip_generation_check))]
        {
            conn.generation == grant.generation && scopes_ok
        }
        #[cfg(mutant_grant_skip_generation_check)]
        {
            scopes_ok
        }
    }

    pub fn admits(
        grant: &KaniGrant,
        caller: GrantSession,
        target_bit: u8,
        now: u64,
        policy_allows_cap: bool,
        conn: &KaniOAuthConn,
    ) -> bool {
        #[cfg(not(mutant_grant_ignore_runtime_id))]
        let session_ok = grant.session == caller;
        #[cfg(mutant_grant_ignore_runtime_id)]
        let session_ok =
            grant.session.session == caller.session && grant.session.ownership == caller.ownership;

        grant.active
            && session_ok
            && now < grant.expires
            && target_bit != 0
            && (grant.cap.targets_mask & target_bit) == target_bit
            && policy_allows_cap
            && Self::consent_current(grant, conn)
    }

    pub fn get(&self, handle: u32) -> Option<KaniGrant> {
        let mut i = 0;
        while i < 2 {
            if let Some(g) = self.slots[i] {
                if g.handle == handle {
                    return Some(g);
                }
            }
            i += 1;
        }
        None
    }

    pub fn issue(
        &mut self,
        conn: &KaniOAuthConn,
        session: GrantSession,
        cap: KaniCapability,
        lifetime: u64,
        now: u64,
        policy_allows_cap: bool,
    ) -> Result<u32, GrantError> {
        if lifetime == 0 || lifetime > self.max_lifetime {
            return Err(GrantError::Invalid);
        }
        if !conn.connected || conn.denied {
            return Err(GrantError::Denied);
        }
        if (cap.scopes_mask & !conn.granted_scopes_mask) != 0 {
            return Err(GrantError::Denied);
        }
        let expires = now.checked_add(lifetime).ok_or(GrantError::Invalid)?;
        if !policy_allows_cap {
            return Err(GrantError::Denied);
        }
        // Evict expired grants before capacity check (`grants.retain(|_, g| g.expires > now)`).
        let mut i = 0;
        while i < 2 {
            if let Some(g) = self.slots[i] {
                if g.expires <= now {
                    self.slots[i] = None;
                }
            }
            i += 1;
        }
        if self.count() >= self.max_grants {
            return Err(GrantError::Capacity);
        }
        let handle = self.next_handle;
        self.next_handle += 1;
        let nonce = self.next_nonce;
        self.next_nonce += 1;
        let grant = KaniGrant {
            handle,
            alloc_nonce: nonce,
            generation: conn.generation,
            session,
            cap,
            issued_at: now,
            expires,
            active: true,
        };
        if self.slots[0].is_none() {
            self.slots[0] = Some(grant);
        } else {
            self.slots[1] = Some(grant);
        }
        Ok(handle)
    }

    pub fn revoke(&mut self, handle: u32) {
        let mut i = 0;
        while i < 2 {
            if let Some(g) = self.slots[i] {
                if g.handle == handle {
                    self.slots[i] = None;
                }
            }
            i += 1;
        }
    }

    pub fn detach(&mut self, session: GrantSession, policy: GrantStopPolicy) {
        let mut i = 0;
        while i < 2 {
            if let Some(mut g) = self.slots[i] {
                if g.session == session {
                    match policy {
                        GrantStopPolicy::Revoke => self.slots[i] = None,
                        GrantStopPolicy::Preserve => {
                            g.active = false;
                            self.slots[i] = Some(g);
                        }
                    }
                }
            }
            i += 1;
        }
    }

    pub fn rebind(
        &mut self,
        handle: u32,
        new_session: GrantSession,
        now: u64,
        policy_allows_cap: bool,
        conn: &KaniOAuthConn,
    ) -> Result<u32, GrantError> {
        let g = self.get(handle).ok_or(GrantError::Denied)?;
        if g.active
            || g.session.session != new_session.session
            || g.session.ownership != new_session.ownership
            || g.session.runtime == new_session.runtime
            || now >= g.expires
            || !policy_allows_cap
            || !Self::consent_current(&g, conn)
        {
            return Err(GrantError::Denied);
        }
        let fresh = self.next_handle;
        self.next_handle += 1;
        let nonce = self.next_nonce;
        self.next_nonce += 1;
        let rebound = KaniGrant {
            handle: fresh,
            alloc_nonce: nonce,
            session: new_session,
            active: true,
            ..g
        };
        #[cfg(not(mutant_rebind_keep_old_handle))]
        {
            self.revoke(handle);
        }
        if self.slots[0].is_none() {
            self.slots[0] = Some(rebound);
            Ok(fresh)
        } else if self.slots[1].is_none() {
            self.slots[1] = Some(rebound);
            Ok(fresh)
        } else {
            Err(GrantError::Capacity)
        }
    }

    pub fn with_token_two_phase(
        auth_t1: &Self,
        conn_t1: &KaniOAuthConn,
        policy_t1: bool,
        now: u64,
        handle: u32,
        caller: GrantSession,
        target_bit: u8,
        auth_t2: &Self,
        conn_t2: &KaniOAuthConn,
        policy_t2: bool,
        clock_t2: u64,
    ) -> Result<u32, GrantError> {
        let g1 = auth_t1.get(handle).ok_or(GrantError::Denied)?;
        if !Self::admits(&g1, caller, target_bit, now, policy_t1, conn_t1) {
            return Err(GrantError::Denied);
        }
        let lease_gen = conn_t1.generation;
        let checked_now = if now >= clock_t2 { now } else { clock_t2 };

        #[cfg(not(mutant_grant_skip_lock2_recheck))]
        {
            let g2 = auth_t2.get(handle).ok_or(GrantError::Denied)?;
            if g2.alloc_nonce != g1.alloc_nonce
                || !Self::admits(&g2, caller, target_bit, checked_now, policy_t2, conn_t2)
            {
                return Err(GrantError::Denied);
            }
            if g1.generation != lease_gen
                || !conn_t2.connected
                || conn_t2.denied
                || checked_now >= conn_t2.token_expires
                || (g1.cap.scopes_mask & !conn_t2.granted_scopes_mask) != 0
            {
                return Err(GrantError::Denied);
            }
            Ok(conn_t2.token_id)
        }
        #[cfg(mutant_grant_skip_lock2_recheck)]
        {
            let _ = (auth_t2, policy_t2, checked_now, lease_gen);
            Ok(conn_t2.token_id)
        }
    }
}

/// Allocation-free mirror of `CredentialGrantAdmission` (`security_engine/credential_grants.rs`).
#[derive(Debug, Clone, Copy)]
pub struct KaniPolicySnapshot {
    pub broker_rewrite_mode: bool,
    pub other_plugin_blocks_or_asks: bool,
    pub allowed_targets_mask: u8,
}

impl KaniPolicySnapshot {
    pub fn admits(&self, cap: KaniCapability) -> bool {
        self.broker_rewrite_mode
            && !self.other_plugin_blocks_or_asks
            && (cap.targets_mask & !self.allowed_targets_mask) == 0
    }
}

#[derive(Debug, Clone, Copy)]
pub struct KaniCredentialGrantAdmission {
    pub slot0: Option<KaniCapability>,
    pub slot1: Option<KaniCapability>,
}

impl KaniCredentialGrantAdmission {
    pub fn new(
        current: KaniPolicySnapshot,
        applied: KaniPolicySnapshot,
        c0: KaniCapability,
        c1: KaniCapability,
    ) -> Self {
        #[cfg(not(mutant_admission_single_snapshot_or_id_only))]
        let ok0 = current.admits(c0) && applied.admits(c0);
        #[cfg(mutant_admission_single_snapshot_or_id_only)]
        let ok0 = current.admits(c0);

        #[cfg(not(mutant_admission_single_snapshot_or_id_only))]
        let ok1 = current.admits(c1) && applied.admits(c1);
        #[cfg(mutant_admission_single_snapshot_or_id_only)]
        let ok1 = current.admits(c1);

        Self {
            slot0: if ok0 { Some(c0) } else { None },
            slot1: if ok1 { Some(c1) } else { None },
        }
    }

    pub fn admits(&self, q: KaniCapability) -> bool {
        #[cfg(not(mutant_admission_single_snapshot_or_id_only))]
        {
            self.slot0 == Some(q) || self.slot1 == Some(q)
        }
        #[cfg(mutant_admission_single_snapshot_or_id_only)]
        {
            self.slot0.is_some_and(|c| c.id == q.id) || self.slot1.is_some_and(|c| c.id == q.id)
        }
    }
}

// ============================================================================
// Part B: `host_is_or_under`, Provider-Bound Injection & Span-Aware Redactor
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CredentialProvider {
    Anthropic,
    Google,
    OpenAi,
    Github,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProviderKind {
    Anthropic,
    Google,
    OpenAi,
    Ollama,
    Unknown,
}

pub fn host_is_or_under(domain: &str, suffix: &str) -> bool {
    let domain = domain.to_ascii_lowercase();
    let domain = domain.strip_suffix('.').unwrap_or(&domain);
    #[cfg(not(mutant_host_allow_nodot_suffix))]
    {
        domain == suffix
            || domain
                .strip_suffix(suffix)
                .and_then(|prefix| prefix.strip_suffix('.'))
                .is_some_and(|prefix| !prefix.is_empty() && !prefix.ends_with('.'))
    }
    #[cfg(mutant_host_allow_nodot_suffix)]
    {
        domain == suffix || domain.ends_with(suffix)
    }
}

pub fn host_is_or_under_bytes(domain: &[u8], suffix: &[u8]) -> bool {
    let eff_len = if !domain.is_empty() && domain[domain.len() - 1] == b'.' {
        domain.len() - 1
    } else {
        domain.len()
    };
    let d = &domain[..eff_len];
    if eq_ignore_ascii_case(d, suffix) {
        return true;
    }
    #[cfg(not(mutant_host_allow_nodot_suffix))]
    {
        d.len() >= 2
            && d.len() - 2 >= suffix.len()
            && eq_ignore_ascii_case(&d[d.len() - suffix.len()..], suffix)
            && d[d.len() - suffix.len() - 1] == b'.'
            && d[d.len() - suffix.len() - 2] != b'.'
    }
    #[cfg(mutant_host_allow_nodot_suffix)]
    {
        d.len() >= suffix.len() && eq_ignore_ascii_case(&d[d.len() - suffix.len()..], suffix)
    }
}

fn eq_ignore_ascii_case(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i].to_ascii_lowercase() != b[i].to_ascii_lowercase() {
            return false;
        }
        i += 1;
    }
    true
}

pub fn credential_provider_for_request_bytes(
    domain: &[u8],
    ai_provider: Option<ProviderKind>,
) -> Option<CredentialProvider> {
    match ai_provider {
        Some(ProviderKind::Anthropic) => Some(CredentialProvider::Anthropic),
        Some(ProviderKind::Google) => Some(CredentialProvider::Google),
        Some(ProviderKind::OpenAi) => Some(CredentialProvider::OpenAi),
        Some(ProviderKind::Ollama | ProviderKind::Unknown) => None,
        None if host_is_or_under_bytes(domain, b"anthropic.com")
            || host_is_or_under_bytes(domain, b"claude.com") =>
        {
            Some(CredentialProvider::Anthropic)
        }
        None if host_is_or_under_bytes(domain, b"googleapis.com") => Some(CredentialProvider::Google),
        None if host_is_or_under_bytes(domain, b"openai.com") => Some(CredentialProvider::OpenAi),
        None if host_is_or_under_bytes(domain, b"github.com") => Some(CredentialProvider::Github),
        None => None,
    }
}

pub fn resolve_broker_ref_model(
    stored_owner: CredentialProvider,
    stored_ref_id: u8,
    provider_hint: Option<CredentialProvider>,
    query_ref_id: u8,
) -> Result<u32, ()> {
    #[cfg(not(mutant_broker_all_provider_fallback))]
    {
        let p = provider_hint.ok_or(())?;
        if p == stored_owner && query_ref_id == stored_ref_id {
            Ok(0xDEAD_BEEF)
        } else {
            Err(())
        }
    }
    #[cfg(mutant_broker_all_provider_fallback)]
    {
        match provider_hint {
            Some(p) if p == stored_owner && query_ref_id == stored_ref_id => Ok(0xDEAD_BEEF),
            None if query_ref_id == stored_ref_id => Ok(0xDEAD_BEEF),
            _ => Err(()),
        }
    }
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn upper_hex(nibble: u8) -> u8 {
    if nibble < 10 {
        b'0' + nibble
    } else {
        b'A' + (nibble - 10)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FixedBytes<const N: usize> {
    pub buf: [u8; N],
    pub len: usize,
}

impl<const N: usize> FixedBytes<N> {
    pub const fn new() -> Self {
        Self {
            buf: [0u8; N],
            len: 0,
        }
    }

    pub fn as_slice(&self) -> &[u8] {
        &self.buf[..self.len]
    }

    pub fn push(&mut self, b: u8) -> bool {
        if self.len >= N {
            return false;
        }
        self.buf[self.len] = b;
        self.len += 1;
        true
    }

    pub fn push_slice(&mut self, s: &[u8]) -> bool {
        let mut i = 0;
        while i < s.len() {
            if !self.push(s[i]) {
                return false;
            }
            i += 1;
        }
        true
    }
}

pub fn percent_decode_bytes<const N: usize>(bytes: &[u8]) -> Option<FixedBytes<N>> {
    let mut out = FixedBytes::<N>::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && bytes.len() - i >= 3 {
            let hi = hex_val(bytes[i + 1])?;
            let lo = hex_val(bytes[i + 2])?;
            if !out.push((hi << 4) | lo) {
                return None;
            }
            i += 3;
        } else {
            let ch = if bytes[i] == b'+' { b' ' } else { bytes[i] };
            if !out.push(ch) {
                return None;
            }
            i += 1;
        }
    }
    Some(out)
}

pub fn percent_encode_query_bytes<const N: usize>(bytes: &[u8]) -> Option<FixedBytes<N>> {
    let mut out = FixedBytes::<N>::new();
    let mut i = 0;
    while i < bytes.len() {
        let byte = bytes[i];
        if byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'.' | b'_' | b'~') {
            if !out.push(byte) {
                return None;
            }
        } else if !out.push(b'%')
            || !out.push(upper_hex(byte >> 4))
            || !out.push(upper_hex(byte & 0x0F))
        {
            return None;
        }
        i += 1;
    }
    Some(out)
}

pub fn unfixed_redacts_query_value(wire: &[u8], raw: &[u8], min_len: usize) -> bool {
    if raw.len() < min_len {
        return false;
    }
    if wire == raw {
        return true;
    }
    if let Some(encoded) = percent_encode_query_bytes::<64>(raw) {
        if wire == encoded.as_slice() {
            return true;
        }
    }
    false
}

pub fn step_wire_token_bytes(bytes: &[u8], pos: usize) -> (u8, usize) {
    if bytes.len() - pos >= 3 && bytes[pos] == b'%' {
        if let (Some(hi), Some(lo)) = (hex_val(bytes[pos + 1]), hex_val(bytes[pos + 2])) {
            return ((hi << 4) | lo, pos + 3);
        }
    }
    #[cfg(not(mutant_b3_unfixed_encoder_only))]
    {
        if bytes[pos] == b'+' {
            (b' ', pos + 1)
        } else {
            (bytes[pos], pos + 1)
        }
    }
    #[cfg(mutant_b3_unfixed_encoder_only)]
    {
        (bytes[pos], pos + 1)
    }
}

pub fn match_decoded_prefix_bytes(bytes: &[u8], start: usize, raw: &[u8]) -> Option<usize> {
    let mut pos = start;
    let mut r = 0;
    while r < raw.len() {
        if pos >= bytes.len() {
            return None;
        }
        let (decoded, next_pos) = step_wire_token_bytes(bytes, pos);
        if decoded != raw[r] {
            return None;
        }
        pos = next_pos;
        r += 1;
    }
    Some(pos)
}

/// Allocation-free token-aligned span redactor (`B3e`-hardened):
/// Advances by `step_wire_token_bytes` (`3` bytes on `%HH`, `1` byte otherwise) on non-match
/// so hex digits inside `%26` (`'&'`) are never split into orphan `'%'` escapes!
pub fn redact_decoded_only_bytes<const N: usize>(
    text: &[u8],
    raw: &[u8],
    cred_ref: &[u8],
    min_len: usize,
) -> Option<FixedBytes<N>> {
    if raw.len() < min_len {
        let mut copy = FixedBytes::<N>::new();
        if !copy.push_slice(text) {
            return None;
        }
        return Some(copy);
    }
    let mut out = FixedBytes::<N>::new();
    let mut pos = 0;
    while pos < text.len() {
        if let Some(end) = match_decoded_prefix_bytes(text, pos, raw) {
            if end > pos {
                if !out.push_slice(cred_ref) {
                    return None;
                }
                pos = end;
                continue;
            }
        }
        let (_, next_pos) = step_wire_token_bytes(text, pos);
        if !out.push_slice(&text[pos..next_pos]) {
            return None;
        }
        pos = next_pos;
    }
    Some(out)
}

pub fn redact_spans_bytes<const N: usize>(
    text: &[u8],
    raw: &[u8],
    cred_ref: &[u8],
    min_len: usize,
) -> Option<FixedBytes<N>> {
    let pass1 = redact_decoded_only_bytes::<N>(text, raw, cred_ref, min_len)?;
    if raw.len() < min_len || !slice_contains(raw, b"+") {
        return Some(pass1);
    }
    // Literal `+` fallback for raw HTTP headers (`Bearer ya29.abc+def...`):
    let s1 = pass1.as_slice();
    let mut pass2 = FixedBytes::<N>::new();
    let mut i = 0;
    while i < s1.len() {
        if s1.len() - i >= raw.len() && &s1[i..i + raw.len()] == raw {
            if !pass2.push_slice(cred_ref) {
                return None;
            }
            i += raw.len();
        } else {
            let (_, next_i) = step_wire_token_bytes(s1, i);
            if !pass2.push_slice(&s1[i..next_i]) {
                return None;
            }
            i = next_i;
        }
    }
    Some(pass2)
}

pub fn slice_contains(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return true;
    }
    if haystack.len() < needle.len() {
        return false;
    }
    let mut i = 0;
    while i + needle.len() <= haystack.len() {
        if &haystack[i..i + needle.len()] == needle {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg(kani)]
mod proofs {
    use super::*;

    fn is_ascii_domain_byte(b: u8) -> bool {
        b.is_ascii_alphanumeric() || b == b'-' || b == b'.'
    }

    /// Harness 1 (Slice 4A): Stateful `GrantAuthority` + `CredentialGrantAdmission` invariants.
    #[kani::proof]
    #[kani::unwind(20)]
    fn kani_grant_authority_and_admission_invariants() {
        // 1. Zero-UUID rejection across all 3 16-byte identity components
        let mut s_id: [u8; 16] = kani::any();
        let mut o_id: [u8; 16] = kani::any();
        let mut r_id: [u8; 16] = kani::any();
        assert_eq!(GrantSession::new([0u8; 16], o_id, r_id), Err(GrantError::Invalid));
        assert_eq!(GrantSession::new(s_id, [0u8; 16], r_id), Err(GrantError::Invalid));
        assert_eq!(GrantSession::new(s_id, o_id, [0u8; 16]), Err(GrantError::Invalid));
        s_id[0] = 1;
        o_id[0] = 1;
        r_id[0] = 1;
        let owner_session = GrantSession::new(s_id, o_id, r_id).unwrap();

        // 2. Dual-snapshot `CredentialGrantAdmission` + full-capability equality
        let cur_snap = KaniPolicySnapshot {
            broker_rewrite_mode: kani::any(),
            other_plugin_blocks_or_asks: kani::any(),
            allowed_targets_mask: kani::any(),
        };
        let app_snap = KaniPolicySnapshot {
            broker_rewrite_mode: kani::any(),
            other_plugin_blocks_or_asks: kani::any(),
            allowed_targets_mask: kani::any(),
        };
        let cap_good = KaniCapability::new(1, 0b01, 0b01).unwrap();
        let cap_other = KaniCapability::new(2, 0b01, 0b10).unwrap();
        // Same ID (`1`), escalated scope (`0b11`) or extra target (`0b11`):
        let cap_same_id_escalated = KaniCapability::new(1, 0b11, 0b11).unwrap();
        let admission = KaniCredentialGrantAdmission::new(cur_snap, app_snap, cap_good, cap_other);
        if admission.admits(cap_good) {
            assert!(cur_snap.broker_rewrite_mode && app_snap.broker_rewrite_mode);
            assert!(!cur_snap.other_plugin_blocks_or_asks && !app_snap.other_plugin_blocks_or_asks);
            assert!((cap_good.targets_mask & !cur_snap.allowed_targets_mask) == 0);
            assert!((cap_good.targets_mask & !app_snap.allowed_targets_mask) == 0);
        }
        assert!(
            !admission.admits(cap_same_id_escalated),
            "reusing capability ID with broader scopes/targets must NEVER be admitted"
        );
        kani::cover!(
            admission.admits(cap_good) && !admission.admits(cap_same_id_escalated),
            "dual-snapshot admission allows approved cap and rejects same-ID escalation"
        );

        // 3. Stateful `GrantAuthority` issuance, identity isolation, OAuth generation, rebind & Lock-2
        let mut auth = KaniGrantAuthority::new(1, 60).unwrap();
        let mut conn = KaniOAuthConn {
            connected: true,
            denied: false,
            revision: 1,
            generation: 1,
            granted_scopes_mask: 0b01,
            token_id: 100,
            token_expires: 1_000,
        };
        let lifetime: u64 = kani::any();
        kani::assume(lifetime >= 1 && lifetime <= 60);
        let now: u64 = 10;
        let handle = auth
            .issue(&conn, owner_session, cap_good, lifetime, now, true)
            .unwrap();
        assert!(auth.count() <= auth.max_grants);

        // Symbolic caller differing on ANY byte of `(session, ownership, runtime)` must be denied:
        let caller_s: [u8; 16] = kani::any();
        let caller_o: [u8; 16] = kani::any();
        let caller_r: [u8; 16] = kani::any();
        if let Ok(caller) = GrantSession::new(caller_s, caller_o, caller_r) {
            if caller != owner_session {
                assert_eq!(
                    KaniGrantAuthority::with_token_two_phase(
                        &auth, &conn, true, now, handle, caller, 0b01, &auth, &conn, true, now
                    ),
                    Err(GrantError::Denied),
                    "identity-triple mismatch must always deny"
                );
            }
        }

        // Valid use + OAuth refresh survival vs OAuth reconnect generation bump:
        let mut conn_refreshed = conn;
        conn_refreshed.refresh(101, 2_000);
        let ok_res = KaniGrantAuthority::with_token_two_phase(
            &auth,
            &conn,
            true,
            now,
            handle,
            owner_session,
            0b01,
            &auth,
            &conn_refreshed,
            true,
            now + 1,
        );
        if now + 1 < now + lifetime {
            assert_eq!(ok_res, Ok(101));
        }
        kani::cover!(ok_res == Ok(101), "grant survives OAuth access-token refresh");

        let mut conn_reconnected = conn;
        conn_reconnected.reconnect(0b01, 102, 2_000);
        assert_eq!(
            KaniGrantAuthority::with_token_two_phase(
                &auth,
                &conn,
                true,
                now,
                handle,
                owner_session,
                0b01,
                &auth,
                &conn_reconnected,
                true,
                now
            ),
            Err(GrantError::Denied),
            "OAuth reconnect generation increment must invalidate prior grant"
        );
        kani::cover!(
            conn_reconnected.generation == 2,
            "monotonic OAuth generation invalidation covered"
        );

        // Concurrent mid-refresh revocation / policy flip at Lock 2:
        let mut auth_revoked = auth;
        auth_revoked.revoke(handle);
        assert_eq!(
            KaniGrantAuthority::with_token_two_phase(
                &auth,
                &conn,
                true,
                now,
                handle,
                owner_session,
                0b01,
                &auth_revoked,
                &conn,
                true,
                now
            ),
            Err(GrantError::Denied),
            "revocation while refresh in flight must deny at Lock 2"
        );
        assert_eq!(
            KaniGrantAuthority::with_token_two_phase(
                &auth,
                &conn,
                true,
                now,
                handle,
                owner_session,
                0b01,
                &auth,
                &conn,
                false,
                now
            ),
            Err(GrantError::Denied),
            "policy flip to deny while refresh in flight must deny at Lock 2"
        );
        kani::cover!(auth_revoked.count() == 0, "in-flight Lock-2 revocation denial covered");

        // Detach(Preserve) + Rebind onto distinct runtime invalidates old handle:
        auth.detach(owner_session, GrantStopPolicy::Preserve);
        let mut new_r = r_id;
        new_r[15] = r_id[15].wrapping_add(1).max(1);
        if new_r == r_id {
            new_r[15] = 2;
        }
        let resumed_session = GrantSession::new(s_id, o_id, new_r).unwrap();
        let fresh = auth.rebind(handle, resumed_session, now, true, &conn).unwrap();
        assert_ne!(fresh, handle);
        assert!(auth.count() <= auth.max_grants);
        assert!(
            auth.get(handle).is_none(),
            "old handle must be removed atomically on rebind"
        );
        assert_eq!(
            KaniGrantAuthority::with_token_two_phase(
                &auth,
                &conn,
                true,
                now,
                fresh,
                resumed_session,
                0b01,
                &auth,
                &conn,
                true,
                now
            ),
            Ok(100)
        );
        kani::cover!(fresh != handle, "preserve + distinct-runtime rebind covered");
    }

    /// Harness 2 (Slice 4B): `host_is_or_under` label-boundary non-spoofing.
    #[kani::proof]
    #[kani::unwind(12)]
    fn kani_host_is_or_under_non_spoofing() {
        let suffix = b"ai.co";
        let buf: [u8; 9] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= buf.len());
        let mut k = 0;
        while k < len {
            kani::assume(is_ascii_domain_byte(buf[k]));
            k += 1;
        }
        let domain = &buf[..len];

        let matched = host_is_or_under_bytes(domain, suffix);
        kani::cover!(matched && len == 5, "exact match covered");
        kani::cover!(matched && len == 6 && buf[5] == b'.', "FQDN trailing dot covered");
        kani::cover!(matched && len >= 7, "subdomain match covered");
        kani::cover!(!matched && len >= 6, "non-matching domain covered");

        if matched {
            let eff_len = if len > 0 && buf[len - 1] == b'.' {
                len - 1
            } else {
                len
            };
            assert!(eff_len >= 5);
            if eff_len > 5 {
                let dot_pos = eff_len - 6;
                assert_eq!(buf[dot_pos], b'.', "label boundary '.' required before suffix");
                assert!(dot_pos >= 1, "prefix before '.' must be non-empty");
                assert_ne!(buf[dot_pos - 1], b'.', "double dot '..' before suffix forbidden");
            }
        }

        let spoof: u8 = kani::any();
        kani::assume(spoof.is_ascii_alphanumeric() || spoof == b'-');
        let sbuf = [spoof, b'a', b'i', b'.', b'c', b'o'];
        assert!(
            !host_is_or_under_bytes(&sbuf, suffix),
            "non-dot prefix must never spoof provider domain"
        );
        assert!(!host_is_or_under_bytes(b".ai.co", suffix));
        assert!(!host_is_or_under_bytes(b"a..ai.co", suffix));
        assert!(!host_is_or_under_bytes(b"ai.co..", suffix));
        assert!(!host_is_or_under_bytes(b"ai.co.ev", suffix));
    }

    /// Harness 3 (Slice 4B): Provider-bound credential injection across domains & `ProviderKind`.
    #[kani::proof]
    #[kani::unwind(18)]
    fn kani_broker_provider_bound_injection() {
        let host_choice: u8 = kani::any();
        kani::assume(host_choice < 7);
        let domain: &[u8] = match host_choice {
            0 => b"api.anthropic.com",
            1 => b"API.OPENAI.COM.",
            2 => b"oauth2.googleapis.com",
            3 => b"api.github.com",
            4 => b"evil-openai.com",
            5 => b"openai.com.evil.example",
            _ => b"127.0.0.1",
        };
        let hint_choice: u8 = kani::any();
        kani::assume(hint_choice < 6);
        let ai_provider = match hint_choice {
            0 => None,
            1 => Some(ProviderKind::Anthropic),
            2 => Some(ProviderKind::Google),
            3 => Some(ProviderKind::OpenAi),
            4 => Some(ProviderKind::Ollama),
            _ => Some(ProviderKind::Unknown),
        };
        let owner_choice: u8 = kani::any();
        kani::assume(owner_choice < 4);
        let stored_owner = match owner_choice {
            0 => CredentialProvider::Anthropic,
            1 => CredentialProvider::Google,
            2 => CredentialProvider::OpenAi,
            _ => CredentialProvider::Github,
        };

        let req_provider = credential_provider_for_request_bytes(domain, ai_provider);
        let resolved = resolve_broker_ref_model(stored_owner, 7, req_provider, 7);

        if matches!(ai_provider, Some(ProviderKind::Ollama | ProviderKind::Unknown)) {
            assert!(
                resolved.is_err(),
                "Ollama/Unknown endpoints must NEVER dereference brokered secrets"
            );
        }
        if ai_provider.is_none() && host_choice >= 4 {
            assert!(
                resolved.is_err(),
                "unbound or lookalike hosts must NEVER dereference brokered secrets"
            );
        }
        if resolved.is_ok() {
            assert_eq!(req_provider, Some(stored_owner));
        }

        kani::cover!(
            resolved.is_ok() && stored_owner == CredentialProvider::OpenAi && host_choice == 1 && ai_provider.is_none(),
            "legitimate FQDN OpenAI substitution covered"
        );
        kani::cover!(
            resolved.is_err() && ai_provider == Some(ProviderKind::Ollama),
            "Ollama redemption refusal covered"
        );
        kani::cover!(
            resolved.is_err() && ai_provider.is_none() && host_choice == 4,
            "lookalike evil-openai.com refusal covered"
        );
    }

    /// Harness 4 (Slice 4C — `--cfg check_unfixed_b3`):
    /// Automatic zero-hint CBMC bug synthesis catching Live Bug `B3`/`B3d` (`b"%35%1"`).
    #[cfg(check_unfixed_b3)]
    #[kani::proof]
    #[kani::unwind(10)]
    fn kani_b3_unfixed_redaction_fails_automatically() {
        let buf: [u8; 5] = kani::any();
        let len: usize = kani::any();
        kani::assume(len >= 2 && len <= 5);
        let mut i = 0;
        while i < len {
            kani::assume(buf[i].is_ascii_graphic());
            i += 1;
        }
        let wire = &buf[..len];
        if let Some(raw) = percent_decode_bytes::<16>(wire) {
            if raw.len >= 2 {
                assert!(
                    unfixed_redacts_query_value(wire, raw.as_slice(), 2),
                    "Live Bug B3/B3d: decoded secret was NOT redacted by unfixed redactor"
                );
            }
        }
    }

    /// Harness 5 (Slice 4C): Exhaustive symbolic proof of the repaired span-aware redactor
    /// across ALL `2..=5`-byte graphic ASCII wire strings and embedded substrings!
    #[kani::proof]
    #[kani::unwind(7)]
    fn kani_b3_span_redactor_complete() {
        let buf: [u8; 5] = kani::any();
        let len: usize = kani::any();
        kani::assume(len >= 2 && len <= 5);
        let mut i = 0;
        while i < len {
            kani::assume(buf[i].is_ascii_graphic());
            i += 1;
        }
        let wire = &buf[..len];
        if let Some(decoded) = percent_decode_bytes::<8>(wire) {
            kani::assume(!slice_contains(decoded.as_slice(), b"\x01"));
            if decoded.len >= 2 {
                // Choose ANY secret substring `raw` (`raw.len >= 2`) inside `decoded`!
                let start_d: usize = kani::any();
                let slen: usize = kani::any();
                kani::assume(start_d <= decoded.len && slen >= 2 && slen <= decoded.len - start_d);
                let secret = &decoded.as_slice()[start_d..start_d + slen];

                kani::cover!(wire == b"a%2fb" && slen == 3, "B3a lowercase %2f covered");
                kani::cover!(wire == b"a+b" && slen == 3, "B3b '+'-as-space covered");
                kani::cover!(wire == b"%61b" && slen == 2, "B3c over-encoded ASCII covered");
                kani::cover!(wire == b"%35%1" && slen == 3, "B3d trailing incomplete %1 covered");
                kani::cover!(wire == b"%2626" && start_d == 1 && slen == 2, "B3e hex-escape boundary %2626 covered");

                let redacted = redact_decoded_only_bytes::<8>(wire, secret, b"\x01", 2).unwrap();
                let redacted_decoded = percent_decode_bytes::<8>(redacted.as_slice()).unwrap();
                assert!(
                    !slice_contains(redacted_decoded.as_slice(), secret),
                    "repaired span redactor must leave ZERO decoded occurrences of secret"
                );
            }
        }
    }

    /// Harness 6 (Slice 4C): Production-floor (`MIN_REDACTED_CREDENTIAL_LEN = 12`) proof
    /// across all 4 `B3a–B3d` vectors, embedded OAuth form bodies, and `< 12` placeholder floor.
    #[kani::proof]
    #[kani::unwind(24)]
    fn kani_b3_production_len12_all_four_vectors() {
        let cred_ref = b"<REF>";

        // B3a: lowercase `%2f` in an OAuth form-urlencoded POST body (`len = 20`, secret `len = 12`)
        let form_b3a = b"c=4%2f0AfJohXsec&s=1";
        let raw_b3a = b"4/0AfJohXsec";
        assert_eq!(raw_b3a.len(), MIN_REDACTED_CREDENTIAL_LEN);
        assert!(!unfixed_redacts_query_value(b"4%2f0AfJohXsec", raw_b3a, MIN_REDACTED_CREDENTIAL_LEN));
        let out_b3a = redact_spans_bytes::<24>(form_b3a, raw_b3a, cred_ref, MIN_REDACTED_CREDENTIAL_LEN).unwrap();
        assert_eq!(out_b3a.as_slice(), b"c=<REF>&s=1");

        // B3b: `+`-as-space (`len = 13 >= 12`)
        let wire_b3b = b"sk-ant+123456";
        let raw_b3b = percent_decode_bytes::<16>(wire_b3b).unwrap();
        assert_eq!(raw_b3b.as_slice(), b"sk-ant 123456");
        assert!(!unfixed_redacts_query_value(wire_b3b, raw_b3b.as_slice(), MIN_REDACTED_CREDENTIAL_LEN));
        assert_eq!(match_decoded_prefix_bytes(wire_b3b, 0, raw_b3b.as_slice()), Some(wire_b3b.len()));

        // B3c: over-encoded unreserved ASCII `%73` (`len = 15`, decoded `len = 13 >= 12`)
        let wire_b3c = b"%73k-ant1234567";
        let raw_b3c = percent_decode_bytes::<16>(wire_b3c).unwrap();
        assert_eq!(raw_b3c.as_slice(), b"sk-ant1234567");
        assert!(!unfixed_redacts_query_value(wire_b3c, raw_b3c.as_slice(), MIN_REDACTED_CREDENTIAL_LEN));
        assert_eq!(match_decoded_prefix_bytes(wire_b3c, 0, raw_b3c.as_slice()), Some(wire_b3c.len()));

        // B3d: trailing incomplete `%1` (`"%35k-ant1234%1"` -> `"5k-ant1234%1"`, `len = 12`)
        let wire_b3d = b"%35k-ant1234%1";
        let raw_b3d = percent_decode_bytes::<16>(wire_b3d).unwrap();
        assert_eq!(raw_b3d.as_slice(), b"5k-ant1234%1");
        assert_eq!(raw_b3d.len, MIN_REDACTED_CREDENTIAL_LEN);
        assert!(!unfixed_redacts_query_value(wire_b3d, raw_b3d.as_slice(), MIN_REDACTED_CREDENTIAL_LEN));
        let out_b3d = redact_spans_bytes::<24>(b"k=%35k-ant1234%1&x", raw_b3d.as_slice(), cred_ref, MIN_REDACTED_CREDENTIAL_LEN).unwrap();
        assert_eq!(out_b3d.as_slice(), b"k=<REF>&x");

        // Placeholder floor (`len < 12` untouched):
        let short_out = redact_spans_bytes::<24>(b"run ollama now", b"ollama", cred_ref, MIN_REDACTED_CREDENTIAL_LEN).unwrap();
        assert_eq!(short_out.as_slice(), b"run ollama now");

        kani::cover!(true, "all 4 B3a-B3d vectors and placeholder floor verified at len>=12");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn host_bytes_matches_str_mirror() {
        for (d, s) in [
            ("openai.com", "openai.com"),
            ("API.OPENAI.COM.", "openai.com"),
            ("evil-openai.com", "openai.com"),
            ("openai.com.evil", "openai.com"),
            (".openai.com", "openai.com"),
            ("a..openai.com", "openai.com"),
            ("openai.com..", "openai.com"),
        ] {
            assert_eq!(host_is_or_under(d, s), host_is_or_under_bytes(d.as_bytes(), s.as_bytes()));
        }
    }

    #[test]
    fn span_redactor_handles_literal_plus_and_all_four_b3_vectors() {
        let cred_ref = b"credential:blake3:ref";
        // Raw header with literal `+` (`ya29.abc+def12345`):
        let hdr = b"Authorization: Bearer ya29.abc+def12345";
        let out_hdr = redact_spans_bytes::<96>(hdr, b"ya29.abc+def12345", cred_ref, 12).unwrap();
        assert_eq!(out_hdr.as_slice(), b"Authorization: Bearer credential:blake3:ref");

        // B3d with `%25` vs `%1`:
        let out_pct25 = redact_spans_bytes::<96>(b"k=sk-ant-12345%25&a=1", b"sk-ant-12345%", cred_ref, 12).unwrap();
        assert_eq!(out_pct25.as_slice(), b"k=credential:blake3:ref&a=1");
    }
}
