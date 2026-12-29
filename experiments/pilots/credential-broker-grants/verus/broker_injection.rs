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

//! Slice 4B: Unbounded `host_is_or_under` & Provider-Bound `credential_broker` Injection.
//!
//! Zero `assume`, zero `admit`, zero `external_body`, zero `unsafe`.
//! Proves:
//!   1. `host_is_or_under` exact label-boundary semantics + unbounded non-spoofing
//!      (`evil-openai.com`, `openai.com.evil.example`, `.openai.com`, `a..openai.com`,
//!      `openai.com..` all rejected; `API.OPENAI.COM.` single FQDN trailing dot accepted).
//!   2. `credential_provider_for_request` maps `ProviderKind::Ollama` and `ProviderKind::Unknown`
//!      strictly to `None` (preventing local/unknown endpoints from redeeming provider secrets).
//!   3. `resolve_broker_reference` & `substitute_brokered_upstream_credentials` enforce strict
//!      **Provider-Bound Non-Exfiltration**: a `credential:blake3:` reference owned by provider `P`
//!      is dereferenced to plaintext ONLY when `credential_provider_for_request == Some(P)`.
//!   4. `detect_http_credential_known_prefix_guard` refuses cross-provider token capture when
//!      a known-prefix token (`sk-ant-*`, `sk-*`, `AIza*`, `ya29.*`, `ghp_*`) is sent to a
//!      mismatched destination.

use vstd::prelude::*;
use crate::spec::*;
use crate::crypto_tcb::*;

verus! {

pub fn to_ascii_lower_vec(bytes: &Vec<u8>) -> (out: Vec<u8>)
    ensures out@ == ascii_lower_seq(bytes@),
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < bytes.len()
        invariant
            i <= bytes.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == ascii_lower_byte(bytes@[k]),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        let lb = if b'A' <= b && b <= b'Z' { b + 32 } else { b };
        out.push(lb);
        i += 1;
    }
    proof {
        assert(out@ =~= ascii_lower_seq(bytes@));
    }
    out
}

pub fn slice_eq_range(a: &Vec<u8>, a_start: usize, b: &Vec<u8>, len: usize) -> (eq: bool)
    requires
        a_start + len <= a.len(),
        len <= b.len(),
    ensures
        eq <==> (a@.subrange(a_start as int, (a_start + len) as int) == b@.subrange(0, len as int)),
{
    let mut i: usize = 0;
    while i < len
        invariant
            i <= len,
            a_start + len <= a.len(),
            len <= b.len(),
            forall|k: int| 0 <= k < i ==> a@[a_start as int + k] == b@[k],
        decreases len - i,
    {
        if a[a_start + i] != b[i] {
            proof {
                assert(a@.subrange(a_start as int, (a_start + len) as int)[i as int] == a@[a_start as int + i as int]);
                assert(b@.subrange(0, len as int)[i as int] == b@[i as int]);
            }
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@.subrange(a_start as int, (a_start + len) as int) =~= b@.subrange(0, len as int));
    }
    true
}

/// Executable `host_is_or_under` mirroring `crates/capsem-core/src/credential_broker.rs:616-624`.
pub fn host_is_or_under(domain: &Vec<u8>, suffix: &Vec<u8>) -> (res: bool)
    ensures res == spec_host_is_or_under(domain@, suffix@),
{
    let mut lower = to_ascii_lower_vec(domain);
    if lower.len() > 0 && lower[lower.len() - 1] == b'.' {
        let _ = lower.pop();
    }
    proof {
        assert(lower@ =~= normalize_host(domain@));
    }
    let dlen = lower.len();
    let slen = suffix.len();
    if dlen == slen && slice_eq_range(&lower, 0, suffix, slen) {
        proof {
            assert(lower@.subrange(0, dlen as int) =~= lower@);
            assert(suffix@.subrange(0, slen as int) =~= suffix@);
            assert(lower@ =~= suffix@);
        }
        return true;
    }

    #[cfg(not(mutant_host_allow_nodot_suffix))]
    {
        if dlen >= 2
            && dlen - 2 >= slen
            && slice_eq_range(&lower, dlen - slen, suffix, slen)
            && lower[dlen - slen - 1] == b'.'
            && lower[dlen - slen - 2] != b'.'
        {
            proof {
                assert(suffix@.subrange(0, slen as int) =~= suffix@);
                assert(lower@.subrange((dlen - slen) as int, dlen as int) =~= suffix@);
            }
            return true;
        }
        proof {
            if dlen == slen {
                assert(lower@.subrange(0, dlen as int) =~= lower@);
                assert(suffix@.subrange(0, slen as int) =~= suffix@);
            }
            if dlen >= 2 && dlen - 2 >= slen {
                assert(suffix@.subrange(0, slen as int) =~= suffix@);
            }
        }
        false
    }
    #[cfg(mutant_host_allow_nodot_suffix)]
    {
        // Mutant M6: omits the `.` label-boundary check (`evil-openai.com` spoofing)!
        if dlen >= slen && slice_eq_range(&lower, dlen - slen, suffix, slen) {
            return true;
        }
        false
    }
}

fn make_anthropic_suffix() -> (v: Vec<u8>)
    ensures v@ == spec_anthropic_domain(),
{
    let mut v: Vec<u8> = Vec::new();
    v.push(b'a'); v.push(b'n'); v.push(b't'); v.push(b'h'); v.push(b'r');
    v.push(b'o'); v.push(b'p'); v.push(b'i'); v.push(b'c'); v.push(b'.');
    v.push(b'c'); v.push(b'o'); v.push(b'm');
    proof { assert(v@ =~= spec_anthropic_domain()); }
    v
}

fn make_claude_suffix() -> (v: Vec<u8>)
    ensures v@ == spec_claude_domain(),
{
    let mut v: Vec<u8> = Vec::new();
    v.push(b'c'); v.push(b'l'); v.push(b'a'); v.push(b'u'); v.push(b'd');
    v.push(b'e'); v.push(b'.'); v.push(b'c'); v.push(b'o'); v.push(b'm');
    proof { assert(v@ =~= spec_claude_domain()); }
    v
}

fn make_googleapis_suffix() -> (v: Vec<u8>)
    ensures v@ == spec_googleapis_domain(),
{
    let mut v: Vec<u8> = Vec::new();
    v.push(b'g'); v.push(b'o'); v.push(b'o'); v.push(b'g'); v.push(b'l');
    v.push(b'e'); v.push(b'a'); v.push(b'p'); v.push(b'i'); v.push(b's');
    v.push(b'.'); v.push(b'c'); v.push(b'o'); v.push(b'm');
    proof { assert(v@ =~= spec_googleapis_domain()); }
    v
}

fn make_openai_suffix() -> (v: Vec<u8>)
    ensures v@ == spec_openai_domain(),
{
    let mut v: Vec<u8> = Vec::new();
    v.push(b'o'); v.push(b'p'); v.push(b'e'); v.push(b'n'); v.push(b'a');
    v.push(b'i'); v.push(b'.'); v.push(b'c'); v.push(b'o'); v.push(b'm');
    proof { assert(v@ =~= spec_openai_domain()); }
    v
}

fn make_github_suffix() -> (v: Vec<u8>)
    ensures v@ == spec_github_domain(),
{
    let mut v: Vec<u8> = Vec::new();
    v.push(b'g'); v.push(b'i'); v.push(b't'); v.push(b'h'); v.push(b'u');
    v.push(b'b'); v.push(b'.'); v.push(b'c'); v.push(b'o'); v.push(b'm');
    proof { assert(v@ =~= spec_github_domain()); }
    v
}

/// Mirrors `credential_provider_for_request` (`credential_broker.rs:590-607`).
pub fn credential_provider_for_request(
    domain: &Vec<u8>,
    ai_provider: Option<ProviderKind>,
) -> (res: Option<CredentialProvider>)
    ensures res == spec_credential_provider_for_request(domain@, ai_provider),
{
    match ai_provider {
        Some(ProviderKind::Anthropic) => Some(CredentialProvider::Anthropic),
        Some(ProviderKind::Google) => Some(CredentialProvider::Google),
        Some(ProviderKind::OpenAi) => Some(CredentialProvider::OpenAi),
        Some(ProviderKind::Ollama) => None,
        Some(ProviderKind::Unknown) => None,
        None => {
            let anth = make_anthropic_suffix();
            let claude = make_claude_suffix();
            if host_is_or_under(domain, &anth) || host_is_or_under(domain, &claude) {
                return Some(CredentialProvider::Anthropic);
            }
            let goog = make_googleapis_suffix();
            if host_is_or_under(domain, &goog) {
                return Some(CredentialProvider::Google);
            }
            let oai = make_openai_suffix();
            if host_is_or_under(domain, &oai) {
                return Some(CredentialProvider::OpenAi);
            }
            let gh = make_github_suffix();
            if host_is_or_under(domain, &gh) {
                return Some(CredentialProvider::Github);
            }
            None
        }
    }
}

pub fn provider_eq(a: CredentialProvider, b: CredentialProvider) -> (eq: bool)
    ensures eq == (a == b),
{
    match (a, b) {
        (CredentialProvider::Anthropic, CredentialProvider::Anthropic) => true,
        (CredentialProvider::Google, CredentialProvider::Google) => true,
        (CredentialProvider::OpenAi, CredentialProvider::OpenAi) => true,
        (CredentialProvider::Github, CredentialProvider::Github) => true,
        _ => false,
    }
}

pub fn bytes_eq(a: &Vec<u8>, b: &Vec<u8>) -> (eq: bool)
    ensures eq == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    slice_eq_range(a, 0, b, a.len()) && {
        proof {
            assert(a@.subrange(0, a@.len() as int) =~= a@);
            assert(b@.subrange(0, b@.len() as int) =~= b@);
        }
        true
    }
}

pub struct StoredBrokerEntry {
    pub provider: CredentialProvider,
    pub credential_ref: Vec<u8>,
    pub raw_secret: Vec<u8>,
}

pub struct ExecBrokerStore {
    pub entries: Vec<StoredBrokerEntry>,
}

pub open spec fn spec_store_lookup_for_provider(
    entries: Seq<StoredBrokerEntry>,
    provider: CredentialProvider,
    cred_ref: Seq<u8>,
) -> Option<Seq<u8>>
    decreases entries.len(),
{
    if entries.len() == 0 {
        None
    } else if entries[0].provider == provider && entries[0].credential_ref@ == cred_ref {
        Some(entries[0].raw_secret@)
    } else {
        spec_store_lookup_for_provider(entries.subrange(1, entries.len() as int), provider, cred_ref)
    }
}

fn clone_bytes(v: &Vec<u8>) -> (out: Vec<u8>)
    ensures out@ == v@,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            out@ == v@.subrange(0, i as int),
        decreases v.len() - i,
    {
        out.push(v[i]);
        i += 1;
    }
    proof {
        assert(v@.subrange(0, v@.len() as int) =~= v@);
    }
    out
}

impl ExecBrokerStore {
    pub fn resolve_for_provider(
        &self,
        provider: CredentialProvider,
        cred_ref: &Vec<u8>,
    ) -> (res: Option<Vec<u8>>)
        ensures
            match res {
                Some(raw) => spec_store_lookup_for_provider(self.entries@, provider, cred_ref@) == Some(raw@),
                None => spec_store_lookup_for_provider(self.entries@, provider, cred_ref@).is_none(),
            },
    {
        proof {
            assert(self.entries@.subrange(0, self.entries@.len() as int) =~= self.entries@);
        }
        self.resolve_from(0, provider, cred_ref)
    }

    fn resolve_from(
        &self,
        idx: usize,
        provider: CredentialProvider,
        cred_ref: &Vec<u8>,
    ) -> (res: Option<Vec<u8>>)
        requires idx <= self.entries.len(),
        ensures
            match res {
                Some(raw) => spec_store_lookup_for_provider(
                    self.entries@.subrange(idx as int, self.entries@.len() as int),
                    provider,
                    cred_ref@,
                ) == Some(raw@),
                None => spec_store_lookup_for_provider(
                    self.entries@.subrange(idx as int, self.entries@.len() as int),
                    provider,
                    cred_ref@,
                ).is_none(),
            },
        decreases self.entries.len() - idx,
    {
        let sub = Ghost(self.entries@.subrange(idx as int, self.entries@.len() as int));
        if idx == self.entries.len() {
            proof { assert(sub@.len() == 0); }
            return None;
        }
        let e = &self.entries[idx];
        if provider_eq(e.provider, provider) && bytes_eq(&e.credential_ref, cred_ref) {
            proof { assert(sub@[0] == self.entries@[idx as int]); }
            return Some(clone_bytes(&e.raw_secret));
        }
        proof {
            assert(sub@[0] == self.entries@[idx as int]);
            assert(sub@.subrange(1, sub@.len() as int) =~= self.entries@.subrange((idx + 1) as int, self.entries@.len() as int));
        }
        self.resolve_from(idx + 1, provider, cred_ref)
    }
}

/// Mirrors `resolve_broker_reference` (`credential_broker.rs:533-547`).
/// Refuses resolution unconditionally when `provider_hint` is `None`.
pub fn resolve_broker_reference(
    store: &ExecBrokerStore,
    provider_hint: Option<CredentialProvider>,
    cred_ref: &Vec<u8>,
) -> (res: Result<Vec<u8>, ()>)
    ensures
        match res {
            Ok(raw) => {
                provider_hint.is_some()
                && spec_store_lookup_for_provider(store.entries@, provider_hint.unwrap(), cred_ref@) == Some(raw@)
            }
            Err(()) => {
                provider_hint.is_none()
                || spec_store_lookup_for_provider(store.entries@, provider_hint.unwrap(), cred_ref@).is_none()
            }
        },
{
    #[cfg(not(mutant_broker_all_provider_fallback))]
    {
        let provider = match provider_hint {
            Some(p) => p,
            None => return Err(()),
        };
        match store.resolve_for_provider(provider, cred_ref) {
            Some(raw) => Ok(raw),
            None => Err(()),
        }
    }
    #[cfg(mutant_broker_all_provider_fallback)]
    {
        // Mutant M7: legacy all-provider fallback when `provider_hint == None`!
        match provider_hint {
            Some(p) => match store.resolve_for_provider(p, cred_ref) {
                Some(raw) => Ok(raw),
                None => Err(()),
            },
            None => {
                if let Some(raw) = store.resolve_for_provider(CredentialProvider::Anthropic, cred_ref) {
                    return Ok(raw);
                }
                if let Some(raw) = store.resolve_for_provider(CredentialProvider::OpenAi, cred_ref) {
                    return Ok(raw);
                }
                Err(())
            }
        }
    }
}

pub fn is_broker_reference_exec(val: &Vec<u8>) -> (ok: bool)
    ensures ok == spec_is_broker_reference(val@),
{
    if val.len() != 82 {
        return false;
    }
    let mut prefix: Vec<u8> = Vec::new();
    prefix.push(b'c'); prefix.push(b'r'); prefix.push(b'e'); prefix.push(b'd');
    prefix.push(b'e'); prefix.push(b'n'); prefix.push(b't'); prefix.push(b'i');
    prefix.push(b'a'); prefix.push(b'l'); prefix.push(b':'); prefix.push(b'b');
    prefix.push(b'l'); prefix.push(b'a'); prefix.push(b'k'); prefix.push(b'e');
    prefix.push(b'3'); prefix.push(b':');
    proof { assert(prefix@ =~= spec_broker_ref_prefix()); }
    if !slice_eq_range(val, 0, &prefix, 18) {
        proof { assert(prefix@.subrange(0, 18) =~= prefix@); }
        return false;
    }
    proof { assert(prefix@.subrange(0, 18) =~= prefix@); }
    let mut i: usize = 18;
    while i < 82
        invariant
            18 <= i <= 82,
            val@.len() == 82,
            forall|k: int| 18 <= k < i ==> spec_is_lower_hex_byte(#[trigger] val@[k]),
        decreases 82 - i,
    {
        let b = val[i];
        let hex = (b'0' <= b && b <= b'9') || (b'a' <= b && b <= b'f');
        if !hex {
            return false;
        }
        i += 1;
    }
    true
}

/// Mirrors `substitute_brokered_upstream_credentials` (`credential_broker.rs:445-531`)
/// over a request destination `(domain, ai_provider)` and a candidate reference carrier
/// (either a `Bearer <ref>` / raw header value or a percent-decoded query parameter).
pub fn substitute_brokered_carrier(
    store: &ExecBrokerStore,
    domain: &Vec<u8>,
    ai_provider: Option<ProviderKind>,
    carrier_ref: &Vec<u8>,
) -> (res: Result<Option<Vec<u8>>, ()>)
    ensures
        match res {
            Ok(None) => !spec_is_broker_reference(carrier_ref@),
            Ok(Some(raw)) => {
                spec_is_broker_reference(carrier_ref@)
                && spec_credential_provider_for_request(domain@, ai_provider).is_some()
                && {
                    let bound_p = spec_credential_provider_for_request(domain@, ai_provider).unwrap();
                    spec_store_lookup_for_provider(store.entries@, bound_p, carrier_ref@) == Some(raw@)
                }
            }
            Err(()) => {
                spec_is_broker_reference(carrier_ref@)
                && (spec_credential_provider_for_request(domain@, ai_provider).is_none()
                    || spec_store_lookup_for_provider(
                        store.entries@,
                        spec_credential_provider_for_request(domain@, ai_provider).unwrap(),
                        carrier_ref@,
                    ).is_none())
            }
        },
{
    if !is_broker_reference_exec(carrier_ref) {
        return Ok(None);
    }
    let provider_hint = credential_provider_for_request(domain, ai_provider);
    let raw = resolve_broker_reference(store, provider_hint, carrier_ref)?;
    Ok(Some(raw))
}

/// Mirrors `detect_http_credential_with_provider` known-prefix guard (`credential_broker.rs:146-150`).
pub fn capture_allowed_for_known_token(
    domain: &Vec<u8>,
    ai_provider: Option<ProviderKind>,
    known_token_owner: Option<CredentialProvider>,
) -> (ok: bool)
    ensures
        ok <==> match known_token_owner {
            Some(tp) => spec_credential_provider_for_request(domain@, ai_provider) == Some(tp),
            None => spec_credential_provider_for_request(domain@, ai_provider).is_some(),
        },
{
    let req_p = credential_provider_for_request(domain, ai_provider);
    match known_token_owner {
        Some(tp) => match req_p {
            Some(rp) => provider_eq(rp, tp),
            None => false,
        },
        None => req_p.is_some(),
    }
}

/// Mirrors `substitute_credential_value` (`credential_broker.rs:258-260`).
pub fn broker_mint_reference(provider: CredentialProvider, raw_secret: &Vec<u8>) -> (cred_ref: Vec<u8>)
    ensures
        cred_ref@ == spec_blake3_ref(provider, raw_secret@),
        spec_is_broker_reference(cred_ref@),
        forall|i: int| 0 <= i < cred_ref@.len() ==> cred_ref@[i] != b'%' && cred_ref@[i] != b'+',
{
    sys_blake3_credential_ref(provider, raw_secret)
}

// ============================================================================
// Top-Level Security Theorems for `host_is_or_under` & Provider Injection
// ============================================================================

/// Theorem 4B.1 (Unbounded Non-Spoofing Prefix Rejection):
/// For ANY prefix `p` (`p.len() >= 1`) not ending in `b'.'` and ANY canonical
/// lowercase suffix `suffix` (`suffix.len() >= 1`, not ending in `b'.'`),
/// `p + suffix` NEVER satisfies `spec_host_is_or_under(p + suffix, suffix)`!
pub proof fn theorem_host_non_spoofing_unbounded(p: Seq<u8>, suffix: Seq<u8>)
    requires
        p.len() >= 1,
        p[p.len() - 1] != b'.',
        suffix.len() >= 1,
        suffix[suffix.len() - 1] != b'.',
        ascii_lower_seq(suffix) == suffix,
        ascii_lower_seq(p) == p,
    ensures
        !spec_host_is_or_under(p + suffix, suffix),
{
    let combined = p + suffix;
    assert(ascii_lower_seq(combined) =~= combined);
    assert(combined[combined.len() - 1] == suffix[suffix.len() - 1]);
    assert(normalize_host(combined) =~= combined);
    assert(combined.len() > suffix.len());
    assert(combined[combined.len() - suffix.len() - 1] == p[p.len() - 1]);
}

/// Theorem 4B.2 (Double-Dot & Leading-Dot Rejection):
/// `.suffix`, `prefix..suffix`, and `suffix..` NEVER satisfy `spec_host_is_or_under`.
pub proof fn theorem_host_rejects_empty_labels(prefix: Seq<u8>, suffix: Seq<u8>)
    requires
        suffix.len() >= 1,
        suffix[0] != b'.',
        suffix[suffix.len() - 1] != b'.',
        ascii_lower_seq(suffix) == suffix,
        ascii_lower_seq(prefix) == prefix,
    ensures
        !spec_host_is_or_under(seq![b'.'] + suffix, suffix),
        !spec_host_is_or_under(prefix + seq![b'.', b'.'] + suffix, suffix),
        !spec_host_is_or_under(suffix + seq![b'.', b'.'], suffix),
{
    let lead = seq![b'.'] + suffix;
    assert(ascii_lower_seq(lead) =~= lead);
    assert(lead[lead.len() - 1] == suffix[suffix.len() - 1]);
    assert(normalize_host(lead) =~= lead);
    assert(lead.len() == suffix.len() + 1);

    let dbl = prefix + seq![b'.', b'.'] + suffix;
    assert(ascii_lower_seq(dbl) =~= dbl);
    assert(dbl[dbl.len() - 1] == suffix[suffix.len() - 1]);
    assert(normalize_host(dbl) =~= dbl);
    assert(dbl.len() >= suffix.len() + 2);
    assert(dbl[dbl.len() - suffix.len() - 2] == b'.');

    let trail2 = suffix + seq![b'.', b'.'];
    assert(ascii_lower_seq(trail2) =~= trail2);
    assert(trail2[trail2.len() - 1] == b'.');
    let stripped = suffix + seq![b'.'];
    assert(trail2.subrange(0, trail2.len() - 1) =~= stripped);
    assert(normalize_host(trail2) =~= stripped);
    assert(stripped.len() == suffix.len() + 1);
}

/// Theorem 4B.3 (Provider-Bound Non-Exfiltration):
/// If every entry in `store` for `cred_ref` belongs exclusively to `owner_provider`,
/// and `spec_credential_provider_for_request(domain, ai_provider) != Some(owner_provider)`
/// (covering `Ollama`, `Unknown`, unbound hosts, lookalike domains, and cross-provider hosts),
/// no lookup can ever resolve `cred_ref`!
pub proof fn theorem_provider_bound_non_exfiltration(
    entries: Seq<StoredBrokerEntry>,
    owner_provider: CredentialProvider,
    domain: Seq<u8>,
    ai_provider: Option<ProviderKind>,
    cred_ref: Seq<u8>,
)
    requires
        spec_credential_provider_for_request(domain, ai_provider) != Some(owner_provider),
        forall|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).credential_ref@ == cred_ref
            ==> entries[i].provider == owner_provider,
    ensures
        match spec_credential_provider_for_request(domain, ai_provider) {
            None => true,
            Some(bound_p) => spec_store_lookup_for_provider(entries, bound_p, cred_ref).is_none(),
        },
    decreases entries.len(),
{
    if let Some(bound_p) = spec_credential_provider_for_request(domain, ai_provider) {
        assert(bound_p != owner_provider);
        if entries.len() > 0 {
            if entries[0].credential_ref@ == cred_ref {
                assert(entries[0].provider == owner_provider);
            }
            let tail = entries.subrange(1, entries.len() as int);
            assert forall|i: int| 0 <= i < tail.len() && (#[trigger] tail[i]).credential_ref@ == cred_ref
                implies tail[i].provider == owner_provider by {
                assert(tail[i] == entries[i + 1]);
            }
            theorem_provider_bound_non_exfiltration(tail, owner_provider, domain, ai_provider, cred_ref);
        }
    }
}

} // verus!
