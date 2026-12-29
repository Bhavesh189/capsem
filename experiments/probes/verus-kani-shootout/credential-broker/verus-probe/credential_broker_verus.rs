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

//! Track 3: Unbounded Verus proof for Capsem's `credential_broker.rs`
//! (`host_is_or_under` label-boundary non-spoofing + Live Bug `B3` percent-decode /
//! query-redaction mismatch and verified repair).
//!
//! ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe`.
//!
//! Run with:
//!   verus credential_broker_verus.rs
//!
//! Mutant anti-vacuity checks (MUST fail verification):
//!   verus --cfg mutant_host_allow_nodot_suffix credential_broker_verus.rs
//!   verus --cfg mutant_b3_skip_plus_decode credential_broker_verus.rs

use vstd::prelude::*;

verus! {

pub const MIN_REDACTED_CREDENTIAL_LEN: usize = 12;

// ============================================================================
// Part 1: Unbounded `host_is_or_under` label-boundary non-spoofing
// ============================================================================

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
/// (`crates/capsem-core/src/credential_broker.rs:616-624`), for ARBITRARY length!
pub open spec fn spec_host_is_or_under(domain: Seq<u8>, suffix: Seq<u8>) -> bool {
    let d = normalize_host(domain);
    d == suffix
        || (d.len() >= suffix.len() + 2
            && d.subrange(d.len() - suffix.len(), d.len() as int) == suffix
            && d[d.len() - suffix.len() - 1] == b'.'
            && d[d.len() - suffix.len() - 2] != b'.')
}

fn to_ascii_lower_vec(bytes: &Vec<u8>) -> (out: Vec<u8>)
    ensures
        out@ == ascii_lower_seq(bytes@),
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

fn slice_eq_range(a: &Vec<u8>, a_start: usize, b: &Vec<u8>, len: usize) -> (eq: bool)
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

/// Executable `host_is_or_under` mirroring `credential_broker.rs:616-624`.
pub fn host_is_or_under(domain: &Vec<u8>, suffix: &Vec<u8>) -> (res: bool)
    ensures
        res == spec_host_is_or_under(domain@, suffix@),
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
        // Mutant M4: omits the '.' label-boundary check!
        if dlen >= slen && slice_eq_range(&lower, dlen - slen, suffix, slen) {
            return true;
        }
        false
    }
}

/// Corollary (Unbounded Non-Spoofing): for ANY prefix `p` whose last byte is NOT `.`
/// and ANY lowercase non-empty `suffix` without trailing `.`, `p + suffix` NEVER matches!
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

// ============================================================================
// Part 2: `percent_decode`, Live Bug B3 Catch, and Unbounded Repaired Redaction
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

fn hex_val(b: u8) -> (out: Option<u8>)
    ensures out == spec_hex_val(b),
{
    if b'0' <= b && b <= b'9' {
        Some(b - b'0')
    } else if b'a' <= b && b <= b'f' {
        Some(b - b'a' + 10)
    } else if b'A' <= b && b <= b'F' {
        Some(b - b'A' + 10)
    } else {
        None
    }
}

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

/// Executable `percent_decode` matching `crates/capsem-core/src/credential_broker.rs:626-650`.
pub fn percent_decode(bytes: &Vec<u8>) -> (res: Option<Vec<u8>>)
    ensures
        match res {
            Some(v) => spec_percent_decode(bytes@) == Some(v@),
            None => spec_percent_decode(bytes@).is_none(),
        }
{
    proof {
        assert(bytes@.subrange(0, bytes@.len() as int) =~= bytes@);
    }
    percent_decode_from(bytes, 0)
}

fn percent_decode_from(bytes: &Vec<u8>, idx: usize) -> (res: Option<Vec<u8>>)
    requires
        idx <= bytes.len(),
    ensures
        match res {
            Some(v) => spec_percent_decode(bytes@.subrange(idx as int, bytes@.len() as int)) == Some(v@),
            None => spec_percent_decode(bytes@.subrange(idx as int, bytes@.len() as int)).is_none(),
        }
    decreases bytes.len() - idx,
{
    let tail_ghost = Ghost(bytes@.subrange(idx as int, bytes@.len() as int));
    if idx == bytes.len() {
        proof {
            assert(tail_ghost@.len() == 0);
        }
        return Some(Vec::new());
    }
    let b = bytes[idx];
    if b == b'%' && bytes.len() - idx >= 3 {
        let hi_opt = hex_val(bytes[idx + 1]);
        let lo_opt = hex_val(bytes[idx + 2]);
        match (hi_opt, lo_opt) {
            (Some(hi), Some(lo)) => {
                let decoded_byte: u8 = hi * 16 + lo;
                proof {
                    assert(tail_ghost@.subrange(3, tail_ghost@.len() as int) =~= bytes@.subrange((idx + 3) as int, bytes@.len() as int));
                }
                let rest = percent_decode_from(bytes, idx + 3)?;
                let mut out = Vec::new();
                out.push(decoded_byte);
                let mut k: usize = 0;
                while k < rest.len()
                    invariant
                        k <= rest.len(),
                        out@ == seq![decoded_byte] + rest@.subrange(0, k as int),
                    decreases rest.len() - k,
                {
                    out.push(rest[k]);
                    k += 1;
                }
                proof {
                    assert(rest@.subrange(0, rest@.len() as int) =~= rest@);
                    assert(out@ =~= seq![decoded_byte] + rest@);
                }
                Some(out)
            }
            _ => {
                proof {
                    assert(tail_ghost@[0] == b'%');
                }
                None
            }
        }
    } else {
        #[cfg(not(mutant_b3_skip_plus_decode))]
        let ch: u8 = if b == b'+' { b' ' } else { b };
        #[cfg(mutant_b3_skip_plus_decode)]
        let ch: u8 = b; // Mutant M5: fails to decode '+' as space!

        proof {
            assert(tail_ghost@.subrange(1, tail_ghost@.len() as int) =~= bytes@.subrange((idx + 1) as int, bytes@.len() as int));
        }
        let rest = percent_decode_from(bytes, idx + 1)?;
        let mut out = Vec::new();
        out.push(ch);
        let mut k: usize = 0;
        while k < rest.len()
            invariant
                k <= rest.len(),
                out@ == seq![ch] + rest@.subrange(0, k as int),
            decreases rest.len() - k,
        {
            out.push(rest[k]);
            k += 1;
        }
        proof {
            assert(rest@.subrange(0, rest@.len() as int) =~= rest@);
            assert(out@ =~= seq![ch] + rest@);
        }
        Some(out)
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

/// Exact spec of `percent_encode_query_value` (`credential_broker.rs:652-662`):
/// ALWAYS emits UPPERCASE hex (`%2F`, `%20`) and NEVER `+`.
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
/// on a single query parameter value: only matches exact `raw` or uppercase `percent_encode_query_value(raw)`.
pub open spec fn spec_unfixed_redacts_query_value(wire: Seq<u8>, raw: Seq<u8>) -> bool {
    raw.len() >= MIN_REDACTED_CREDENTIAL_LEN
        && (wire == raw || wire == spec_percent_encode_query_value(raw))
}

/// Helper lemma: step-by-step unfolding of `spec_percent_decode` (avoids Verus `by (compute)`
/// symbolic-interpreter blowup on 15-byte `Seq::subrange` chains).
proof fn lemma_decode_plain_prefix(s: Seq<u8>, n: int)
    requires
        0 <= n <= s.len(),
        forall|i: int| 0 <= i < n ==> s[i] != b'%' && s[i] != b'+',
        spec_percent_decode(s.subrange(n, s.len() as int)).is_some(),
    ensures
        spec_percent_decode(s) == Some(
            s.subrange(0, n) + spec_percent_decode(s.subrange(n, s.len() as int)).unwrap()
        ),
    decreases n,
{
    if n == 0 {
        assert(s.subrange(0, s.len() as int) =~= s);
        assert(s.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + spec_percent_decode(s).unwrap() =~= spec_percent_decode(s).unwrap());
    } else {
        let tail = s.subrange(1, s.len() as int);
        assert(tail.subrange(n - 1, tail.len() as int) =~= s.subrange(n, s.len() as int));
        lemma_decode_plain_prefix(tail, n - 1);
        assert(s.subrange(0, n) =~= seq![s[0]] + tail.subrange(0, n - 1));
    }
}

proof fn lemma_encode_unreserved_prefix(s: Seq<u8>, n: int)
    requires
        0 <= n <= s.len(),
        forall|i: int| 0 <= i < n ==> is_unreserved_byte(s[i]),
    ensures
        spec_percent_encode_query_value(s)
            == s.subrange(0, n) + spec_percent_encode_query_value(s.subrange(n, s.len() as int)),
    decreases n,
{
    if n == 0 {
        assert(s.subrange(0, s.len() as int) =~= s);
        assert(s.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + spec_percent_encode_query_value(s) =~= spec_percent_encode_query_value(s));
    } else {
        let tail = s.subrange(1, s.len() as int);
        assert(tail.subrange(n - 1, tail.len() as int) =~= s.subrange(n, s.len() as int));
        lemma_encode_unreserved_prefix(tail, n - 1);
        assert(s.subrange(0, n) =~= seq![s[0]] + tail.subrange(0, n - 1));
    }
}

/// Theorem B3a (Mechanical Proof of Live Bug B3 — Lowercase `%2f` Leakage):
/// Witness `wire = "sk-ant%2f123456"` decodes to 13-byte secret `"sk-ant/123456"`
/// (`>= MIN_REDACTED_CREDENTIAL_LEN`), yet `spec_unfixed_redacts_query_value` is FALSE!
pub proof fn theorem_b3_lowercase_hex_leak_witness()
    ensures
        exists|wire: Seq<u8>, raw: Seq<u8>|
            raw.len() >= MIN_REDACTED_CREDENTIAL_LEN
            && spec_percent_decode(wire) == Some(raw)
            && !spec_unfixed_redacts_query_value(wire, raw),
{
    let wire: Seq<u8> = seq![
        b's', b'k', b'-', b'a', b'n', b't',
        b'%', b'2', b'f',
        b'1', b'2', b'3', b'4', b'5', b'6'
    ];
    let raw: Seq<u8> = seq![
        b's', b'k', b'-', b'a', b'n', b't',
        b'/',
        b'1', b'2', b'3', b'4', b'5', b'6'
    ];
    let digits: Seq<u8> = seq![b'1', b'2', b'3', b'4', b'5', b'6'];
    let wire_mid = wire.subrange(6, 15);
    assert(wire_mid.subrange(3, 9) =~= digits);
    assert(digits.subrange(6, 6) =~= Seq::<u8>::empty());
    lemma_decode_plain_prefix(digits, 6);
    assert(spec_percent_decode(digits) == Some(digits));
    assert(wire_mid[0] == b'%' && wire_mid[1] == b'2' && wire_mid[2] == b'f');
    assert(spec_hex_val(b'2') == Some(2u8) && spec_hex_val(b'f') == Some(15u8));
    assert(((2u8) * 16 + (15u8)) as u8 == b'/');
    assert(spec_percent_decode(wire_mid) == Some(seq![b'/'] + digits));
    lemma_decode_plain_prefix(wire, 6);
    assert(wire.subrange(0, 6) + (seq![b'/'] + digits) =~= raw);
    assert(spec_percent_decode(wire) == Some(raw));

    let raw_mid = raw.subrange(6, 13);
    assert(raw_mid.subrange(1, 7) =~= digits);
    lemma_encode_unreserved_prefix(digits, 6);
    assert(spec_percent_encode_query_value(digits) == digits);
    assert(!is_unreserved_byte(b'/'));
    assert(upper_hex_nibble((b'/' / 16) as u8) == b'2');
    assert(upper_hex_nibble((b'/' % 16) as u8) == b'F');
    assert(spec_percent_encode_query_value(raw_mid) == seq![b'%', b'2', b'F'] + digits);
    lemma_encode_unreserved_prefix(raw, 6);
    let enc = spec_percent_encode_query_value(raw);
    assert(enc == raw.subrange(0, 6) + (seq![b'%', b'2', b'F'] + digits));
    assert(wire[8] == b'f' && enc[8] == b'F');
    assert(wire != raw);
    assert(wire != enc);
    assert(!spec_unfixed_redacts_query_value(wire, raw));
}

/// Theorem B3b (Mechanical Proof of Live Bug B3 — Form-Urlencoded `+`-as-Space Leakage):
/// Witness `wire = "sk-ant+123456"` decodes to 13-byte secret `"sk-ant 123456"`,
/// yet `spec_unfixed_redacts_query_value` is FALSE because encoder emits `%20`!
pub proof fn theorem_b3_plus_space_leak_witness()
    ensures
        exists|wire: Seq<u8>, raw: Seq<u8>|
            raw.len() >= MIN_REDACTED_CREDENTIAL_LEN
            && spec_percent_decode(wire) == Some(raw)
            && !spec_unfixed_redacts_query_value(wire, raw),
{
    let wire: Seq<u8> = seq![
        b's', b'k', b'-', b'a', b'n', b't',
        b'+',
        b'1', b'2', b'3', b'4', b'5', b'6'
    ];
    let raw: Seq<u8> = seq![
        b's', b'k', b'-', b'a', b'n', b't',
        b' ',
        b'1', b'2', b'3', b'4', b'5', b'6'
    ];
    let digits: Seq<u8> = seq![b'1', b'2', b'3', b'4', b'5', b'6'];
    let wire_mid = wire.subrange(6, 13);
    assert(wire_mid.subrange(1, 7) =~= digits);
    assert(digits.subrange(6, 6) =~= Seq::<u8>::empty());
    lemma_decode_plain_prefix(digits, 6);
    assert(spec_percent_decode(digits) == Some(digits));
    assert(wire_mid[0] == b'+');
    assert(spec_percent_decode(wire_mid) == Some(seq![b' '] + digits));
    lemma_decode_plain_prefix(wire, 6);
    assert(wire.subrange(0, 6) + (seq![b' '] + digits) =~= raw);
    assert(spec_percent_decode(wire) == Some(raw));

    let raw_mid = raw.subrange(6, 13);
    assert(raw_mid.subrange(1, 7) =~= digits);
    lemma_encode_unreserved_prefix(digits, 6);
    assert(spec_percent_encode_query_value(digits) == digits);
    assert(!is_unreserved_byte(b' '));
    assert(upper_hex_nibble((b' ' / 16) as u8) == b'2');
    assert(upper_hex_nibble((b' ' % 16) as u8) == b'0');
    assert(spec_percent_encode_query_value(raw_mid) == seq![b'%', b'2', b'0'] + digits);
    lemma_encode_unreserved_prefix(raw, 6);
    let enc = spec_percent_encode_query_value(raw);
    assert(enc == raw.subrange(0, 6) + (seq![b'%', b'2', b'0'] + digits));
    assert(wire[6] == b'+' && raw[6] == b' ');
    assert(wire.len() == 13 && enc.len() == 15);
    assert(wire != raw && wire != enc);
    assert(!spec_unfixed_redacts_query_value(wire, raw));
}

/// Repaired executable query-value redactor (unbounded length!):
/// Proves Theorem B3c: for EVERY arbitrary-length wire value `wire` and observed secret
/// `raw` (`raw.len() >= MIN_REDACTED_CREDENTIAL_LEN`), whenever `spec_percent_decode(wire) == Some(raw)`,
/// `redact_query_value_repaired` ALWAYS returns `cred_ref` — closing `%2f`, `+`, AND `%61`!
pub fn redact_query_value_repaired(
    wire: &Vec<u8>,
    raw: &Vec<u8>,
    cred_ref: &Vec<u8>,
) -> (out: Vec<u8>)
    ensures
        (raw@.len() >= MIN_REDACTED_CREDENTIAL_LEN && spec_percent_decode(wire@) == Some(raw@))
            ==> out@ == cred_ref@,
{
    if raw.len() < MIN_REDACTED_CREDENTIAL_LEN {
        return clone_vec(wire);
    }
    if let Some(decoded) = percent_decode(wire) {
        if decoded.len() == raw.len() && slice_eq_range(&decoded, 0, raw, raw.len()) {
            proof {
                assert(decoded@.subrange(0, decoded@.len() as int) =~= decoded@);
                assert(raw@.subrange(0, raw@.len() as int) =~= raw@);
                assert(decoded@ =~= raw@);
            }
            return clone_vec(cred_ref);
        }
    }
    clone_vec(wire)
}

fn clone_vec(v: &Vec<u8>) -> (out: Vec<u8>)
    ensures out@ == v@,
{
    let mut out = Vec::new();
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

pub fn main() {}

} // verus!
