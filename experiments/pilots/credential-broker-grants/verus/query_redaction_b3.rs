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

//! Slice 4C: `percent_decode`, All 4 Live Bug `B3` Witnesses (`B3a`–`B3d`), and
//! Unbounded Span-Aware Redactor + Token-Alignment Completeness Proofs.
//!
//! Zero `assume`, zero `admit`, zero `external_body`, zero `unsafe`.
//! Proves:
//!   1. `percent_decode` matches `spec_percent_decode` (`credential_broker.rs:626-650`).
//!   2. Constructive production-length (`MIN_REDACTED_CREDENTIAL_LEN = 12`) leak witnesses
//!      for all 4 Live Bug `B3` bypass vectors:
//!        - `B3a`: lowercase hex `%2f` (`"sk-ant%2f123456"` -> `"sk-ant/123456"`),
//!        - `B3b`: form-urlencoded `+`-as-space (`"sk-ant+123456"` -> `"sk-ant 123456"`),
//!        - `B3c`: over-encoded unreserved ASCII `%73` (`"%73k-ant1234567"` -> `"sk-ant1234567"`),
//!        - `B3d`: trailing incomplete percent escape `%1` (`"%35k-ant12345%1"` -> `"5k-ant12345%1"`).
//!   3. Executable span-aware redactor `redact_decoded_spans` (`step_wire_token` +
//!      `match_decoded_prefix`) matching `spec_redact_decoded_spans`.
//!   4. `theorem_whole_value_redaction_complete_unbounded`: for ANY wire string `wire` and
//!      observed secret `raw` (`raw.len() >= 12`), if `spec_percent_decode(wire) == Some(raw)`,
//!      then `redact_decoded_spans(wire, raw, cred_ref)` returns `cred_ref`!
//!   5. `theorem_token_alignment_substring_completeness`: for ANY valid wire string `wire`
//!      (`spec_percent_decode(wire) == Some(decoded)`) and ANY secret `raw` (`raw.len() >= 1`)
//!      embedded at ANY offset `a` inside `decoded`, there exists an exact token-aligned byte
//!      span `wire[start..end]` where `spec_match_decoded_prefix(wire, start, raw) == Some(end)`
//!      and `spec_percent_decode(wire.subrange(start, end)) == Some(raw)`!

use vstd::prelude::*;
use crate::spec::*;
use crate::broker_injection::slice_eq_range;

verus! {

pub fn hex_val(b: u8) -> (out: Option<u8>)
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

/// Executable `percent_decode` mirroring `crates/capsem-core/src/credential_broker.rs:626-650`.
pub fn percent_decode(bytes: &Vec<u8>) -> (res: Option<Vec<u8>>)
    ensures
        match res {
            Some(v) => spec_percent_decode(bytes@) == Some(v@),
            None => spec_percent_decode(bytes@).is_none(),
        },
{
    proof {
        assert(bytes@.subrange(0, bytes@.len() as int) =~= bytes@);
    }
    percent_decode_from(bytes, 0)
}

fn percent_decode_from(bytes: &Vec<u8>, idx: usize) -> (res: Option<Vec<u8>>)
    requires idx <= bytes.len(),
    ensures
        match res {
            Some(v) => spec_percent_decode(bytes@.subrange(idx as int, bytes@.len() as int)) == Some(v@),
            None => spec_percent_decode(bytes@.subrange(idx as int, bytes@.len() as int)).is_none(),
        },
    decreases bytes.len() - idx,
{
    let tail_ghost = Ghost(bytes@.subrange(idx as int, bytes@.len() as int));
    if idx == bytes.len() {
        proof { assert(tail_ghost@.len() == 0); }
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
                    assert(tail_ghost@.subrange(3, tail_ghost@.len() as int)
                        =~= bytes@.subrange((idx + 3) as int, bytes@.len() as int));
                }
                let rest = percent_decode_from(bytes, idx + 3)?;
                let mut out: Vec<u8> = Vec::new();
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
                proof { assert(tail_ghost@[0] == b'%'); }
                None
            }
        }
    } else {
        let ch: u8 = if b == b'+' { b' ' } else { b };
        proof {
            assert(tail_ghost@.subrange(1, tail_ghost@.len() as int)
                =~= bytes@.subrange((idx + 1) as int, bytes@.len() as int));
        }
        let rest = percent_decode_from(bytes, idx + 1)?;
        let mut out: Vec<u8> = Vec::new();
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

// ============================================================================
// Helper Lemmas for Unfolding `spec_percent_decode` & `spec_percent_encode_query_value`
// ============================================================================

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

// ============================================================================
// Constructive Proofs of ALL FOUR Live Bug `B3` Bypass Vectors (`B3a`–`B3d`)
// ============================================================================

/// Theorem B3a (Lowercase Hex `%2f` Leak at `MIN_REDACTED_CREDENTIAL_LEN = 12`):
/// `"sk-ant%2f123456"` decodes to `"sk-ant/123456"` (`13` bytes), yet unfixed redaction fails!
pub proof fn theorem_b3a_lowercase_hex_leak_witness()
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
    assert(wire != raw && wire != enc);
    assert(!spec_unfixed_redacts_query_value(wire, raw));
}

/// Theorem B3b (Form-Urlencoded `+`-as-Space Leak at `MIN_REDACTED_CREDENTIAL_LEN = 12`):
/// `"sk-ant+123456"` decodes to `"sk-ant 123456"` (`13` bytes), yet unfixed redaction fails!
pub proof fn theorem_b3b_plus_space_leak_witness()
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
    assert(wire.len() == 13 && enc.len() == 15);
    assert(wire[6] == b'+' && raw[6] == b' ');
    assert(wire != raw && wire != enc);
    assert(!spec_unfixed_redacts_query_value(wire, raw));
}

/// Theorem B3c (Over-Encoded Unreserved ASCII `%73` Leak at `MIN_REDACTED_CREDENTIAL_LEN = 12`):
/// `"%73k-ant1234567"` decodes `%73` -> `'s'` (`"sk-ant1234567"`, `13` unreserved bytes),
/// whereas `percent_encode_query_value("sk-ant1234567")` leaves `'s'` unencoded!
pub proof fn theorem_b3c_overencoded_ascii_leak_witness()
    ensures
        exists|wire: Seq<u8>, raw: Seq<u8>|
            raw.len() >= MIN_REDACTED_CREDENTIAL_LEN
            && spec_percent_decode(wire) == Some(raw)
            && !spec_unfixed_redacts_query_value(wire, raw),
{
    let wire: Seq<u8> = seq![
        b'%', b'7', b'3',
        b'k', b'-', b'a', b'n', b't', b'1', b'2', b'3', b'4', b'5', b'6', b'7'
    ];
    let tail: Seq<u8> = seq![
        b'k', b'-', b'a', b'n', b't', b'1', b'2', b'3', b'4', b'5', b'6', b'7'
    ];
    let raw: Seq<u8> = seq![b's'] + tail;
    assert(wire.subrange(3, 15) =~= tail);
    assert(tail.subrange(12, 12) =~= Seq::<u8>::empty());
    lemma_decode_plain_prefix(tail, 12);
    assert(spec_percent_decode(tail) == Some(tail));
    assert(spec_hex_val(b'7') == Some(7u8) && spec_hex_val(b'3') == Some(3u8));
    assert(((7u8) * 16 + (3u8)) as u8 == b's');
    assert(spec_percent_decode(wire) == Some(raw));

    assert(raw.subrange(13, 13) =~= Seq::<u8>::empty());
    lemma_encode_unreserved_prefix(raw, 13);
    assert(spec_percent_encode_query_value(raw) =~= raw);
    assert(wire.len() == 15 && raw.len() == 13);
    assert(!spec_unfixed_redacts_query_value(wire, raw));
}

/// Theorem B3d (Trailing Incomplete Percent-Escape `%1` Leak at `MIN_REDACTED_CREDENTIAL_LEN = 12`):
/// Discovered via Kani CBMC (`b"%35%1"`): `wire = "%35k-ant12345%1"` (`15` bytes) decodes `%35` -> `'5'`
/// and passes trailing `"%1"` (`len == 2 < 3` at `credential_broker.rs:632`) through literally as `"%1"`,
/// yielding `raw = "5k-ant12345%1"` (`13` bytes), while `percent_encode_query_value(raw)` re-encodes
/// `'%'` into `"%25"` (`"5k-ant12345%251"`), so BOTH `wire == raw` and `wire == enc` are FALSE!
pub proof fn theorem_b3d_trailing_incomplete_percent_leak_witness()
    ensures
        exists|wire: Seq<u8>, raw: Seq<u8>|
            raw.len() >= MIN_REDACTED_CREDENTIAL_LEN
            && spec_percent_decode(wire) == Some(raw)
            && !spec_unfixed_redacts_query_value(wire, raw),
{
    let mid: Seq<u8> = seq![b'k', b'-', b'a', b'n', b't', b'1', b'2', b'3', b'4', b'5'];
    let trail: Seq<u8> = seq![b'%', b'1'];
    let wire: Seq<u8> = seq![b'%', b'3', b'5'] + mid + trail;
    let raw: Seq<u8> = seq![b'5'] + mid + trail;

    // 1. Decode trailing `"%1"` (`len == 2 < 3`): falls through literally to `"%1"`.
    let one_seq: Seq<u8> = seq![b'1'];
    assert(trail.len() == 2);
    assert(trail.subrange(1, 2) =~= one_seq);
    assert(one_seq.subrange(1, 1) =~= Seq::<u8>::empty());
    lemma_decode_plain_prefix(one_seq, 1);
    assert(spec_percent_decode(one_seq) == Some(one_seq));
    assert(spec_percent_decode(trail) == Some(seq![b'%'] + one_seq));
    assert(seq![b'%'] + one_seq =~= trail);

    // 2. Decode `mid + trail` -> `mid + trail`, then `%35` -> `'5'`.
    let mid_trail = mid + trail;
    assert(mid_trail.subrange(10, 12) =~= trail);
    lemma_decode_plain_prefix(mid_trail, 10);
    assert(mid_trail.subrange(0, 10) + trail =~= mid_trail);
    assert(spec_percent_decode(mid_trail) == Some(mid_trail));

    assert(wire.subrange(3, 15) =~= mid_trail);
    assert(spec_hex_val(b'3') == Some(3u8) && spec_hex_val(b'5') == Some(5u8));
    assert(((3u8) * 16 + (5u8)) as u8 == b'5');
    assert(seq![b'5'] + mid_trail =~= raw);
    assert(spec_percent_decode(wire) == Some(raw));

    // 3. Encode `raw = "5k-ant12345%1"` -> `"5k-ant12345%251"`.
    assert(one_seq.subrange(1, 1) =~= Seq::<u8>::empty());
    assert(is_unreserved_byte(b'1'));
    lemma_encode_unreserved_prefix(one_seq, 1);
    assert(one_seq.subrange(0, 1) =~= one_seq);
    assert(one_seq + Seq::<u8>::empty() =~= one_seq);
    assert(spec_percent_encode_query_value(one_seq) == one_seq);
    assert(trail.subrange(1, 2) =~= one_seq);
    assert(!is_unreserved_byte(b'%'));
    assert(upper_hex_nibble((b'%' / 16) as u8) == b'2');
    assert(upper_hex_nibble((b'%' % 16) as u8) == b'5');
    assert(spec_percent_encode_query_value(trail) == seq![b'%', b'2', b'5', b'1']);

    assert(raw.subrange(11, 13) =~= trail);
    lemma_encode_unreserved_prefix(raw, 11);
    let enc = spec_percent_encode_query_value(raw);
    assert(enc == raw.subrange(0, 11) + seq![b'%', b'2', b'5', b'1']);
    assert(wire.len() == 15 && raw.len() == 13 && enc.len() == 15);
    assert(wire[0] == b'%' && enc[0] == b'5');
    assert(wire != raw && wire != enc);
    assert(!spec_unfixed_redacts_query_value(wire, raw));
}

// ============================================================================
// Executable Repaired Span-Aware Redactor & Unbounded Completeness Proofs
// ============================================================================

/// Executable deterministic wire-token step matching `spec_step_wire_token`.
pub fn step_wire_token(bytes: &Vec<u8>, pos: usize) -> (out: (u8, usize))
    requires pos < bytes.len(),
    ensures
        (out.0, out.1 as int) == spec_step_wire_token(bytes@, pos as int),
        pos < out.1 <= bytes.len(),
{
    if bytes.len() - pos >= 3 && bytes[pos] == b'%' {
        if let (Some(hi), Some(lo)) = (hex_val(bytes[pos + 1]), hex_val(bytes[pos + 2])) {
            return (hi * 16 + lo, pos + 3);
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
        // Mutant M8: fails to decode form-urlencoded `+` as space (`B3b` re-injection)!
        (bytes[pos], pos + 1)
    }
}

/// Executable prefix span matcher matching `spec_match_decoded_prefix`.
pub fn match_decoded_prefix(bytes: &Vec<u8>, start: usize, raw: &Vec<u8>) -> (res: Option<usize>)
    requires start <= bytes.len(),
    ensures
        match res {
            Some(end) => {
                spec_match_decoded_prefix(bytes@, start as int, raw@) == Some(end as int)
                && start <= end <= bytes.len()
                && (raw@.len() > 0 ==> start < end)
            }
            None => spec_match_decoded_prefix(bytes@, start as int, raw@).is_none(),
        },
{
    proof {
        assert(raw@.subrange(0, raw@.len() as int) =~= raw@);
    }
    match_decoded_prefix_loop(bytes, start, raw, 0)
}

fn match_decoded_prefix_loop(
    bytes: &Vec<u8>,
    pos: usize,
    raw: &Vec<u8>,
    r_idx: usize,
) -> (res: Option<usize>)
    requires
        pos <= bytes.len(),
        r_idx <= raw.len(),
    ensures
        match res {
            Some(end) => {
                spec_match_decoded_prefix(
                    bytes@,
                    pos as int,
                    raw@.subrange(r_idx as int, raw@.len() as int),
                ) == Some(end as int)
                && pos <= end <= bytes.len()
                && (r_idx < raw.len() ==> pos < end)
            }
            None => spec_match_decoded_prefix(
                bytes@,
                pos as int,
                raw@.subrange(r_idx as int, raw@.len() as int),
            ).is_none(),
        },
    decreases raw.len() - r_idx,
{
    let rem = Ghost(raw@.subrange(r_idx as int, raw@.len() as int));
    if r_idx == raw.len() {
        proof { assert(rem@.len() == 0); }
        return Some(pos);
    }
    if pos == bytes.len() {
        proof { assert(rem@.len() > 0); }
        return None;
    }
    let (decoded_byte, next_pos) = step_wire_token(bytes, pos);
    if decoded_byte != raw[r_idx] {
        proof { assert(rem@[0] == raw@[r_idx as int]); }
        return None;
    }
    proof {
        assert(rem@[0] == raw@[r_idx as int]);
        assert(rem@.subrange(1, rem@.len() as int) =~= raw@.subrange((r_idx + 1) as int, raw@.len() as int));
    }
    match_decoded_prefix_loop(bytes, next_pos, raw, r_idx + 1)
}

/// Executable greedy left-to-right span-aware redactor matching `spec_redact_decoded_spans`.
pub fn redact_decoded_spans(
    bytes: &Vec<u8>,
    raw: &Vec<u8>,
    cred_ref: &Vec<u8>,
) -> (out: Vec<u8>)
    ensures out@ == spec_redact_decoded_spans(bytes@, 0, raw@, cred_ref@),
{
    redact_decoded_spans_from(bytes, 0, raw, cred_ref)
}

fn redact_decoded_spans_from(
    bytes: &Vec<u8>,
    pos: usize,
    raw: &Vec<u8>,
    cred_ref: &Vec<u8>,
) -> (out: Vec<u8>)
    requires pos <= bytes.len(),
    ensures out@ == spec_redact_decoded_spans(bytes@, pos as int, raw@, cred_ref@),
    decreases bytes.len() - pos,
{
    if pos == bytes.len() || raw.len() < MIN_REDACTED_CREDENTIAL_LEN {
        let mut rest: Vec<u8> = Vec::new();
        let mut i: usize = pos;
        while i < bytes.len()
            invariant
                pos <= i <= bytes.len(),
                rest@ == bytes@.subrange(pos as int, i as int),
            decreases bytes.len() - i,
        {
            rest.push(bytes[i]);
            i += 1;
        }
        return rest;
    }
    match match_decoded_prefix(bytes, pos, raw) {
        Some(end) => {
            let tail = redact_decoded_spans_from(bytes, end, raw, cred_ref);
            let mut out: Vec<u8> = Vec::new();
            let mut k: usize = 0;
            while k < cred_ref.len()
                invariant
                    k <= cred_ref.len(),
                    out@ == cred_ref@.subrange(0, k as int),
                decreases cred_ref.len() - k,
            {
                out.push(cred_ref[k]);
                k += 1;
            }
            proof { assert(cred_ref@.subrange(0, cred_ref@.len() as int) =~= cred_ref@); }
            let mut j: usize = 0;
            while j < tail.len()
                invariant
                    j <= tail.len(),
                    out@ == cred_ref@ + tail@.subrange(0, j as int),
                decreases tail.len() - j,
            {
                out.push(tail[j]);
                j += 1;
            }
            proof { assert(tail@.subrange(0, tail@.len() as int) =~= tail@); }
            out
        }
        None => {
            let (_, step_next) = step_wire_token(bytes, pos);
            let tail = redact_decoded_spans_from(bytes, step_next, raw, cred_ref);
            let mut out: Vec<u8> = Vec::new();
            let mut m: usize = pos;
            while m < step_next
                invariant
                    pos <= m <= step_next,
                    step_next <= bytes.len(),
                    out@ == bytes@.subrange(pos as int, m as int),
                decreases step_next - m,
            {
                out.push(bytes[m]);
                m += 1;
            }
            let tok_ghost = Ghost(bytes@.subrange(pos as int, step_next as int));
            let mut j: usize = 0;
            while j < tail.len()
                invariant
                    j <= tail.len(),
                    out@ == tok_ghost@ + tail@.subrange(0, j as int),
                decreases tail.len() - j,
            {
                out.push(tail[j]);
                j += 1;
            }
            proof { assert(tail@.subrange(0, tail@.len() as int) =~= tail@); }
            out
        }
    }
}

/// Core inductive prefix-splitting lemma for `spec_percent_decode`:
/// Whenever `spec_percent_decode(wire[pos..]) == Some(decoded)` and `0 <= k <= decoded.len()`,
/// `spec_match_decoded_prefix(wire, pos, decoded[0..k])` returns `Some(end)` with `pos <= end <= wire.len()`
/// such that BOTH `spec_percent_decode(wire[pos..end]) == Some(decoded[0..k])` AND
/// `spec_percent_decode(wire[end..]) == Some(decoded[k..])`!
pub proof fn lemma_percent_decode_prefix_split(
    wire: Seq<u8>,
    pos: int,
    decoded: Seq<u8>,
    k: int,
) -> (end: int)
    requires
        0 <= pos <= wire.len(),
        spec_percent_decode(wire.subrange(pos, wire.len() as int)) == Some(decoded),
        0 <= k <= decoded.len(),
    ensures
        pos <= end <= wire.len(),
        k > 0 ==> pos < end,
        spec_match_decoded_prefix(wire, pos, decoded.subrange(0, k)) == Some(end),
        spec_percent_decode(wire.subrange(pos, end)) == Some(decoded.subrange(0, k)),
        spec_percent_decode(wire.subrange(end, wire.len() as int)) == Some(decoded.subrange(k, decoded.len() as int)),
    decreases k,
{
    if k == 0 {
        assert(decoded.subrange(0, 0) =~= Seq::<u8>::empty());
        assert(wire.subrange(pos, pos) =~= Seq::<u8>::empty());
        assert(decoded.subrange(0, decoded.len() as int) =~= decoded);
        return pos;
    }
    let sub = wire.subrange(pos, wire.len() as int);
    assert(sub.len() > 0);
    let (step_byte, next_pos) = spec_step_wire_token(wire, pos);
    let dec_tail = decoded.subrange(1, decoded.len() as int);
    assert(sub[0] == wire[pos]);
    if sub[0] == b'%' && sub.len() >= 3 {
        assert(pos + 3 <= wire.len());
        assert(sub[1] == wire[pos + 1] && sub[2] == wire[pos + 2]);
        assert(sub.subrange(3, sub.len() as int) =~= wire.subrange(pos + 3, wire.len() as int));
        assert(next_pos == pos + 3);
        assert(step_byte == decoded[0]);
        assert(spec_percent_decode(wire.subrange(next_pos, wire.len() as int)) == Some(dec_tail));
    } else if sub[0] == b'+' {
        assert(sub.subrange(1, sub.len() as int) =~= wire.subrange(pos + 1, wire.len() as int));
        assert(next_pos == pos + 1);
        assert(step_byte == b' ' && decoded[0] == b' ');
        assert(spec_percent_decode(wire.subrange(next_pos, wire.len() as int)) == Some(dec_tail));
    } else {
        // Includes trailing incomplete `%` (`B3d`: `sub[0] == b'%' && sub.len() < 3` => `pos + 3 > wire.len()`)!
        assert(!(pos + 3 <= wire.len() && wire[pos] == b'%'));
        assert(wire[pos] != b'+');
        assert(sub.subrange(1, sub.len() as int) =~= wire.subrange(pos + 1, wire.len() as int));
        assert(next_pos == pos + 1);
        assert(step_byte == wire[pos] && decoded[0] == wire[pos]);
        assert(spec_percent_decode(wire.subrange(next_pos, wire.len() as int)) == Some(dec_tail));
    }
    let end = lemma_percent_decode_prefix_split(wire, next_pos, dec_tail, k - 1);
    let pref = decoded.subrange(0, k);
    assert(pref[0] == decoded[0]);
    assert(pref.subrange(1, pref.len() as int) =~= dec_tail.subrange(0, k - 1));
    assert(dec_tail.subrange(k - 1, dec_tail.len() as int) =~= decoded.subrange(k, decoded.len() as int));

    // Prove `wire.subrange(pos, end)` also decodes to `pref`:
    let span = wire.subrange(pos, end);
    assert(span[0] == wire[pos]);
    if sub[0] == b'%' && sub.len() >= 3 {
        assert(end >= next_pos && next_pos == pos + 3);
        assert(span.len() >= 3);
        assert(span[1] == wire[pos + 1] && span[2] == wire[pos + 2]);
        assert(span.subrange(3, span.len() as int) =~= wire.subrange(next_pos, end));
        assert(seq![decoded[0]] + dec_tail.subrange(0, k - 1) =~= pref);
    } else if sub[0] == b'+' {
        assert(span.subrange(1, span.len() as int) =~= wire.subrange(next_pos, end));
        assert(seq![b' '] + dec_tail.subrange(0, k - 1) =~= pref);
    } else {
        if wire[pos] == b'%' {
            assert(pos + 3 > wire.len());
            assert(end <= wire.len());
            assert(span.len() < 3);
        }
        assert(span.subrange(1, span.len() as int) =~= wire.subrange(next_pos, end));
        assert(seq![wire[pos]] + dec_tail.subrange(0, k - 1) =~= pref);
    }
    end
}

/// Theorem 4C.1 (Unbounded Whole-Value Redaction Completeness — Closes `B3a`, `B3b`, `B3c`, `B3d`):
/// For ANY arbitrary-length wire value `wire` and observed secret `raw` (`raw.len() >= 12`),
/// whenever `spec_percent_decode(wire) == Some(raw)`, `redact_decoded_spans` replaces `wire`
/// in its entirety with `cred_ref`!
pub proof fn theorem_whole_value_redaction_complete_unbounded(
    wire: Seq<u8>,
    raw: Seq<u8>,
    cred_ref: Seq<u8>,
)
    requires
        raw.len() >= MIN_REDACTED_CREDENTIAL_LEN,
        spec_percent_decode(wire) == Some(raw),
    ensures
        spec_redact_decoded_spans(wire, 0, raw, cred_ref) == cred_ref,
{
    assert(wire.subrange(0, wire.len() as int) =~= wire);
    assert(raw.subrange(0, raw.len() as int) =~= raw);
    let end = lemma_percent_decode_prefix_split(wire, 0, raw, raw.len() as int);
    assert(raw.subrange(raw.len() as int, raw.len() as int) =~= Seq::<u8>::empty());
    // An empty decoded suffix in `spec_percent_decode` requires an empty wire suffix (`end == wire.len()`):
    let rem_wire = wire.subrange(end, wire.len() as int);
    if rem_wire.len() > 0 {
        if rem_wire[0] == b'%' && rem_wire.len() >= 3 {
            if let (Some(hi), Some(lo)) = (spec_hex_val(rem_wire[1]), spec_hex_val(rem_wire[2])) {
                if let Some(r) = spec_percent_decode(rem_wire.subrange(3, rem_wire.len() as int)) {
                    assert((seq![((hi as u8) * 16 + (lo as u8)) as u8] + r).len() >= 1);
                }
            }
        } else if rem_wire[0] == b'+' {
            if let Some(r) = spec_percent_decode(rem_wire.subrange(1, rem_wire.len() as int)) {
                assert((seq![b' '] + r).len() >= 1);
            }
        } else {
            if let Some(r) = spec_percent_decode(rem_wire.subrange(1, rem_wire.len() as int)) {
                assert((seq![rem_wire[0]] + r).len() >= 1);
            }
        }
        assert(false);
    }
    assert(end == wire.len() as int);
    assert(wire.len() > 0);
    assert(spec_redact_decoded_spans(wire, wire.len() as int, raw, cred_ref) =~= Seq::<u8>::empty());
    assert(cred_ref + Seq::<u8>::empty() =~= cred_ref);
}

/// Theorem 4C.2 (Unbounded Token-Alignment Embedded Substring Completeness):
/// For ANY valid wire string `wire` (`spec_percent_decode(wire) == Some(decoded)`) and ANY
/// secret `raw` (`raw.len() >= 1`) appearing at ANY offset `a` inside `decoded`
/// (`decoded[a .. a + raw.len()] == raw`), there exists a contiguous byte span `wire[start..end]`
/// (`0 <= start < end <= wire.len()`) matched by `spec_match_decoded_prefix(wire, start, raw) == Some(end)`
/// and satisfying `spec_percent_decode(wire.subrange(start, end)) == Some(raw)`.
pub proof fn theorem_token_alignment_substring_completeness(
    wire: Seq<u8>,
    decoded: Seq<u8>,
    raw: Seq<u8>,
    a: int,
)
    requires
        spec_percent_decode(wire) == Some(decoded),
        raw.len() >= 1,
        0 <= a,
        a + raw.len() <= decoded.len(),
        decoded.subrange(a, a + raw.len()) == raw,
    ensures
        exists|start: int, end: int|
            0 <= start < end <= wire.len()
            && spec_match_decoded_prefix(wire, start, raw) == Some(end)
            && #[trigger] spec_percent_decode(wire.subrange(start, end)) == Some(raw),
{
    assert(wire.subrange(0, wire.len() as int) =~= wire);
    let start = lemma_percent_decode_prefix_split(wire, 0, decoded, a);
    let after_a = decoded.subrange(a, decoded.len() as int);
    assert(after_a.subrange(0, raw.len() as int) =~= raw);
    let end = lemma_percent_decode_prefix_split(wire, start, after_a, raw.len() as int);
    assert(0 <= start < end <= wire.len());
    assert(spec_match_decoded_prefix(wire, start, raw) == Some(end));
    assert(spec_percent_decode(wire.subrange(start, end)) == Some(raw));
}

/// Theorem 4C.3 (Short Placeholder Preservation Floor):
/// Any observed value shorter than `MIN_REDACTED_CREDENTIAL_LEN` (`< 12` bytes, e.g. `"ollama"`,
/// `"EMPTY"`, `"sk-1234"`) leaves `bytes` byte-for-byte unchanged (`credential_broker.rs:278-288`).
pub proof fn theorem_short_placeholder_floor_preserved(
    bytes: Seq<u8>,
    short_raw: Seq<u8>,
    cred_ref: Seq<u8>,
)
    requires short_raw.len() < MIN_REDACTED_CREDENTIAL_LEN,
    ensures spec_redact_decoded_spans(bytes, 0, short_raw, cred_ref) == bytes,
{
    assert(bytes.subrange(0, bytes.len() as int) =~= bytes);
}

} // verus!
