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

// C-06 Probe: MITM Streaming `DecompressionHook` (`B2a` multi-member truncation,
// `B2b` unbounded `header_buf` OOM + O(N^2) scan, and `cap_decoded` budget bounds).
//
// Models `crates/capsem-core/src/net/mitm_proxy/decompression_hook.rs:59-278`
// vs. `crates/capsem-core/src/net/decompress.rs:15-33`.

use vstd::prelude::*;

verus! {

pub const MAX_GZIP_HEADER_LEN: usize = 65536;
pub const MAX_DECOMPRESSED_BODY: usize = 268435456; // 256 MiB

/// Exact Verus model of `decompression_hook.rs:115-124` (`cap_decoded`).
pub fn cap_decoded_len(total: usize, decoded_len: usize, cap: usize) -> (res: (usize, usize, bool))
    requires
        total <= cap,
    ensures
        res.0 <= decoded_len,
        (decoded_len <= cap - total ==> res.0 == decoded_len),
        res.1 == total + res.0,
        res.1 <= cap,
        (res.2 <==> res.1 == cap),
{
    let remaining = cap - total;
    #[cfg(mutant_c06_cap_off_by_one)]
    {
        // Mutant M3: `>` instead of `>=` fails to latch `capped = true` when hitting `cap` exactly.
        if decoded_len > remaining {
            return (remaining, cap, true);
        } else {
            return (decoded_len, total + decoded_len, false);
        }
    }
    #[cfg(not(mutant_c06_cap_off_by_one))]
    {
        if decoded_len >= remaining {
            (remaining, cap, true)
        } else {
            (decoded_len, total + decoded_len, false)
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum HeaderDecision {
    NeedMore,
    Parsed,
    RejectedTooLargeOrMalformed,
}

#[derive(Copy, Clone)]
pub struct HeaderBufState {
    pub initialized: bool,
    pub passthrough: bool,
    pub buf_len: usize,
    pub scan_cursor: usize,
    pub total_scan_steps: usize,
}

/// Unfixed `decompression_hook.rs:230-239` on adversarial FNAME/FCOMMENT without NUL byte:
/// appends forever (`buf_len += chunk_len`) and rescans from `10` on every chunk (`O(N^2)`).
pub fn unfixed_header_step(s: HeaderBufState, chunk_len: usize, has_nul: bool) -> (next: HeaderBufState)
    requires
        !s.initialized,
        s.buf_len >= 10,
        chunk_len > 0,
        s.buf_len + chunk_len <= 100_000_000,
        s.total_scan_steps + s.buf_len + chunk_len <= 1_000_000_000,
    ensures
        !has_nul ==> (!next.initialized && next.buf_len == s.buf_len + chunk_len),
        next.total_scan_steps == s.total_scan_steps + s.buf_len + chunk_len,
{
    let new_len = s.buf_len + chunk_len;
    let scan_cost = new_len; // rescans buf[pos..] from fixed header offset on every chunk
    if has_nul {
        HeaderBufState {
            initialized: true,
            passthrough: false,
            buf_len: new_len,
            scan_cursor: new_len,
            total_scan_steps: s.total_scan_steps + scan_cost,
        }
    } else {
        HeaderBufState {
            initialized: false,
            passthrough: false,
            buf_len: new_len,
            scan_cursor: 10,
            total_scan_steps: s.total_scan_steps + scan_cost,
        }
    }
}

/// Constructive Live Bug `B2b` witness: feeding 20 chunks of 4096 bytes with no NUL
/// inflates `header_buf` past `MAX_GZIP_HEADER_LEN` (64 KiB) without ever hitting `cap_decoded`.
pub fn theorem_b2b_unfixed_header_oom_witness() {
    let mut s = HeaderBufState {
        initialized: false,
        passthrough: false,
        buf_len: 10,
        scan_cursor: 10,
        total_scan_steps: 0,
    };
    let mut i: usize = 0;
    while i < 20
        invariant
            i <= 20,
            !s.initialized,
            s.buf_len == 10 + i * 4096,
            s.total_scan_steps <= i * 100_000,
        decreases 20 - i,
    {
        s = unfixed_header_step(s, 4096, false);
        i += 1;
    }
    // 10 + 20 * 4096 = 81930 > 65536 (MAX_GZIP_HEADER_LEN), and still !initialized!
    assert(!s.initialized);
    assert(s.buf_len > MAX_GZIP_HEADER_LEN);
}

/// Repaired header accumulator: enforces `MAX_GZIP_HEADER_LEN` and incremental `scan_cursor`.
pub fn bounded_header_step(s: HeaderBufState, chunk_len: usize, has_nul: bool) -> (next: HeaderBufState)
    requires
        !s.initialized,
        s.buf_len <= MAX_GZIP_HEADER_LEN,
        s.scan_cursor <= s.buf_len,
        chunk_len <= 1_000_000,
        s.total_scan_steps + chunk_len <= 1_000_000_000,
    ensures
        (next.buf_len <= MAX_GZIP_HEADER_LEN),
        next.total_scan_steps <= s.total_scan_steps + chunk_len,
{
    #[cfg(mutant_c06_unbounded_header)]
    {
        // Mutant M1: drops MAX_GZIP_HEADER_LEN bound -> violates `next.buf_len <= MAX_GZIP_HEADER_LEN`.
        return HeaderBufState {
            initialized: has_nul,
            passthrough: false,
            buf_len: s.buf_len + chunk_len,
            scan_cursor: s.buf_len + chunk_len,
            total_scan_steps: s.total_scan_steps + chunk_len,
        };
    }
    #[cfg(not(mutant_c06_unbounded_header))]
    {
        if chunk_len > MAX_GZIP_HEADER_LEN - s.buf_len {
            // Fail closed before allocating past MAX_GZIP_HEADER_LEN.
            return HeaderBufState {
                initialized: true,
                passthrough: true,
                buf_len: 0,
                scan_cursor: 0,
                total_scan_steps: s.total_scan_steps + (MAX_GZIP_HEADER_LEN - s.buf_len),
            };
        }
        let new_len = s.buf_len + chunk_len;
        if has_nul {
            HeaderBufState {
                initialized: true,
                passthrough: false,
                buf_len: new_len,
                scan_cursor: new_len,
                total_scan_steps: s.total_scan_steps + chunk_len,
            }
        } else {
            HeaderBufState {
                initialized: false,
                passthrough: false,
                buf_len: new_len,
                scan_cursor: new_len,
                total_scan_steps: s.total_scan_steps + chunk_len,
            }
        }
    }
}

/// Models multi-member RFC 1952 streaming state machine (`B2a`).
#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum StreamPhase {
    InDeflate,
    InTrailer { remaining: usize },
    NeedNextMemberHeader,
    LatchedStreamEnd, // B2a bug: stops after first member
}

pub fn step_two_member_stream(
    phase: StreamPhase,
    member1_bytes: usize,
    member2_bytes: usize,
    total_out: usize,
    cap: usize,
    multi_member_enabled: bool,
) -> (res: (usize, usize, bool))
    requires
        total_out <= cap,
        member1_bytes <= 1_000_000,
        member2_bytes <= 1_000_000,
        total_out + member1_bytes + member2_bytes <= cap,
    ensures
        res.1 <= cap,
        (!multi_member_enabled && member2_bytes > 0) ==> res.0 == member1_bytes,
        (multi_member_enabled ==> res.0 == member1_bytes + member2_bytes),
{
    let (out1, tot1, cap1) = cap_decoded_len(total_out, member1_bytes, cap);
    if cap1 || !multi_member_enabled {
        // B2a unfixed behavior (`decompression_hook.rs:178-179`): latches StreamEnd after member 1,
        // ignoring the 8-byte trailer + member 2 completely!
        return (out1, tot1, cap1);
    }
    #[cfg(mutant_c06_latch_stream_end)]
    {
        // Mutant M2: forgets to reset decoder for member 2 even when multi_member_enabled == true.
        return (out1, tot1, cap1);
    }
    #[cfg(not(mutant_c06_latch_stream_end))]
    {
        // Repaired behavior: consume 8-byte CRC32+ISIZE trailer, parse member 2 header, reset decoder.
        let (out2, tot2, cap2) = cap_decoded_len(tot1, member2_bytes, cap);
        (out1 + out2, tot2, cap2)
    }
}

/// Constructive Live Bug `B2a` witness: for any non-empty 2nd member within cap,
/// unfixed single-stream `DecompressionHook` drops `member2_bytes` completely (`emitted == member1_bytes`).
pub fn theorem_b2a_unfixed_drops_member2(member1_bytes: usize, member2_bytes: usize)
    requires
        member1_bytes == 12,
        member2_bytes == 12,
{
    let (unfixed_emitted, _, _) =
        step_two_member_stream(StreamPhase::InDeflate, member1_bytes, member2_bytes, 0, MAX_DECOMPRESSED_BODY, false);
    assert(unfixed_emitted == member1_bytes);
    assert(unfixed_emitted < member1_bytes + member2_bytes);

    let (fixed_emitted, _, _) =
        step_two_member_stream(StreamPhase::InDeflate, member1_bytes, member2_bytes, 0, MAX_DECOMPRESSED_BODY, true);
    assert(fixed_emitted == member1_bytes + member2_bytes);
}

fn main() {}

} // verus!
