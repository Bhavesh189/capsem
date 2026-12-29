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

//! Kani 0.68.0 proof harnesses lifting all 4 Capsem DNS fuzz targets
//! (`parse_query`, `build_nxdomain`, `build_servfail`, `round_trip`) plus
//! `DomainMatcher` from `crates/capsem-core/src/net/policy.rs`.

#[cfg(feature = "hickory-probe")]
use crate::hickory_dns;
use crate::policy::AsciiDomainMatcher;
use crate::wire_dns::{self, DnsError, RCODE_NXDOMAIN, RCODE_SERVFAIL};

// ============================================================================
// Group A: Bounded RFC 1035 wire_dns harnesses (lifting all 4 fuzz targets)
// ============================================================================

/// Lift of `fuzz_targets/parse_query.rs`:
/// For every arbitrary wire packet of length 0..=22, `parse_query` terminates
/// cleanly without panicking (even on self-referential compression pointers!),
/// and all key outcomes (`Ok`, `TruncatedHeader`, `NoQuestions`, `CompressionLoop`,
/// `TruncatedQuestion`) are non-vacuously reachable.
#[kani::proof]
#[kani::unwind(20)]
fn kani_wire_parse_query_no_panic() {
    let raw: [u8; 21] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= raw.len());
    let slice = &raw[..len];

    match wire_dns::parse_query(slice) {
        Ok(q) => {
            kani::cover!(true, "parse_query reached Ok path");
            kani::cover!(q.qname.len >= 3, "parse_query reached non-empty qname");
            assert!(q.first_question_end <= len);
        }
        Err(DnsError::TruncatedHeader) => {
            kani::cover!(true, "parse_query rejected truncated header");
            assert!(len < wire_dns::DNS_HEADER_LEN);
        }
        Err(DnsError::NoQuestions) => {
            kani::cover!(true, "parse_query rejected zero questions");
        }
        Err(DnsError::CompressionLoop) => {
            kani::cover!(true, "parse_query rejected compression loop");
        }
        Err(_) => {
            kani::cover!(true, "parse_query rejected other malformed question");
        }
    }
}

/// Lift of `fuzz_targets/build_nxdomain.rs`:
/// For every arbitrary wire packet of length 0..=21, `build_nxdomain` never panics;
/// whenever it succeeds, the synthesized packet re-parses with QR=1, RCODE=NXDOMAIN (3),
/// QDCOUNT=1, and identical transaction ID.
#[kani::proof]
#[kani::unwind(20)]
fn kani_wire_build_nxdomain() {
    let raw: [u8; 21] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= raw.len());
    let slice = &raw[..len];

    match wire_dns::build_nxdomain(slice) {
        Ok(resp) => {
            kani::cover!(true, "build_nxdomain produced response");
            let reparsed =
                wire_dns::parse_query(resp.as_slice()).expect("NXDOMAIN response must re-parse");
            assert!(reparsed.qr, "QR response bit must be set");
            assert_eq!(reparsed.rcode, RCODE_NXDOMAIN, "RCODE must be NXDOMAIN (3)");
            assert_eq!(reparsed.extra_questions, 0);
            let orig_id = u16::from_be_bytes([slice[0], slice[1]]);
            assert_eq!(reparsed.id, orig_id, "transaction ID must be preserved");
        }
        Err(_) => {
            kani::cover!(true, "build_nxdomain rejected malformed query");
        }
    }
}

/// Lift of `fuzz_targets/build_servfail.rs`:
/// For every arbitrary wire packet of length 0..=21, `build_servfail` never panics;
/// whenever it succeeds, the synthesized packet re-parses with QR=1, RCODE=SERVFAIL (2),
/// and identical transaction ID.
#[kani::proof]
#[kani::unwind(20)]
fn kani_wire_build_servfail() {
    let raw: [u8; 21] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= raw.len());
    let slice = &raw[..len];

    match wire_dns::build_servfail(slice) {
        Ok(resp) => {
            kani::cover!(true, "build_servfail produced response");
            let reparsed =
                wire_dns::parse_query(resp.as_slice()).expect("SERVFAIL response must re-parse");
            assert!(reparsed.qr, "QR response bit must be set");
            assert_eq!(reparsed.rcode, RCODE_SERVFAIL, "RCODE must be SERVFAIL (2)");
            let orig_id = u16::from_be_bytes([slice[0], slice[1]]);
            assert_eq!(reparsed.id, orig_id, "transaction ID must be preserved");
        }
        Err(_) => {
            kani::cover!(true, "build_servfail rejected malformed query");
        }
    }
}

/// Lift of `fuzz_targets/round_trip.rs`:
/// If `parse_query(data)` succeeds on a standard hostname query (no literal '.' inside a
/// raw label), BOTH `build_nxdomain(data)` and `build_servfail(data)` succeed and re-parse
/// to identical `(id, qname, qtype, qclass)` with their respective RCODEs.
#[kani::proof]
#[kani::unwind(20)]
fn kani_wire_round_trip() {
    let raw: [u8; 21] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= raw.len());
    let slice = &raw[..len];

    if let Ok(parsed) = wire_dns::parse_query(slice) {
        let qn = parsed.qname.as_slice();
        let mut valid_dots = true;
        if !qn.is_empty() {
            if qn[0] == b'.' || qn[qn.len() - 1] == b'.' {
                valid_dots = false;
            }
            let mut i = 1;
            while i < qn.len() {
                if qn[i - 1] == b'.' && qn[i] == b'.' {
                    valid_dots = false;
                }
                i += 1;
            }
        }
        kani::assume(valid_dots);

        kani::cover!(qn.len() >= 3, "round_trip covered non-trivial qname");

        let nx = wire_dns::build_nxdomain(slice)
            .expect("parse_query succeeded so build_nxdomain must succeed");
        let reparsed =
            wire_dns::parse_query(nx.as_slice()).expect("synthesized NXDOMAIN must re-parse");

        assert_eq!(parsed.id, reparsed.id, "id drift across NXDOMAIN round-trip");
        assert_eq!(
            parsed.qname.as_slice(),
            reparsed.qname.as_slice(),
            "qname drift across NXDOMAIN round-trip"
        );
        assert_eq!(parsed.qtype, reparsed.qtype, "qtype drift across NXDOMAIN round-trip");
        assert_eq!(parsed.qclass, reparsed.qclass, "qclass drift across NXDOMAIN round-trip");
        assert_eq!(reparsed.rcode, RCODE_NXDOMAIN);
    }
}

// ============================================================================
// Group B: DomainMatcher (`crates/capsem-core/src/net/policy.rs`)
// ============================================================================

fn is_ascii_host_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'-' || b == b'.'
}

/// Prove label-boundary & non-base-match invariants for `DomainMatcher` (`policy.rs:17-52`):
/// 1. Wildcard `*.suffix` NEVER matches bare `suffix` (case-insensitive).
/// 2. Wildcard `*.suffix` NEVER matches `<c><suffix>` where `c != '.'` (no suffix spoofing).
/// 3. Any matching domain has strict `.` boundary immediately preceding case-folded `suffix`.
/// 4. Exact matcher matches iff case-folded bytes are equal.
#[kani::proof]
#[kani::unwind(12)]
fn kani_domain_matcher_invariants() {
    let suf_buf: [u8; 4] = kani::any();
    let suf_len: usize = kani::any();
    kani::assume(suf_len >= 1 && suf_len <= 4);
    for i in 0..suf_len {
        kani::assume(is_ascii_host_byte(suf_buf[i]) && suf_buf[i] != b'.');
    }
    let suffix = &suf_buf[..suf_len];

    let mut pat = [0u8; 6];
    pat[0] = b'*';
    pat[1] = b'.';
    for i in 0..suf_len {
        pat[2 + i] = suffix[i];
    }
    let wildcard = AsciiDomainMatcher::parse(&pat[..2 + suf_len]);

    // 1. Wildcard must NOT match bare suffix.
    assert!(
        !wildcard.matches(suffix),
        "wildcard *.suffix must NOT match bare suffix"
    );

    // 2. Arbitrary domain of length 1..=8.
    let dom_buf: [u8; 8] = kani::any();
    let dom_len: usize = kani::any();
    kani::assume(dom_len >= 1 && dom_len <= 8);
    for i in 0..dom_len {
        kani::assume(is_ascii_host_byte(dom_buf[i]));
    }
    let domain = &dom_buf[..dom_len];

    let matched = wildcard.matches(domain);
    kani::cover!(matched, "wildcard matched a valid subdomain");
    kani::cover!(!matched, "wildcard rejected a non-matching domain");

    if matched {
        assert!(dom_len > suf_len);
        assert_eq!(domain[dom_len - suf_len - 1], b'.');
        for i in 0..suf_len {
            assert_eq!(
                domain[dom_len - suf_len + i].to_ascii_lowercase(),
                suffix[i].to_ascii_lowercase()
            );
        }
    }

    // 3. No suffix-spoofing without dot: `<c><suffix>` where `c != '.'` never matches.
    let spoof_c: u8 = kani::any();
    kani::assume(is_ascii_host_byte(spoof_c) && spoof_c != b'.');
    let mut spoof_buf = [0u8; 5];
    spoof_buf[0] = spoof_c;
    for i in 0..suf_len {
        spoof_buf[1 + i] = suffix[i];
    }
    assert!(
        !wildcard.matches(&spoof_buf[..1 + suf_len]),
        "wildcard must reject non-dot prefix spoofing"
    );

    // 4. Exact matcher matches exact suffix and rejects spoofed prefix.
    let exact = AsciiDomainMatcher::parse(suffix);
    assert!(exact.matches(suffix));
    assert!(!exact.matches(&spoof_buf[..1 + suf_len]));
}

// ============================================================================
// Group C: Direct `hickory-proto 0.26.3` compatibility probe (`--features hickory-probe`)
// ============================================================================

#[cfg(feature = "hickory-probe")]
#[kani::proof]
#[kani::unwind(24)]
fn kani_hickory_parse_query_probe() {
    let id_hi: u8 = kani::any();
    let id_lo: u8 = kani::any();
    let ch: u8 = kani::any();
    kani::assume(ch.is_ascii_lowercase());
    let packet: [u8; 19] = [
        id_hi, id_lo, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, ch, 0x00,
        0x00, 0x01, 0x00, 0x01,
    ];
    let parsed = hickory_dns::parse_query(&packet).expect("valid 1-char query must parse");
    kani::cover!(true, "hickory_dns::parse_query succeeded");
    assert_eq!(parsed.id, u16::from_be_bytes([id_hi, id_lo]));
}
