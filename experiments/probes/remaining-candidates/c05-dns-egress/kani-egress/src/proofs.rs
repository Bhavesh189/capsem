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

#[cfg(kani)]
mod proofs {
    use crate::{
        filter_redirect_answers, parse_wire_question, redirect_rule_matches, IpKind, RedirectAnswer,
        QTYPE_A, QTYPE_AAAA,
    };

    #[kani::proof]
    #[kani::unwind(6)]
    fn kani_c05_redirect_family_filter() {
        let qtype: u16 = kani::any();
        let is_v4_0: bool = kani::any();
        let is_v4_1: bool = kani::any();
        let ip0 = if is_v4_0 { IpKind::V4([10, 0, 0, 1]) } else { IpKind::V6([0; 16]) };
        let ip1 = if is_v4_1 { IpKind::V4([10, 0, 0, 2]) } else { IpKind::V6([1; 16]) };
        let len: usize = kani::any();
        kani::assume(len <= 2);
        let answers = [ip0, ip1];
        let (out, count) = filter_redirect_answers::<2>(qtype, &answers[..len]);
        assert!(count <= len);
        let mut i = 0;
        while i < count {
            match qtype {
                QTYPE_A => assert!(matches!(out[i], Some(RedirectAnswer::A(_)))),
                QTYPE_AAAA => assert!(matches!(out[i], Some(RedirectAnswer::AAAA(_)))),
                _ => panic!("non-A/AAAA query must emit zero address records"),
            }
            i += 1;
        }
        kani::cover!(qtype == QTYPE_A && count == 1 && len == 2, "A skipped V6");
        kani::cover!(qtype == QTYPE_AAAA && count == 1 && len == 2, "AAAA skipped V4");
        kani::cover!(qtype == 16 && len == 2 && count == 0, "TXT skipped all IPs");
    }

    #[kani::proof]
    #[kani::unwind(12)]
    fn kani_c05_redirect_trailing_dot_equivalence() {
        let pat_raw: [u8; 6] = kani::any();
        let qname_raw: [u8; 7] = kani::any();
        let pat_len: usize = kani::any();
        let qn_len: usize = kani::any();
        kani::assume(pat_len >= 1 && pat_len <= 5);
        kani::assume(qn_len >= 1 && qn_len <= 6);
        kani::assume(pat_raw[pat_len - 1] != b'.');
        kani::assume(qname_raw[qn_len - 1] != b'.');

        let mut pat_dot = [0u8; 6];
        let mut qn_dot = [0u8; 7];
        pat_dot[..pat_len].copy_from_slice(&pat_raw[..pat_len]);
        pat_dot[pat_len] = b'.';
        qn_dot[..qn_len].copy_from_slice(&qname_raw[..qn_len]);
        qn_dot[qn_len] = b'.';

        let qtype: u16 = kani::any();
        let m_plain = redirect_rule_matches(&pat_raw[..pat_len], None, &qname_raw[..qn_len], qtype);
        let m_pat_dot = redirect_rule_matches(&pat_dot[..pat_len + 1], None, &qname_raw[..qn_len], qtype);
        let m_qn_dot = redirect_rule_matches(&pat_raw[..pat_len], None, &qn_dot[..qn_len + 1], qtype);
        assert_eq!(m_plain, m_pat_dot, "pattern trailing dot must normalize");
        assert_eq!(m_plain, m_qn_dot, "qname trailing dot must normalize");
        kani::cover!(m_plain, "trailing-dot match reachable");
    }

    #[kani::proof]
    #[kani::unwind(10)]
    fn kani_c05_guest_wire_is_answered_by() {
        let qbuf: [u8; 19] = kani::any();
        let dbuf: [u8; 19] = kani::any();
        let qlen: usize = kani::any();
        let dlen: usize = kani::any();
        kani::assume(qlen <= 19 && dlen <= 19);

        if let Some(q) = parse_wire_question(&qbuf[..qlen]) {
            if q.is_answered_by(&dbuf[..dlen]) {
                assert!(dlen >= 12);
                assert!(dbuf[2] & 0x80 != 0, "accepted datagram must have QR=1");
                let d_id = u16::from_be_bytes([dbuf[0], dbuf[1]]);
                assert_eq!(d_id, q.id, "transaction id must match");
                let ans = parse_wire_question(&dbuf[..dlen]).unwrap();
                assert_eq!(ans.qtype, q.qtype);
                assert_eq!(ans.qclass, q.qclass);
                kani::cover!(true, "valid response accepted");
            } else {
                kani::cover!(true, "mismatched/query datagram rejected");
            }
        } else {
            kani::cover!(true, "malformed query rejected");
        }
    }
}
