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
        cap_decoded, parse_gzip_header_verbatim_slice, HeaderParse, FCOMMENT, FEXTRA, FHCRC, FNAME,
        MIN_HEADER_LEN,
    };

    #[kani::proof]
    #[kani::unwind(26)]
    fn kani_c06_parse_gzip_header_no_panic() {
        let buf: [u8; 20] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= buf.len());
        let slice = &buf[..len];

        match parse_gzip_header_verbatim_slice(slice) {
            HeaderParse::Parsed { header_len } => {
                assert!(header_len >= MIN_HEADER_LEN);
                assert!(header_len <= len);
                assert_eq!(slice[0], 0x1f);
                assert_eq!(slice[1], 0x8b);
                assert_eq!(slice[2], 8);
                let flg = slice[3];
                kani::cover!(flg == 0, "minimal 10B gzip header");
                kani::cover!(flg & FEXTRA != 0, "FEXTRA header parsed");
                kani::cover!(flg & FNAME != 0, "FNAME header parsed");
                kani::cover!(flg & FCOMMENT != 0, "FCOMMENT header parsed");
                kani::cover!(flg & FHCRC != 0, "FHCRC header parsed");
            }
            HeaderParse::NeedMore => {
                kani::cover!(len >= 10 && slice[3] & FNAME != 0, "unterminated FNAME NeedMore reachable");
            }
            HeaderParse::NotGzip => {
                assert!(len >= 2);
                assert!(slice[0] != 0x1f || slice[1] != 0x8b);
                kani::cover!(true, "NotGzip reachable");
            }
            HeaderParse::Malformed => {
                assert!(len >= 10);
                assert_ne!(slice[2], 8);
                kani::cover!(true, "Malformed CM != 8 reachable");
            }
        }
    }

    #[kani::proof]
    #[kani::unwind(8)]
    fn kani_c06_cap_decoded_bounds() {
        let total: usize = kani::any();
        let cap: usize = kani::any();
        let decoded_len: usize = kani::any();
        kani::assume(total <= cap);
        kani::assume(decoded_len <= 6);
        let decoded = vec![0xAAu8; decoded_len];

        let (out, new_total, capped) = cap_decoded(total, decoded, cap);
        assert!(out.len() <= decoded_len);
        assert!(new_total <= cap);
        assert_eq!(new_total, total + out.len());
        assert_eq!(capped, new_total == cap);
        kani::cover!(!capped && out.len() > 0, "under-budget pass-through");
        kani::cover!(capped && out.len() < decoded_len, "over-budget truncation");
        kani::cover!(
            capped && total.checked_add(decoded_len) == Some(cap) && decoded_len > 0,
            "exact-budget latch"
        );
    }
}
