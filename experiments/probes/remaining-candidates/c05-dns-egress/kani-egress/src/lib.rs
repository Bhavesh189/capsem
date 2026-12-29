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

//! C-05 delta probe (beyond Track 3 DNS fuzz-lift):
//! 1. `build_redirect_response` cross-family IP filtering (`dns_parser.rs:126-137`)
//! 2. `DnsRedirect` / `find_dns_redirect` trailing-dot normalization (`policy.rs:84-91, 172-176`)
//! 3. `capsem-agent/src/dns_proxy/wire.rs` `Question::is_answered_by` (`L28-96`)

pub const QTYPE_A: u16 = 1;
pub const QTYPE_AAAA: u16 = 28;

#[cfg(kani)]
mod proofs;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IpKind {
    V4([u8; 4]),
    V6([u8; 16]),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RedirectAnswer {
    A([u8; 4]),
    AAAA([u8; 16]),
}

/// Mirrors `dns_parser::build_redirect_response` answer-record filtering (`L126-137`).
pub fn filter_redirect_answers<const N: usize>(
    qtype: u16,
    answers: &[IpKind],
) -> ([Option<RedirectAnswer>; N], usize) {
    let mut out = [None; N];
    let mut count = 0usize;
    let mut i = 0usize;
    while i < answers.len() && count < N {
        #[cfg(mutant_c05_cross_family_redirect)]
        let rec = match answers[i] {
            IpKind::V4(v4) => Some(RedirectAnswer::A(v4)),
            IpKind::V6(v6) => Some(RedirectAnswer::AAAA(v6)),
        };
        #[cfg(not(mutant_c05_cross_family_redirect))]
        let rec = match (qtype, answers[i]) {
            (QTYPE_A, IpKind::V4(v4)) => Some(RedirectAnswer::A(v4)),
            (QTYPE_AAAA, IpKind::V6(v6)) => Some(RedirectAnswer::AAAA(v6)),
            _ => None,
        };
        if let Some(r) = rec {
            out[count] = Some(r);
            count += 1;
        }
        i += 1;
    }
    (out, count)
}

pub fn trim_trailing_dots(bytes: &[u8]) -> &[u8] {
    #[cfg(mutant_c05_skip_trailing_dot)]
    {
        return bytes;
    }
    #[cfg(not(mutant_c05_skip_trailing_dot))]
    {
        let mut end = bytes.len();
        while end > 0 && bytes[end - 1] == b'.' {
            end -= 1;
        }
        &bytes[..end]
    }
}

pub fn eq_ascii_ignore_case(a: &[u8], b: &[u8]) -> bool {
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

pub fn redirect_rule_matches(
    rule_pattern: &[u8],
    rule_qtype: Option<u16>,
    qname: &[u8],
    qtype: u16,
) -> bool {
    let pat = trim_trailing_dots(rule_pattern);
    let qn = trim_trailing_dots(qname);
    let qtype_ok = match rule_qtype {
        Some(t) => t == qtype,
        None => true,
    };
    if !qtype_ok {
        return false;
    }
    if pat.len() >= 2 && pat[0] == b'*' && pat[1] == b'.' {
        let suffix = &pat[2..];
        if qn.len() <= suffix.len() {
            return false;
        }
        let split = qn.len() - suffix.len();
        qn[split - 1] == b'.' && eq_ascii_ignore_case(&qn[split..], suffix)
    } else {
        eq_ascii_ignore_case(pat, qn)
    }
}

/// Allocation-free mirror of `capsem-agent/src/dns_proxy/wire.rs` (`L8-96`).
pub const WIRE_HEADER_LEN: usize = 12;
pub const WIRE_MAX_LABEL: usize = 63;
pub const WIRE_MAX_NAME: usize = 32;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WireQuestion {
    pub id: u16,
    pub opcode: u8,
    pub name: [u8; WIRE_MAX_NAME],
    pub name_len: usize,
    pub qtype: u16,
    pub qclass: u16,
    pub end: usize,
}

pub fn parse_wire_question(msg: &[u8]) -> Option<WireQuestion> {
    if msg.len() < WIRE_HEADER_LEN {
        return None;
    }
    let id = u16::from_be_bytes([msg[0], msg[1]]);
    let qdcount = u16::from_be_bytes([msg[4], msg[5]]);
    if qdcount != 1 {
        return None;
    }
    let mut pos = WIRE_HEADER_LEN;
    let mut name = [0u8; WIRE_MAX_NAME];
    let mut name_len = 0usize;
    let mut wire_total = 1usize; // root label
    let mut label_rem = 0usize;
    while pos < msg.len() {
        if label_rem > 0 {
            if name_len >= WIRE_MAX_NAME {
                return None;
            }
            name[name_len] = msg[pos].to_ascii_lowercase();
            name_len += 1;
            label_rem -= 1;
            pos += 1;
            continue;
        }
        let len = msg[pos] as usize;
        pos += 1;
        if len == 0 {
            if pos + 4 > msg.len() {
                return None;
            }
            let qtype = u16::from_be_bytes([msg[pos], msg[pos + 1]]);
            let qclass = u16::from_be_bytes([msg[pos + 2], msg[pos + 3]]);
            return Some(WireQuestion {
                id,
                opcode: msg[2] & 0x78,
                name,
                name_len,
                qtype,
                qclass,
                end: pos + 4,
            });
        }
        if len > WIRE_MAX_LABEL {
            return None; // rejects compression pointers (>= 0xC0) in question
        }
        wire_total += len + 1;
        if wire_total > WIRE_MAX_NAME || pos + len > msg.len() || name_len + 1 + len > WIRE_MAX_NAME {
            return None;
        }
        name[name_len] = len as u8;
        name_len += 1;
        label_rem = len;
    }
    None
}

impl WireQuestion {
    pub fn is_answered_by(&self, datagram: &[u8]) -> bool {
        #[cfg(not(mutant_c05_skip_qr_check))]
        if datagram.len() < WIRE_HEADER_LEN || datagram[2] & 0x80 == 0 {
            return false;
        }
        #[cfg(mutant_c05_skip_qr_check)]
        if datagram.len() < WIRE_HEADER_LEN {
            return false;
        }
        match parse_wire_question(datagram) {
            Some(answered) => {
                answered.id == self.id
                    && answered.opcode == self.opcode
                    && answered.name_len == self.name_len
                    && answered.name[..answered.name_len] == self.name[..self.name_len]
                    && answered.qtype == self.qtype
                    && answered.qclass == self.qclass
            }
            None => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn redirect_filters_cross_family_ips() {
        let ips = [IpKind::V4([10, 0, 0, 1]), IpKind::V6([0; 16])];
        let (a_out, a_n) = filter_redirect_answers::<4>(QTYPE_A, &ips);
        assert_eq!(a_n, 1);
        assert!(matches!(a_out[0], Some(RedirectAnswer::A([10, 0, 0, 1]))));

        let (aaaa_out, aaaa_n) = filter_redirect_answers::<4>(QTYPE_AAAA, &ips);
        assert_eq!(aaaa_n, 1);
        assert!(matches!(aaaa_out[0], Some(RedirectAnswer::AAAA(_))));

        let (_txt_out, txt_n) = filter_redirect_answers::<4>(16, &ips);
        assert_eq!(txt_n, 0);
    }

    #[test]
    fn wire_question_rejects_compression_and_mismatched_qr() {
        let mut q = vec![0u8; 12];
        q[0..2].copy_from_slice(&0x1234u16.to_be_bytes());
        q[5] = 1;
        q.extend_from_slice(&[3, b'a', b'p', b'i', 0, 0, 1, 0, 1]);
        let parsed = parse_wire_question(&q).unwrap();
        assert!(!parsed.is_answered_by(&q)); // QR=0 rejected
        let mut resp = q.clone();
        resp[2] |= 0x80;
        assert!(parsed.is_answered_by(&resp));

        // Compression pointer in question rejected
        let mut ptr_q = vec![0u8; 12];
        ptr_q[5] = 1;
        ptr_q.extend_from_slice(&[0xC0, 0x0C, 0, 1, 0, 1]);
        assert!(parse_wire_question(&ptr_q).is_none());
    }
}
