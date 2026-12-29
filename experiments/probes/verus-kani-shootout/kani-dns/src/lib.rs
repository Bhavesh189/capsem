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

//! Track 3: Kani 0.68.0 empirical shootout on Capsem's DNS wire-format
//! fuzz targets (`crates/capsem-core/fuzz/fuzz_targets/*.rs`, 98 LoC) and
//! `crates/capsem-core/src/net/policy.rs::DomainMatcher`.
//!
//! Pinned to `google/capsem` `upstream-main = c1018eacbcfb` / local `main = e4ff44402aed`.

#[cfg(feature = "hickory-probe")]
pub mod hickory_dns {
    //! Verbatim copy of `capsem_core::net::parsers::dns_parser` backed by `hickory-proto 0.26.3`.
    //! Empirically triggers Kani 0.68.0 ICE at `kani-compiler/src/intrinsics.rs:243:17`.
    use anyhow::{anyhow, Context, Result};
    use hickory_proto::op::{Message, MessageType, OpCode, ResponseCode};

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct DnsQuery {
        pub id: u16,
        pub qname: String,
        pub qtype: u16,
        pub qclass: u16,
        pub extra_questions: usize,
    }

    pub fn parse_query(bytes: &[u8]) -> Result<DnsQuery> {
        let msg = Message::from_vec(bytes).context("failed to decode DNS message")?;
        let first = msg
            .queries
            .first()
            .ok_or_else(|| anyhow!("DNS message has no questions"))?;

        let qname = first.name().to_ascii();
        let qname = qname.trim_end_matches('.').to_lowercase();

        Ok(DnsQuery {
            id: msg.metadata.id,
            qname,
            qtype: u16::from(first.query_type()),
            qclass: u16::from(first.query_class()),
            extra_questions: msg.queries.len().saturating_sub(1),
        })
    }

    pub fn build_nxdomain(query_bytes: &[u8]) -> Result<Vec<u8>> {
        build_synthetic_response(query_bytes, ResponseCode::NXDomain)
    }

    pub fn build_servfail(query_bytes: &[u8]) -> Result<Vec<u8>> {
        build_synthetic_response(query_bytes, ResponseCode::ServFail)
    }

    fn build_synthetic_response(query_bytes: &[u8], rcode: ResponseCode) -> Result<Vec<u8>> {
        let request = Message::from_vec(query_bytes).context("failed to decode DNS message")?;
        let mut response = Message::new(request.metadata.id, MessageType::Response, OpCode::Query);
        response.metadata.recursion_desired = request.metadata.recursion_desired;
        response.metadata.recursion_available = true;
        response.metadata.response_code = rcode;
        response.add_queries(request.queries.iter().cloned());
        response
            .to_vec()
            .context("failed to encode synthetic DNS response")
    }
}

pub mod wire_dns {
    //! Allocation-free RFC 1035 DNS wire-format query parser and synthetic response builder
    //! mirroring `capsem_core::net::parsers::dns_parser`'s exact contract.
    //!
    //! Uses fixed-capacity stack buffers (`SmallBuf<N>`) instead of `Vec::new()` so CBMC
    //! avoids exponential `RawVec::grow_one` / `__rust_realloc` state blowup while verifying
    //! bit-exact RFC 1035 parsing, compression-pointer cycle checks, and response round-trips.

    pub const DNS_HEADER_LEN: usize = 12;
    pub const MAX_QNAME_CAP: usize = 32;
    pub const MAX_RESP_CAP: usize = 64;
    /// Bound compression jumps to prevent pointer-chasing DoS (RFC 1035 §4.1.4).
    pub const MAX_COMPRESSION_JUMPS: usize = 1;

    pub const RCODE_NOERROR: u8 = 0;
    pub const RCODE_SERVFAIL: u8 = 2;
    pub const RCODE_NXDOMAIN: u8 = 3;

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct SmallBuf<const N: usize> {
        pub buf: [u8; N],
        pub len: usize,
    }

    impl<const N: usize> SmallBuf<N> {
        pub const fn new() -> Self {
            Self {
                buf: [0u8; N],
                len: 0,
            }
        }

        pub fn as_slice(&self) -> &[u8] {
            &self.buf[..self.len]
        }

        pub fn is_empty(&self) -> bool {
            self.len == 0
        }

        pub fn push(&mut self, b: u8) -> Result<(), DnsError> {
            if self.len >= N {
                return Err(DnsError::NameTooLong);
            }
            self.buf[self.len] = b;
            self.len += 1;
            Ok(())
        }

        pub fn extend(&mut self, src: &[u8]) -> Result<(), DnsError> {
            if self.len + src.len() > N {
                return Err(DnsError::NameTooLong);
            }
            let mut i = 0;
            while i < src.len() {
                self.buf[self.len] = src[i];
                self.len += 1;
                i += 1;
            }
            Ok(())
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum DnsError {
        TruncatedHeader,
        NoQuestions,
        TruncatedQuestion,
        InvalidLabelLength,
        CompressionPointerOutOfBounds,
        CompressionLoop,
        NameTooLong,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct WireDnsQuery {
        pub id: u16,
        pub rd: bool,
        pub qr: bool,
        pub rcode: u8,
        pub qname: SmallBuf<MAX_QNAME_CAP>,
        pub qtype: u16,
        pub qclass: u16,
        pub extra_questions: usize,
        pub first_question_end: usize,
    }

    /// Single-loop RFC 1035 QNAME decoder (avoids nested-loop quadratic unrolling in CBMC).
    /// Handles normal labels (0..=63), compression pointers (`0xC0`), trailing root `0x00`,
    /// cycle detection (`ptr >= cursor` / `jumps > MAX_COMPRESSION_JUMPS`), and ASCII lowercasing.
    fn decode_qname(
        bytes: &[u8],
        start_offset: usize,
    ) -> Result<(SmallBuf<MAX_QNAME_CAP>, usize), DnsError> {
        let mut out = SmallBuf::<MAX_QNAME_CAP>::new();
        let mut cursor = start_offset;
        let mut end_offset: Option<usize> = None;
        let mut jumps: usize = 0;
        let mut remaining_in_label: usize = 0;
        let mut steps: usize = 0;

        loop {
            if cursor >= bytes.len() {
                return Err(DnsError::TruncatedQuestion);
            }
            if remaining_in_label > 0 {
                out.push(bytes[cursor].to_ascii_lowercase())?;
                cursor += 1;
                remaining_in_label -= 1;
                steps += 1;
                if steps > MAX_QNAME_CAP + MAX_COMPRESSION_JUMPS + 4 {
                    return Err(DnsError::NameTooLong);
                }
                continue;
            }
            let len_byte = bytes[cursor];
            if len_byte == 0 {
                let next = end_offset.unwrap_or(cursor + 1);
                return Ok((out, next));
            }
            let tag = len_byte & 0xC0;
            if tag == 0xC0 {
                if cursor + 1 >= bytes.len() {
                    return Err(DnsError::TruncatedQuestion);
                }
                let ptr = (((len_byte & 0x3F) as usize) << 8) | (bytes[cursor + 1] as usize);
                if ptr < DNS_HEADER_LEN || ptr >= bytes.len() {
                    return Err(DnsError::CompressionPointerOutOfBounds);
                }
                if end_offset.is_none() {
                    end_offset = Some(cursor + 2);
                }
                #[cfg(not(mutant_dns_drop_ptr_cycle_guard))]
                {
                    jumps += 1;
                    if jumps > MAX_COMPRESSION_JUMPS || ptr >= cursor {
                        return Err(DnsError::CompressionLoop);
                    }
                }
                #[cfg(mutant_dns_drop_ptr_cycle_guard)]
                {
                    // Mutant M1: allow self/forward compression pointers with no cycle guard!
                    let _ = &mut jumps;
                }
                cursor = ptr;
            } else if tag == 0x00 {
                let label_len = len_byte as usize;
                let label_start = cursor + 1;
                if label_len > bytes.len() - label_start {
                    return Err(DnsError::TruncatedQuestion);
                }
                if !out.is_empty() {
                    out.push(b'.')?;
                }
                cursor = label_start;
                remaining_in_label = label_len;
            } else {
                return Err(DnsError::InvalidLabelLength);
            }
            #[cfg(not(mutant_dns_drop_ptr_cycle_guard))]
            {
                steps += 1;
                if steps > MAX_QNAME_CAP + MAX_COMPRESSION_JUMPS + 4 {
                    return Err(DnsError::NameTooLong);
                }
            }
        }
    }

    /// Single-loop RFC 1035 QNAME encoder (avoids nested-loop quadratic unrolling in CBMC).
    fn encode_qname(qname: &[u8], out: &mut SmallBuf<MAX_RESP_CAP>) -> Result<(), DnsError> {
        if qname.is_empty() {
            out.push(0)?;
            return Ok(());
        }
        let mut len_slot = out.len;
        out.push(0)?;
        let mut label_len: usize = 0;
        let mut i: usize = 0;
        while i < qname.len() {
            let b = qname[i];
            if b == b'.' {
                if label_len == 0 || label_len > 63 {
                    return Err(DnsError::InvalidLabelLength);
                }
                out.buf[len_slot] = label_len as u8;
                len_slot = out.len;
                out.push(0)?;
                label_len = 0;
            } else {
                out.push(b)?;
                label_len += 1;
                if label_len > 63 {
                    return Err(DnsError::InvalidLabelLength);
                }
            }
            i += 1;
        }
        if label_len == 0 || label_len > 63 {
            return Err(DnsError::InvalidLabelLength);
        }
        out.buf[len_slot] = label_len as u8;
        out.push(0)?;
        Ok(())
    }

    pub fn parse_query(bytes: &[u8]) -> Result<WireDnsQuery, DnsError> {
        if bytes.len() < DNS_HEADER_LEN {
            return Err(DnsError::TruncatedHeader);
        }
        let id = u16::from_be_bytes([bytes[0], bytes[1]]);
        let flags = u16::from_be_bytes([bytes[2], bytes[3]]);
        let qdcount = u16::from_be_bytes([bytes[4], bytes[5]]);
        if qdcount == 0 {
            return Err(DnsError::NoQuestions);
        }

        let (qname, after_name) = decode_qname(bytes, DNS_HEADER_LEN)?;
        if bytes.len() - after_name < 4 {
            return Err(DnsError::TruncatedQuestion);
        }
        let qtype = u16::from_be_bytes([bytes[after_name], bytes[after_name + 1]]);
        let qclass = u16::from_be_bytes([bytes[after_name + 2], bytes[after_name + 3]]);

        Ok(WireDnsQuery {
            id,
            rd: (flags & 0x0100) != 0,
            qr: (flags & 0x8000) != 0,
            rcode: (flags & 0x000F) as u8,
            qname,
            qtype,
            qclass,
            extra_questions: (qdcount as usize).saturating_sub(1),
            first_question_end: after_name + 4,
        })
    }

    fn build_synthetic_response(
        query_bytes: &[u8],
        rcode: u8,
    ) -> Result<SmallBuf<MAX_RESP_CAP>, DnsError> {
        let parsed = parse_query(query_bytes)?;
        let mut out = SmallBuf::<MAX_RESP_CAP>::new();

        #[cfg(not(mutant_dns_corrupt_id))]
        let resp_id = parsed.id;
        #[cfg(mutant_dns_corrupt_id)]
        let resp_id = parsed.id ^ 0x0001; // Mutant M3: corrupts transaction ID

        out.extend(&resp_id.to_be_bytes())?;

        #[cfg(not(mutant_dns_wrong_rcode))]
        let resp_rcode = rcode & 0x0F;
        #[cfg(mutant_dns_wrong_rcode)]
        let resp_rcode = RCODE_NOERROR; // Mutant M2: returns NOERROR instead of NXDOMAIN/SERVFAIL

        let mut resp_flags: u16 = 0x8080 | (resp_rcode as u16);
        if parsed.rd {
            resp_flags |= 0x0100;
        }
        out.extend(&resp_flags.to_be_bytes())?;
        out.extend(&1u16.to_be_bytes())?; // QDCOUNT = 1
        out.extend(&0u16.to_be_bytes())?; // ANCOUNT = 0
        out.extend(&0u16.to_be_bytes())?; // NSCOUNT = 0
        out.extend(&0u16.to_be_bytes())?; // ARCOUNT = 0

        encode_qname(parsed.qname.as_slice(), &mut out)?;
        out.extend(&parsed.qtype.to_be_bytes())?;
        out.extend(&parsed.qclass.to_be_bytes())?;
        Ok(out)
    }

    pub fn build_nxdomain(query_bytes: &[u8]) -> Result<SmallBuf<MAX_RESP_CAP>, DnsError> {
        build_synthetic_response(query_bytes, RCODE_NXDOMAIN)
    }

    pub fn build_servfail(query_bytes: &[u8]) -> Result<SmallBuf<MAX_RESP_CAP>, DnsError> {
        build_synthetic_response(query_bytes, RCODE_SERVFAIL)
    }
}

pub mod policy {
    //! Verbatim `DomainMatcher` from `crates/capsem-core/src/net/policy.rs:17-52`
    //! plus an allocation-free byte-slice mirror (`AsciiDomainMatcher`) for fast CBMC solving.

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum DomainMatcher {
        Exact(String),
        Wildcard(String),
    }

    impl DomainMatcher {
        pub fn parse(pattern: &str) -> Self {
            let lower = pattern.to_lowercase();
            if let Some(suffix) = lower.strip_prefix("*.") {
                DomainMatcher::Wildcard(suffix.to_string())
            } else {
                DomainMatcher::Exact(lower)
            }
        }

        pub fn matches(&self, domain: &str) -> bool {
            let domain = domain.to_lowercase();
            match self {
                DomainMatcher::Exact(exact) => domain == *exact,
                #[cfg(not(mutant_domain_wildcard_matches_base))]
                DomainMatcher::Wildcard(suffix) => domain.ends_with(&format!(".{suffix}")),
                #[cfg(mutant_domain_wildcard_matches_base)]
                DomainMatcher::Wildcard(suffix) => {
                    domain == *suffix || domain.ends_with(&format!(".{suffix}"))
                }
            }
        }

        pub fn pattern_str(&self) -> String {
            match self {
                DomainMatcher::Exact(s) => s.clone(),
                DomainMatcher::Wildcard(s) => format!("*.{s}"),
            }
        }
    }

    /// Allocation-free ASCII equivalent of `DomainMatcher` on RFC 1035 hostnames.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum AsciiDomainMatcher<'a> {
        Exact(&'a [u8]),
        Wildcard(&'a [u8]),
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

    impl<'a> AsciiDomainMatcher<'a> {
        pub fn parse(pattern: &'a [u8]) -> Self {
            if pattern.len() >= 2 && pattern[0] == b'*' && pattern[1] == b'.' {
                AsciiDomainMatcher::Wildcard(&pattern[2..])
            } else {
                AsciiDomainMatcher::Exact(pattern)
            }
        }

        pub fn matches(&self, domain: &[u8]) -> bool {
            match self {
                AsciiDomainMatcher::Exact(exact) => eq_ignore_ascii_case(domain, exact),
                #[cfg(not(mutant_domain_wildcard_matches_base))]
                AsciiDomainMatcher::Wildcard(suffix) => {
                    domain.len() > suffix.len()
                        && domain[domain.len() - suffix.len() - 1] == b'.'
                        && eq_ignore_ascii_case(&domain[domain.len() - suffix.len()..], suffix)
                }
                #[cfg(mutant_domain_wildcard_matches_base)]
                AsciiDomainMatcher::Wildcard(suffix) => {
                    eq_ignore_ascii_case(domain, suffix)
                        || (domain.len() > suffix.len()
                            && domain[domain.len() - suffix.len() - 1] == b'.'
                            && eq_ignore_ascii_case(&domain[domain.len() - suffix.len()..], suffix))
                }
            }
        }
    }
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests {
    use super::policy::{AsciiDomainMatcher, DomainMatcher};
    use super::wire_dns;

    #[test]
    fn wire_dns_matches_rfc1035_fixture_and_round_trips() {
        // Standard query for "api.github.com" (A, IN), id=0x1234, RD=1
        let pkt: &[u8] = &[
            0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            3, b'A', b'p', b'i', 6, b'G', b'i', b't', b'H', b'u', b'b', 3, b'c', b'o', b'm', 0,
            0x00, 0x01, 0x00, 0x01,
        ];
        let parsed = wire_dns::parse_query(pkt).unwrap();
        assert_eq!(parsed.id, 0x1234);
        assert_eq!(parsed.qname.as_slice(), b"api.github.com");
        assert_eq!(parsed.qtype, 1);
        assert_eq!(parsed.qclass, 1);

        let nx = wire_dns::build_nxdomain(pkt).unwrap();
        let nx_parsed = wire_dns::parse_query(nx.as_slice()).unwrap();
        assert_eq!(nx_parsed.id, 0x1234);
        assert_eq!(nx_parsed.rcode, wire_dns::RCODE_NXDOMAIN);
        assert_eq!(nx_parsed.qname.as_slice(), b"api.github.com");

        let sf = wire_dns::build_servfail(pkt).unwrap();
        let sf_parsed = wire_dns::parse_query(sf.as_slice()).unwrap();
        assert_eq!(sf_parsed.id, 0x1234);
        assert_eq!(sf_parsed.rcode, wire_dns::RCODE_SERVFAIL);

        #[cfg(feature = "hickory-probe")]
        {
            let h_parsed = super::hickory_dns::parse_query(pkt).unwrap();
            assert_eq!(h_parsed.id, parsed.id);
            assert_eq!(h_parsed.qname.as_bytes(), parsed.qname.as_slice());
            assert_eq!(h_parsed.qtype, parsed.qtype);
            assert_eq!(h_parsed.qclass, parsed.qclass);
            let h_nx = super::hickory_dns::build_nxdomain(pkt).unwrap();
            let h_nx_parsed = super::hickory_dns::parse_query(&h_nx).unwrap();
            assert_eq!(h_nx_parsed.id, nx_parsed.id);
            assert_eq!(h_nx_parsed.qname.as_bytes(), nx_parsed.qname.as_slice());
        }
    }

    #[test]
    fn ascii_matcher_agrees_with_verbatim_domain_matcher() {
        let patterns = ["*.github.com", "github.com", "*.API.OpenAI.com"];
        let domains = [
            "github.com",
            "api.github.com",
            "API.GITHUB.COM",
            "evil-github.com",
            "xgithub.com",
            ".github.com",
            "sub.api.openai.com",
        ];
        for p in patterns {
            let m_std = DomainMatcher::parse(p);
            let m_asc = AsciiDomainMatcher::parse(p.as_bytes());
            for d in domains {
                assert_eq!(
                    m_std.matches(d),
                    m_asc.matches(d.as_bytes()),
                    "mismatch for pattern={p} domain={d}"
                );
            }
        }
    }
}
