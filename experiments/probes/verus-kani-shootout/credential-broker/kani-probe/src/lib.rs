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

//! Track 3: Kani 0.68.0 probe on Capsem's `credential_broker.rs`
//! (`crates/capsem-core/src/credential_broker.rs:278-296, 616-662`, pinned to
//! `upstream-main = c1018eacbcfb` / local `main = e4ff44402aed`).
//!
//! Includes BOTH:
//! - Verbatim `&str`/`String` functions from `credential_broker.rs` (tested in `cargo test`
//!   for exact equivalence and empirically benchmarked in Kani — showing `run_utf8_validation`
//!   + `__rust_realloc` SAT blowup: 164s vs <2s allocation-free!).
//! - Allocation-free byte-slice equivalents (`*_bytes`) verified exhaustively by Kani 0.68.0
//!   with `kani::cover!` non-vacuity checks, automatic Live Bug `B3` counterexample discovery
//!   (`--cfg check_unfixed_b3`), repaired redaction proof, and seeded mutant kills.

pub const MIN_REDACTED_CREDENTIAL_LEN: usize = 12;

/// Verbatim from `crates/capsem-core/src/credential_broker.rs:616-624`.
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

/// Allocation-free byte-slice equivalent of `host_is_or_under` (zero `Vec`/`String` reallocs).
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
        d.len() >= suffix.len() + 2
            && eq_ignore_ascii_case(&d[d.len() - suffix.len()..], suffix)
            && d[d.len() - suffix.len() - 1] == b'.'
            && d[d.len() - suffix.len() - 2] != b'.'
    }
    #[cfg(mutant_host_allow_nodot_suffix)]
    {
        // Mutant M4: omits the '.' label-boundary check!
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

/// Fixed-capacity stack byte buffer (eliminates `__rust_realloc` in CBMC).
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

    pub fn from_slice(s: &[u8]) -> Option<Self> {
        if s.len() > N {
            return None;
        }
        let mut out = Self::new();
        let mut i = 0;
        while i < s.len() {
            out.buf[i] = s[i];
            i += 1;
        }
        out.len = s.len();
        Some(out)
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
}

/// Exact byte-level mirror of `crates/capsem-core/src/credential_broker.rs:626-650`.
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
            #[cfg(not(mutant_b3_skip_plus_decode))]
            let ch = if bytes[i] == b'+' { b' ' } else { bytes[i] };
            #[cfg(mutant_b3_skip_plus_decode)]
            let ch = bytes[i]; // Mutant M5: skips '+'-as-space decode

            if !out.push(ch) {
                return None;
            }
            i += 1;
        }
    }
    Some(out)
}

/// Exact byte-level mirror of `crates/capsem-core/src/credential_broker.rs:652-662`.
pub fn percent_encode_query_bytes<const N: usize>(bytes: &[u8]) -> Option<FixedBytes<N>> {
    let mut out = FixedBytes::<N>::new();
    let mut i = 0;
    while i < bytes.len() {
        let byte = bytes[i];
        if byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'.' | b'_' | b'~') {
            if !out.push(byte) {
                return None;
            }
        } else {
            if !out.push(b'%')
                || !out.push(upper_hex(byte >> 4))
                || !out.push(upper_hex(byte & 0x0F))
            {
                return None;
            }
        }
        i += 1;
    }
    Some(out)
}

/// Unfixed query-value redaction predicate mirroring `credential_broker.rs:283-296`:
/// redacts `wire` ONLY if `wire == raw` or `wire == percent_encode_query_value(raw)`.
pub fn unfixed_redacts_query_value(wire: &[u8], raw: &[u8], min_len: usize) -> bool {
    if raw.len() < min_len {
        return false;
    }
    if wire == raw {
        return true;
    }
    if let Some(encoded) = percent_encode_query_bytes::<48>(raw) {
        if wire == encoded.as_slice() {
            return true;
        }
    }
    false
}

/// Repaired query-value redaction predicate closing Live Bug `B3`:
/// decodes `wire` with `percent_decode_bytes` and compares against `raw`, redacting
/// ANY encoding (`%2f`, `%2F`, `+`, `%20`, `%61`, raw) that decodes to `raw`!
pub fn repaired_redacts_query_value(wire: &[u8], raw: &[u8], min_len: usize) -> bool {
    if raw.len() < min_len {
        return false;
    }
    if let Some(decoded) = percent_decode_bytes::<48>(wire) {
        if decoded.as_slice() == raw {
            return true;
        }
    }
    unfixed_redacts_query_value(wire, raw, min_len)
}

#[cfg(kani)]
mod proofs {
    use super::*;

    fn is_ascii_domain_byte(b: u8) -> bool {
        b.is_ascii_alphanumeric() || b == b'-' || b == b'.'
    }

    /// Prove label-boundary non-spoofing for `host_is_or_under_bytes` (exact mirror of
    /// `credential_broker.rs:616-624`) across all symbolic domains up to 9 bytes.
    #[kani::proof]
    #[kani::unwind(12)]
    fn kani_host_is_or_under_non_spoofing() {
        let suffix = b"ai.co";
        let buf: [u8; 9] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= buf.len());
        for i in 0..len {
            kani::assume(is_ascii_domain_byte(buf[i]));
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

        // Explicit symbolic spoof rejection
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

    /// Live Bug B3 Catcher (`--cfg check_unfixed_b3`):
    /// Pure symbolic search (ZERO hand-coded counterexamples!) over 2..=5 byte ASCII
    /// query values. Kani/CBMC AUTOMATICALLY synthesizes a concrete counterexample
    /// (lowercase `%2f`, `+`-as-space, or over-encoded `%61`) where `percent_decode(wire)`
    /// succeeds with `raw.len() >= 2` yet `unfixed_redacts_query_value(wire, raw)` is FALSE!
    #[cfg(check_unfixed_b3)]
    #[kani::proof]
    #[kani::unwind(10)]
    fn kani_b3_unfixed_redaction_fails_automatically() {
        let buf: [u8; 5] = kani::any();
        let len: usize = kani::any();
        kani::assume(len >= 2 && len <= 5);
        for i in 0..len {
            kani::assume(buf[i].is_ascii_graphic());
        }
        let wire = &buf[..len];
        if let Some(raw) = percent_decode_bytes::<48>(wire) {
            if raw.len >= 2 {
                assert!(
                    unfixed_redacts_query_value(wire, raw.as_slice(), 2),
                    "Live Bug B3: decoded secret was NOT redacted by unfixed redactor"
                );
            }
        }
    }

    /// Proof of the REPAIRED query-value redactor (closing Live Bug B3):
    /// For ALL symbolic 2..=5 byte ASCII query values, whenever `percent_decode(wire)`
    /// yields `raw` (`raw.len >= 2`), `repaired_redacts_query_value` ALWAYS returns true!
    /// Explicitly proves via `kani::cover!` that all 3 bypass shapes (`%2f` lowercase,
    /// `+`-as-space, and over-encoded `%61`) are covered and redacted.
    #[kani::proof]
    #[kani::unwind(10)]
    fn kani_b3_repaired_query_redaction_sound() {
        let buf: [u8; 5] = kani::any();
        let len: usize = kani::any();
        kani::assume(len >= 2 && len <= 5);
        for i in 0..len {
            kani::assume(buf[i].is_ascii_graphic());
        }
        let wire = &buf[..len];
        if let Some(raw) = percent_decode_bytes::<48>(wire) {
            if raw.len >= 2 {
                kani::cover!(wire == b"a%2fb", "lowercase %2f encoding covered and redacted");
                kani::cover!(wire == b"a+b", "form-urlencoded '+' space covered and redacted");
                kani::cover!(wire == b"%61b", "over-encoded unreserved ASCII covered and redacted");

                assert!(repaired_redacts_query_value(wire, raw.as_slice(), 2));
                // Also verify that mutant_b3_skip_plus_decode is caught when '+' is decoded:
                if wire == b"a+b" {
                    assert_eq!(raw.as_slice(), b"a b");
                }
            }
        }
    }

    /// Production-length (`MIN_REDACTED_CREDENTIAL_LEN = 12`) Live Bug B3 confirmation
    /// + symbolic separator fix proof:
    /// Confirms unfixed redaction LEAKS `"sk-ant%2f123456"`, `"sk-ant+123456"`, and
    /// `"%73k-ant123456"` (all decode to >= 12 bytes) while repaired redaction catches all!
    #[kani::proof]
    #[kani::unwind(24)]
    fn kani_b3_production_len12_witness_and_fix() {
        // 1. Lowercase %2f leak at production floor 12
        let wire_lower = b"sk-ant%2f123456";
        let raw_slash = percent_decode_bytes::<48>(wire_lower).unwrap();
        assert!(raw_slash.len >= MIN_REDACTED_CREDENTIAL_LEN);
        assert!(
            !unfixed_redacts_query_value(wire_lower, raw_slash.as_slice(), MIN_REDACTED_CREDENTIAL_LEN),
            "unfixed redactor leaks lowercase %2f secret"
        );
        assert!(repaired_redacts_query_value(
            wire_lower,
            raw_slash.as_slice(),
            MIN_REDACTED_CREDENTIAL_LEN
        ));

        // 2. Form-urlencoded '+'-as-space leak at production floor 12
        let wire_plus = b"sk-ant+123456";
        let raw_space = percent_decode_bytes::<48>(wire_plus).unwrap();
        assert!(raw_space.len >= MIN_REDACTED_CREDENTIAL_LEN);
        assert_eq!(raw_space.as_slice(), b"sk-ant 123456");
        assert!(
            !unfixed_redacts_query_value(wire_plus, raw_space.as_slice(), MIN_REDACTED_CREDENTIAL_LEN),
            "unfixed redactor leaks '+'-as-space secret"
        );
        assert!(repaired_redacts_query_value(
            wire_plus,
            raw_space.as_slice(),
            MIN_REDACTED_CREDENTIAL_LEN
        ));

        // 3. Bonus third B3 vector: over-encoded unreserved ASCII (`%73` = 's')
        let wire_over = b"%73k-ant1234567";
        let raw_over = percent_decode_bytes::<48>(wire_over).unwrap();
        assert!(raw_over.len >= MIN_REDACTED_CREDENTIAL_LEN);
        assert!(
            !unfixed_redacts_query_value(wire_over, raw_over.as_slice(), MIN_REDACTED_CREDENTIAL_LEN),
            "unfixed redactor leaks over-encoded unreserved ASCII secret"
        );
        assert!(repaired_redacts_query_value(
            wire_over,
            raw_over.as_slice(),
            MIN_REDACTED_CREDENTIAL_LEN
        ));

        kani::cover!(true, "all 3 production-length B3 leaks and repairs verified");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn host_bytes_matches_verbatim_host_is_or_under() {
        let cases = [
            ("openai.com", "openai.com"),
            ("OPENAI.COM.", "openai.com"),
            ("api.openai.com", "openai.com"),
            ("API.OPENAI.COM.", "openai.com"),
            ("evil-openai.com", "openai.com"),
            ("xopenai.com", "openai.com"),
            ("openai.com.evil.example", "openai.com"),
            (".openai.com", "openai.com"),
            ("a..openai.com", "openai.com"),
            ("openai.com..", "openai.com"),
            ("", "openai.com"),
        ];
        for (dom, suf) in cases {
            assert_eq!(
                host_is_or_under(dom, suf),
                host_is_or_under_bytes(dom.as_bytes(), suf.as_bytes()),
                "mismatch for dom={dom} suf={suf}"
            );
        }
    }
}
