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

//! Target 4: The Exact Formal Boundary Where Rust's Type System Stops.
//!
//! Each module below uses idiomatic, strongly-typed safe Rust (sealed enums, newtypes,
//! zero `unsafe`, zero raw primitives) and compiles cleanly under `rustc` — yet harbors
//! a genuine Capsem security or conservation bug (`B1`, `B2`, `B3`, `C-09`) because the
//! violated invariant is a *universally quantified semantic relation* across two
//! functions, arbitrary stream partitions, or dynamic collection sums.

use std::collections::BTreeMap;

// ============================================================================
// Boundary Case 1 (Live Bug B1): CEL / Sigma Negation Semantic Equivalence
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CelAtom {
    Eq { field: String, value: String },
    Ne { field: String, value: String },
    Has { field: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CelExpr {
    Atom(CelAtom),
    And(Box<CelExpr>, Box<CelExpr>),
    Or(Box<CelExpr>, Box<CelExpr>),
}

/// Evaluates Capsem's 2-valued CEL subset over partial field maps (`condition.rs:267-278`):
/// both `==` and `!=` return `false` when `subject.get(field)` is `None`.
pub fn eval_cel(expr: &CelExpr, env: &BTreeMap<String, String>) -> bool {
    match expr {
        CelExpr::Atom(CelAtom::Eq { field, value }) => env.get(field).is_some_and(|v| v == value),
        CelExpr::Atom(CelAtom::Ne { field, value }) => env.get(field).is_some_and(|v| v != value),
        CelExpr::Atom(CelAtom::Has { field }) => env.contains_key(field),
        CelExpr::And(a, b) => eval_cel(a, env) && eval_cel(b, env),
        CelExpr::Or(a, b) => eval_cel(a, env) || eval_cel(b, env),
    }
}

/// Buggy Sigma `not (field == value)` compiler (`sigma.rs:208-219`): well-typed `CelExpr`,
/// yet `eval_cel(&sigma_negate_buggy(f, v), env) != !eval_cel(&Eq{f, v}, env)` when `f` is `None`.
pub fn sigma_negate_buggy(field: &str, value: &str) -> CelExpr {
    CelExpr::Atom(CelAtom::Ne {
        field: field.to_string(),
        value: value.to_string(),
    })
}

// ============================================================================
// Boundary Case 2 (Live Bug B2a): Streaming Multi-Member Gzip Partition Invariance
// ============================================================================

/// Toy framed-member stream (models RFC 1952 concatenated gzip members `[LEN, payload...]`).
/// Every state transition is a strongly-typed enum, yet stopping on `MemberDone` drops member 2+.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StreamDecoderState {
    ReadingLen,
    ReadingPayload { remaining: usize },
    FinishedFirstMember,
}

pub fn decode_stream_buggy(chunks: &[&[u8]]) -> Vec<u8> {
    let mut state = StreamDecoderState::ReadingLen;
    let mut out = Vec::new();
    for chunk in chunks {
        for &b in *chunk {
            match state {
                StreamDecoderState::ReadingLen => {
                    state = if b == 0 {
                        StreamDecoderState::FinishedFirstMember
                    } else {
                        StreamDecoderState::ReadingPayload {
                            remaining: b as usize,
                        }
                    };
                }
                StreamDecoderState::ReadingPayload { remaining } => {
                    out.push(b);
                    state = if remaining == 1 {
                        StreamDecoderState::FinishedFirstMember
                    } else {
                        StreamDecoderState::ReadingPayload {
                            remaining: remaining - 1,
                        }
                    };
                }
                StreamDecoderState::FinishedFirstMember => {
                    // Mirrors `decompression_hook.rs:178`: silently discards trailing members!
                }
            }
        }
    }
    out
}

pub fn decode_multi_member_oracle(whole: &[u8]) -> Vec<u8> {
    let mut i = 0;
    let mut out = Vec::new();
    while i < whole.len() {
        let len = whole[i] as usize;
        i += 1;
        out.extend_from_slice(&whole[i..i + len]);
        i += len;
    }
    out
}

// ============================================================================
// Boundary Case 3 (Live Bug B3): Query Decode-vs-Redact Round-Trip Asymmetry
// ============================================================================

/// Strongly-typed secret wrapper: cannot accidentally Display/Debug raw secret!
pub struct BrokerSecret(String);

impl BrokerSecret {
    pub fn new(raw: &str) -> Self {
        Self(raw.to_string())
    }
}

pub fn percent_decode_query(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'+' {
            out.push(b' ');
            i += 1;
        } else if bytes[i] == b'%' && i + 2 < bytes.len() {
            if let (Some(hi), Some(lo)) = (hex_val(bytes[i + 1]), hex_val(bytes[i + 2])) {
                out.push((hi << 4) | lo);
                i += 3;
                continue;
            }
            out.push(bytes[i]);
            i += 1;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

pub fn percent_encode_uppercase_only(raw: &str) -> String {
    let mut out = String::new();
    for &b in raw.as_bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

/// Mirrors `credential_broker.rs:283-296`: even with `BrokerSecret` newtype,
/// `redact_buggy` misses lowercase `%2f` and `'+'`-for-space encodings!
pub fn redact_query_buggy(logged_url: &str, secret: &BrokerSecret) -> String {
    let upper = percent_encode_uppercase_only(&secret.0);
    logged_url
        .replace(&secret.0, "[REDACTED]")
        .replace(&upper, "[REDACTED]")
}

// ============================================================================
// Boundary Case 4 (Candidate C-09): Resource Accounting Conservation (`held_bytes`)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct AskKey(pub u64);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ByteQuota(usize);

pub struct ApprovalAccounting {
    limit: ByteQuota,
    held_bytes: usize,
    entries: BTreeMap<AskKey, usize>,
}

impl ApprovalAccounting {
    pub fn new(limit: usize) -> Self {
        Self {
            limit: ByteQuota(limit),
            held_bytes: 0,
            entries: BTreeMap::new(),
        }
    }

    pub fn reserve(&mut self, key: AskKey, bytes: usize) -> Result<(), &'static str> {
        let next = self.held_bytes.checked_add(bytes).ok_or("overflow")?;
        if next > self.limit.0 {
            return Err("quota exceeded");
        }
        if let Some(prev) = self.entries.insert(key, bytes) {
            // Subtle accounting bug on duplicate key or cancelled entry: `prev` leaked!
            let _ = prev;
        }
        self.held_bytes = next;
        Ok(())
    }

    pub fn invariant_holds(&self) -> bool {
        let exact_sum: usize = self.entries.values().copied().sum();
        self.held_bytes == exact_sum && self.held_bytes <= self.limit.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn b1_well_typed_sigma_negation_fails_open_on_missing_optional_field() {
        // Policy: `tcp.port == "443" && not (http.method == "GET")`
        let guard = CelExpr::Atom(CelAtom::Eq {
            field: "tcp.port".into(),
            value: "443".into(),
        });
        let selection = CelExpr::Atom(CelAtom::Eq {
            field: "http.method".into(),
            value: "GET".into(),
        });
        let compiled_rule = CelExpr::And(
            Box::new(guard.clone()),
            Box::new(sigma_negate_buggy("http.method", "GET")),
        );

        // Raw non-HTTP TLS tunnel on port 443: `http.method` is absent (`None`).
        let mut env = BTreeMap::new();
        env.insert("tcp.port".into(), "443".into());

        assert!(eval_cel(&guard, &env));
        assert!(!eval_cel(&selection, &env));
        // True semantic `guard && !selection` is `true`, yet well-typed `compiled_rule` evaluates to `false`!
        assert!(!eval_cel(&compiled_rule, &env));
    }

    #[test]
    fn b2_well_typed_stream_decoder_drops_concatenated_second_member() {
        // Member 1: len=2 "ok"; Member 2: len=4 "evil"
        let stream = b"\x02ok\x04evil";
        assert_eq!(decode_multi_member_oracle(stream), b"okevil");
        assert_eq!(decode_stream_buggy(&[&stream[..3], &stream[3..]]), b"ok");
    }

    #[test]
    fn b3_well_typed_secret_newtype_still_leaks_lowercase_and_plus_encoded_queries() {
        let secret = BrokerSecret::new("sk/live token");
        let guest_query = "https://api.example.test/v1?auth=sk%2flive+token";
        // Broker detects the credential after `percent_decode_query`:
        assert!(percent_decode_query(guest_query).contains("sk/live token"));
        // Yet `redact_query_buggy` leaves the lowercase `%2f` + `+` secret completely unredacted!
        let logged = redact_query_buggy(guest_query, &secret);
        assert!(logged.contains("sk%2flive+token"));
    }

    #[test]
    fn c09_well_typed_byte_quota_drifts_from_sum_invariant_without_ghost_proof() {
        let mut broker = ApprovalAccounting::new(1024);
        broker.reserve(AskKey(1), 400).unwrap();
        assert!(broker.invariant_holds());
        broker.reserve(AskKey(1), 200).unwrap();
        assert!(
            !broker.invariant_holds(),
            "Rust types cannot enforce `held_bytes == sum(entries.values())` across mutations"
        );
    }
}
