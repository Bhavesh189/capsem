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

//! Pure matching, DNF complexity budget, and byte-scanner contracts matching
//! `crates/capsem-config/src/condition.rs`.
//!
//! Capsem's condition evaluator uses a custom 2-valued collapse on missing/non-string
//! fields (`Absent` and `Present` both evaluate comparison atoms to `false`, for BOTH
//! `==` and `!=`). Every function carrying `verus_spec` below is proved by Verus + Z3
//! except `looks_like_pii_seam`, which is explicitly marked `external_body`, allowlisted
//! in `allowlist.toml`, and property-tested in `rust-grounding/tests/contract_grounding.rs`.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_COMPILED_CLAUSES: usize = 1024;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_COMPILED_ATOMS: usize = 16 * 1024;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ComparisonOperator {
    Eq,
    NotEq,
}

/// Three-state subject field matching `capsem_config::PolicySubjectValue`:
/// - `Absent`: field missing (`None`)
/// - `Present`: field present but non-string (e.g. JSON `null`/array/object)
/// - `StrTag(id)`: string value represented by an exact equality tag
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldValue {
    Absent,
    Present,
    StrTag(u64),
}

/// Shared runtime + spec predicate for Capsem's DNF expansion complexity ceiling.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
#[cfg_attr(verus_keep_ghost, verus_spec(returns complexity_within_limits(clauses, atoms)))]
pub const fn complexity_within_limits(clauses: usize, atoms: usize) -> bool {
    clauses <= MAX_COMPILED_CLAUSES && atoms <= MAX_COMPILED_ATOMS
}

/// Mirrors `capsem_config::condition::check_complexity`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> complexity_within_limits(clauses, atoms),
))]
pub const fn check_complexity(clauses: usize, atoms: usize) -> Result<(), &'static str> {
    #[cfg(mutant_complexity_off_by_one)]
    {
        if clauses >= MAX_COMPILED_CLAUSES || atoms > MAX_COMPILED_ATOMS {
            Err("policy condition is too complex after expanding grouped alternatives")
        } else {
            Ok(())
        }
    }
    #[cfg(not(mutant_complexity_off_by_one))]
    {
        if !complexity_within_limits(clauses, atoms) {
            Err("policy condition is too complex after expanding grouped alternatives")
        } else {
            Ok(())
        }
    }
}

/// Mirrors `ConditionAtom::Has` (`subject.get_policy_field(field).is_some()`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r <==> (value != FieldValue::Absent),
))]
pub const fn eval_has(value: FieldValue) -> bool {
    !matches!(value, FieldValue::Absent)
}

/// Mirrors `ConditionAtom::Comparison` (`==` / `!=`).
///
/// Proves Capsem's 2-valued leaf collapse: both `Absent` and non-string `Present`
/// return `false` regardless of whether `operator` is `Eq` or `NotEq`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        match value {
            FieldValue::Absent | FieldValue::Present => !r,
            FieldValue::StrTag(actual) => match operator {
                ComparisonOperator::Eq => r <==> (actual == expected),
                ComparisonOperator::NotEq => r <==> (actual != expected),
            },
        },
))]
pub const fn eval_comparison(
    value: FieldValue,
    operator: ComparisonOperator,
    expected: u64,
) -> bool {
    let FieldValue::StrTag(actual) = value else {
        return false;
    };
    let matches = actual == expected;
    match operator {
        ComparisonOperator::Eq => matches,
        ComparisonOperator::NotEq => !matches,
    }
}

/// Evaluate one conjunctive clause (`&&` across atom outcomes).
///
/// Mirrors the inner loop of `CompiledCondition::evaluate`.
#[cfg_attr(verus_keep_ghost, verus_spec(all_match =>
    ensures
        all_match <==> (forall|k: int| 0 <= k < atom_results@.len() ==> atom_results@[k]),
))]
pub fn eval_clause_flags(atom_results: &[bool]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= atom_results.len(),
            forall|k: int| 0 <= k < i ==> atom_results@[k],
        decreases atom_results.len() - i,
    ))]
    while i < atom_results.len() {
        if !atom_results[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Evaluate a Disjunctive Normal Form condition (`||` across clause outcomes).
///
/// Mirrors the outer loop of `CompiledCondition::evaluate`.
#[cfg_attr(verus_keep_ghost, verus_spec(any_match =>
    ensures
        any_match <==> (exists|k: int| 0 <= k < clause_results@.len() && clause_results@[k]),
        clause_results@.len() == 0 ==> !any_match,
))]
pub fn eval_dnf_flags(clause_results: &[bool]) -> bool {
    #[cfg(mutant_dnf_empty_true)]
    {
        if clause_results.is_empty() {
            return true;
        }
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= clause_results.len(),
            forall|k: int| 0 <= k < i ==> !clause_results@[k],
        decreases clause_results.len() - i,
    ))]
    while i < clause_results.len() {
        if clause_results[i] {
            return true;
        }
        i += 1;
    }
    false
}

/// Count top-level occurrences of a 2-byte ASCII operator (such as `||` or `&&`)
/// outside single/double-quoted strings and parenthesized groups.
///
/// Mirrors the byte-wise quote/escape/paren state machine of
/// `capsem_config::condition::split_top_level_operator`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        // True for every Rust slice; lets Z3 prove `i + 2` never overflows usize.
        bytes@.len() <= isize::MAX,
    ensures
        match res {
            Ok(count) => count <= bytes@.len(),
            Err(_) => true, // No guarantee on malformed quote/paren syntax.
        },
))]
pub fn count_top_level_pair_ops(bytes: &[u8], op0: u8, op1: u8) -> Result<usize, &'static str> {
    let mut count: usize = 0;
    let mut quote: Option<u8> = None;
    let mut escaped = false;
    let mut paren_depth: usize = 0;
    let mut i: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@.len() <= isize::MAX,
            i <= bytes.len(),
            count <= i,
            paren_depth <= i,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(active_quote) = quote {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == active_quote {
                quote = None;
            }
            i += 1;
            continue;
        }

        if b == b'\'' || b == b'"' {
            quote = Some(b);
            i += 1;
        } else if b == b'(' {
            paren_depth += 1;
            i += 1;
        } else if b == b')' {
            let Some(next_depth) = paren_depth.checked_sub(1) else {
                return Err("policy condition has unmatched ')'");
            };
            paren_depth = next_depth;
            i += 1;
        } else if paren_depth == 0 && i + 1 < bytes.len() && bytes[i] == op0 && bytes[i + 1] == op1
        {
            count += 1;
            i += 2;
        } else {
            i += 1;
        }
    }

    if quote.is_some() {
        return Err("policy condition has an unterminated string literal");
    }
    #[cfg(not(mutant_scanner_unmatched_ok))]
    if paren_depth != 0 {
        return Err("policy condition has unmatched '('");
    }
    #[cfg(mutant_scanner_unmatched_ok)]
    {
        // Deliberately return an out-of-bounds sentinel count to trigger Z3 postcondition failure.
        return Ok(bytes.len() + 1);
    }
    Ok(count)
}

/// Trusted PII detection seam mirroring `capsem_config::condition::looks_like_pii`.
///
/// Verification: trusted (`external_body`) because production `looks_like_pii` uses
/// `str::contains('@')` and a compiled `regex::Regex` (`\b\d{3}-\d{2}-\d{4}\b`), which
/// Verus does not model. Allowlisted in `allowlist.toml` and property-tested by
/// `proptest_looks_like_pii_contract` in `rust-grounding/tests/contract_grounding.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        value@.len() == 0 ==> !ret,
))]
pub fn looks_like_pii_seam(value: &str) -> bool {
    if value.contains('@') {
        return true;
    }
    let bytes = value.as_bytes();
    if bytes.len() < 11 {
        return false;
    }
    for i in 0..=bytes.len() - 11 {
        let left_ok = i == 0 || !is_word_byte(bytes[i - 1]);
        let right_ok = i + 11 == bytes.len() || !is_word_byte(bytes[i + 11]);
        if left_ok
            && right_ok
            && bytes[i].is_ascii_digit()
            && bytes[i + 1].is_ascii_digit()
            && bytes[i + 2].is_ascii_digit()
            && bytes[i + 3] == b'-'
            && bytes[i + 4].is_ascii_digit()
            && bytes[i + 5].is_ascii_digit()
            && bytes[i + 6] == b'-'
            && bytes[i + 7].is_ascii_digit()
            && bytes[i + 8].is_ascii_digit()
            && bytes[i + 9].is_ascii_digit()
            && bytes[i + 10].is_ascii_digit()
        {
            return true;
        }
    }
    false
}

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Evaluate `contains_pii` on an optional string field, collapsing `None` to `false`.
///
/// Proved assuming only `looks_like_pii_seam`'s contract above.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        field_value.is_none() ==> !r,
        match field_value {
            Some(s) if s@.len() == 0 => !r,
            _ => true, // No guarantee beyond `looks_like_pii_seam`.
        },
))]
pub fn eval_contains_pii(field_value: Option<&str>) -> bool {
    let Some(actual) = field_value else {
        return false;
    };
    looks_like_pii_seam(actual)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn complexity_ceiling_exact_boundary() {
        assert!(check_complexity(MAX_COMPILED_CLAUSES, MAX_COMPILED_ATOMS).is_ok());
        assert!(check_complexity(MAX_COMPILED_CLAUSES + 1, 0).is_err());
        assert!(check_complexity(0, MAX_COMPILED_ATOMS + 1).is_err());
    }

    #[test]
    fn capsem_two_valued_comparison_collapse() {
        assert!(!eval_comparison(FieldValue::Absent, ComparisonOperator::Eq, 1));
        assert!(!eval_comparison(FieldValue::Absent, ComparisonOperator::NotEq, 1));
        assert!(!eval_comparison(FieldValue::Present, ComparisonOperator::Eq, 1));
        assert!(!eval_comparison(FieldValue::Present, ComparisonOperator::NotEq, 1));
        assert!(eval_comparison(FieldValue::StrTag(7), ComparisonOperator::Eq, 7));
        assert!(!eval_comparison(FieldValue::StrTag(7), ComparisonOperator::NotEq, 7));
        assert!(eval_comparison(FieldValue::StrTag(7), ComparisonOperator::NotEq, 8));
    }

    #[test]
    fn clause_and_dnf_evaluators() {
        assert!(eval_clause_flags(&[]));
        assert!(eval_clause_flags(&[true, true]));
        assert!(!eval_clause_flags(&[true, false, true]));
        assert!(!eval_dnf_flags(&[]));
        assert!(!eval_dnf_flags(&[false, false]));
        assert!(eval_dnf_flags(&[false, true, false]));
    }

    #[test]
    fn scanner_ignores_quoted_and_grouped_operators() {
        let s = br#"(a == "x||y" || b == 'z||w') || c == "ok""#;
        assert_eq!(count_top_level_pair_ops(s, b'|', b'|'), Ok(1));
        assert!(count_top_level_pair_ops(br#"(a == "unterminated"#, b'|', b'|').is_err());
        assert!(count_top_level_pair_ops(br#"a == "x")"#, b'|', b'|').is_err());
    }

    #[test]
    fn pii_seam_handles_empty_email_and_ssn() {
        assert!(!eval_contains_pii(None));
        assert!(!eval_contains_pii(Some("")));
        assert!(eval_contains_pii(Some("user@example.com")));
        assert!(eval_contains_pii(Some("id 123-45-6789 end")));
        assert!(!eval_contains_pii(Some("id 123-45-67890 end")));
    }
}
