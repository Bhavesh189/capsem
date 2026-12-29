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

//! Clean, `std`-only, zero-dependency, Charon+Aeneas-extractable Rust slice
//! capturing the core complexity ceiling, 3-state CEL atom/clause/DNF
//! evaluation, and Sigma negation semantics from:
//! - `crates/capsem-config/src/condition.rs`
//! - `crates/capsem-config/src/security_rule_profile/sigma.rs`
//! - `crates/capsem-config/src/types.rs`
//!
//! Designed so Charon + Aeneas extracts Lean 4 code with **zero generated axioms**.

/// Maximum compiled DNF clauses (`condition.rs:5`).
pub const MAX_COMPILED_CLAUSES: usize = 1024;

/// Maximum total compiled atoms across all DNF clauses (`condition.rs:6`).
pub const MAX_COMPILED_ATOMS: usize = 16384;

/// Overflow-free `usize::saturating_mul` expressed directly in safe Rust so
/// Charon + Aeneas extracts zero external stdlib axioms while preserving exact
/// `usize::saturating_mul` semantics.
pub fn saturating_mul_usize(a: usize, b: usize) -> usize {
    if a == 0 {
        0
    } else if b > usize::MAX / a {
        usize::MAX
    } else {
        a * b
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ComplexityError {
    TooComplex,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DnfCounts {
    pub clauses: usize,
    pub atoms: usize,
}

/// Exact mirror of `condition.rs:8-14`.
pub fn check_complexity(clauses: usize, atoms: usize) -> Result<(), ComplexityError> {
    if clauses > MAX_COMPILED_CLAUSES || atoms > MAX_COMPILED_ATOMS {
        Err(ComplexityError::TooComplex)
    } else {
        Ok(())
    }
}

/// Exact mirror of `condition.rs:108-115` with saturating addition.
pub fn check_disjoin_complexity(lhs: DnfCounts, rhs: DnfCounts) -> Result<DnfCounts, ComplexityError> {
    let next_clauses = lhs.clauses.saturating_add(rhs.clauses);
    let next_atoms = lhs.atoms.saturating_add(rhs.atoms);
    check_complexity(next_clauses, next_atoms)?;
    Ok(DnfCounts {
        clauses: next_clauses,
        atoms: next_atoms,
    })
}

/// Exact mirror of `condition.rs:130-144` with saturating cross-product arithmetic.
pub fn check_conjoin_complexity(lhs: DnfCounts, rhs: DnfCounts) -> Result<DnfCounts, ComplexityError> {
    let next_clauses = saturating_mul_usize(lhs.clauses, rhs.clauses);
    let left_term = saturating_mul_usize(lhs.atoms, rhs.clauses);
    let right_term = saturating_mul_usize(rhs.atoms, lhs.clauses);
    let next_atoms = left_term.saturating_add(right_term);
    check_complexity(next_clauses, next_atoms)?;
    Ok(DnfCounts {
        clauses: next_clauses,
        atoms: next_atoms,
    })
}

/// Exact mirror of `condition.rs:156-159` when appending one atom to every clause.
pub fn check_push_atom_complexity(cur: DnfCounts) -> Result<DnfCounts, ComplexityError> {
    let next_atoms = cur.atoms.saturating_add(cur.clauses);
    check_complexity(cur.clauses, next_atoms)?;
    Ok(DnfCounts {
        clauses: cur.clauses,
        atoms: next_atoms,
    })
}

/// 3-state `Option<PolicySubjectValue>` (`types.rs:354-368`) with interned
/// string identifiers (`u32`) so extraction produces zero string axioms.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PolicyVal {
    /// Field absent from subject (`None`).
    Absent,
    /// Field present as JSON `null`, array, or object (`Some(PolicySubjectValue::Present)`).
    Present,
    /// Field present with string/bool/number string representation (`as_string() == Some(id)`).
    StrId(u32),
}

impl PolicyVal {
    pub fn is_present(self) -> bool {
        match self {
            PolicyVal::Absent => false,
            PolicyVal::Present | PolicyVal::StrId(_) => true,
        }
    }

    pub fn as_str_id(self) -> Option<u32> {
        match self {
            PolicyVal::StrId(id) => Some(id),
            PolicyVal::Absent | PolicyVal::Present => None,
        }
    }
}

/// Core CEL atom variants matching `condition.rs:27-43` plus verified unary `!`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CoreAtom {
    Has { field: usize },
    NotHas { field: usize },
    Eq { field: usize, expected: u32 },
    /// Live `condition.rs:267-278` `!=`: returns `false` on `Absent` and `Present`.
    NotEq { field: usize, expected: u32 },
    /// Verified B1 repair `!(field == expected)`: returns `true` on `Absent` and `Present`.
    NotEqExact { field: usize, expected: u32 },
}

pub fn lookup_field(vals: &[PolicyVal], field: usize) -> PolicyVal {
    if field < vals.len() {
        vals[field]
    } else {
        PolicyVal::Absent
    }
}

/// Exact 3-state atom evaluation mirroring `condition.rs:233-280`.
pub fn eval_atom(atom: CoreAtom, vals: &[PolicyVal]) -> bool {
    match atom {
        CoreAtom::Has { field } => lookup_field(vals, field).is_present(),
        CoreAtom::NotHas { field } => !lookup_field(vals, field).is_present(),
        CoreAtom::Eq { field, expected } => match lookup_field(vals, field).as_str_id() {
            Some(actual) => actual == expected,
            None => false,
        },
        CoreAtom::NotEq { field, expected } => match lookup_field(vals, field).as_str_id() {
            Some(actual) => actual != expected,
            None => false,
        },
        CoreAtom::NotEqExact { field, expected } => match lookup_field(vals, field).as_str_id() {
            Some(actual) => actual != expected,
            None => true,
        },
    }
}

/// Conjunction of atoms in one DNF clause (`condition.rs:70-76`).
pub fn eval_clause(atoms: &[CoreAtom], vals: &[PolicyVal]) -> bool {
    let mut i: usize = 0;
    while i < atoms.len() {
        if !eval_atom(atoms[i], vals) {
            return false;
        }
        i += 1;
    }
    true
}

/// Exact 2-valued Sigma field evaluation for `field: [v0, v1]` (or single value when `v0 == v1`).
pub fn sigma_eval_field_pair(field: usize, v0: u32, v1: u32, vals: &[PolicyVal]) -> bool {
    match lookup_field(vals, field).as_str_id() {
        Some(actual) => actual == v0 || actual == v1,
        None => false,
    }
}

/// Live buggy `sigma.rs:208-219` negation: `field != v0 && field != v1`.
pub fn sigma_eval_neg_buggy_pair(field: usize, v0: u32, v1: u32, vals: &[PolicyVal]) -> bool {
    let a0 = CoreAtom::NotEq { field, expected: v0 };
    let a1 = CoreAtom::NotEq { field, expected: v1 };
    eval_atom(a0, vals) && eval_atom(a1, vals)
}

/// Naive `!has(field) || (field != v0 && field != v1)` negation (fixes `Absent`, fails `Present`).
pub fn sigma_eval_neg_nothas_pair(field: usize, v0: u32, v1: u32, vals: &[PolicyVal]) -> bool {
    let not_has = CoreAtom::NotHas { field };
    let a0 = CoreAtom::NotEq { field, expected: v0 };
    let a1 = CoreAtom::NotEq { field, expected: v1 };
    eval_atom(not_has, vals) || (eval_atom(a0, vals) && eval_atom(a1, vals))
}

/// Verified exact repair `!(field == v0) && !(field == v1)` (sound on `Absent`, `Present`, `StrId`).
pub fn sigma_eval_neg_fixed_pair(field: usize, v0: u32, v1: u32, vals: &[PolicyVal]) -> bool {
    let a0 = CoreAtom::NotEqExact { field, expected: v0 };
    let a1 = CoreAtom::NotEqExact { field, expected: v1 };
    eval_atom(a0, vals) && eval_atom(a1, vals)
}

/// Evaluate a 2-clause disjunction `(c0 || c1)` vs. its 2×2 DNF conjoin product
/// with `(d0 || d1)`: models the core DNF distribution step of `parse_clauses`.
pub fn eval_dnf_2x2_product(
    a0: CoreAtom,
    a1: CoreAtom,
    b0: CoreAtom,
    b1: CoreAtom,
    vals: &[PolicyVal],
) -> bool {
    let c00 = eval_atom(a0, vals) && eval_atom(b0, vals);
    let c01 = eval_atom(a0, vals) && eval_atom(b1, vals);
    let c10 = eval_atom(a1, vals) && eval_atom(b0, vals);
    let c11 = eval_atom(a1, vals) && eval_atom(b1, vals);
    c00 || c01 || c10 || c11
}

/// Direct AST evaluation of `(a0 || a1) && (b0 || b1)`.
pub fn eval_ast_2x2_conj_of_disj(
    a0: CoreAtom,
    a1: CoreAtom,
    b0: CoreAtom,
    b1: CoreAtom,
    vals: &[PolicyVal],
) -> bool {
    (eval_atom(a0, vals) || eval_atom(a1, vals)) && (eval_atom(b0, vals) || eval_atom(b1, vals))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn complexity_ceiling_rejects_overflow_and_over_cap() {
        assert!(check_complexity(MAX_COMPILED_CLAUSES, MAX_COMPILED_ATOMS).is_ok());
        assert!(check_complexity(MAX_COMPILED_CLAUSES + 1, 1).is_err());
        assert!(check_complexity(1, MAX_COMPILED_ATOMS + 1).is_err());
        // Overflow attempt: 2^32 * 2^32 saturates to usize::MAX > 1024.
        let big = DnfCounts { clauses: 1usize << 32, atoms: 0 };
        assert!(check_conjoin_complexity(big, big).is_err());
    }

    #[test]
    fn sigma_negation_exposes_b1a_and_b1b_and_fixed_matches_all_states() {
        for val in [PolicyVal::Absent, PolicyVal::Present, PolicyVal::StrId(1), PolicyVal::StrId(2), PolicyVal::StrId(9)] {
            let vals = [val];
            let pos = sigma_eval_field_pair(0, 1, 2, &vals);
            let fixed = sigma_eval_neg_fixed_pair(0, 1, 2, &vals);
            assert_eq!(fixed, !pos);
        }
        // B1a: Absent fails buggy
        assert!(!sigma_eval_neg_buggy_pair(0, 1, 2, &[PolicyVal::Absent]));
        // B1b: Present fails naive !has || !=
        assert!(!sigma_eval_neg_nothas_pair(0, 1, 2, &[PolicyVal::Present]));
    }
}
