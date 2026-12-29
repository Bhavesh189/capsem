/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import CelDnfSigmaCore

/-!
# Specifications Over Aeneas-Extracted `CelDnfSigmaCore.lean`

States the core C-01 safety and equivalence properties directly over the
Charon + Aeneas `Result` monadic functions extracted from `rust-slice/src/lib.rs`,
using Aeneas's native weakest-precondition Hoare triples (`⦃ ... ⦄`, which
simultaneously prove panic-freedom / total termination AND functional correctness).
-/

open Aeneas Aeneas.Std Result
open cel_dnf_sigma_core

namespace Capsem.AeneasCelDnfSigma

/-- Complexity ceiling & overflow-freedom directly over extracted Rust functions. -/
def Spec_Aeneas_ComplexityCeiling : Prop :=
  (∀ (a b : Std.Usize),
      saturating_mul_usize a b ⦃ r => r.val = min Usize.max (a.val * b.val) ⦄) ∧
  (∀ (c a : Std.Usize),
      check_complexity c a ⦃ res =>
        (res = .Ok () ↔ c.val ≤ 1024 ∧ a.val ≤ 16384) ⦄) ∧
  (∀ (lhs rhs : DnfCounts),
      check_disjoin_complexity lhs rhs ⦃ res =>
        match res with
        | .Ok out =>
          lhs.clauses.val + rhs.clauses.val ≤ 1024 ∧
          lhs.atoms.val + rhs.atoms.val ≤ 16384 ∧
          out.clauses.val = lhs.clauses.val + rhs.clauses.val ∧
          out.atoms.val = lhs.atoms.val + rhs.atoms.val
        | .Err _ =>
          lhs.clauses.val + rhs.clauses.val > 1024 ∨
          lhs.atoms.val + rhs.atoms.val > 16384 ⦄) ∧
  (∀ (lhs rhs : DnfCounts),
      check_conjoin_complexity lhs rhs ⦃ res =>
        match res with
        | .Ok out =>
          lhs.clauses.val * rhs.clauses.val ≤ 1024 ∧
          lhs.atoms.val * rhs.clauses.val + rhs.atoms.val * lhs.clauses.val ≤ 16384 ∧
          out.clauses.val = lhs.clauses.val * rhs.clauses.val ∧
          out.atoms.val = lhs.atoms.val * rhs.clauses.val + rhs.atoms.val * lhs.clauses.val
        | .Err _ =>
          lhs.clauses.val * rhs.clauses.val > 1024 ∨
          lhs.atoms.val * rhs.clauses.val + rhs.atoms.val * lhs.clauses.val > 16384 ⦄)

/-- DNF distribution soundness & panic-freedom directly over extracted Rust functions. -/
def Spec_Aeneas_DnfDistribution : Prop :=
  ∀ (a0 a1 b0 b1 : CoreAtom) (vals : Slice PolicyVal),
    eval_dnf_2x2_product a0 a1 b0 b1 vals ⦃ b =>
      eval_ast_2x2_conj_of_disj a0 a1 b0 b1 vals ⦃ b' => b = b' ⦄ ⦄

/-- Sigma negation soundness & B1a/B1b refutations directly over extracted Rust functions. -/
def Spec_Aeneas_SigmaNegation : Prop :=
  -- (a) Universal soundness of exact repair `!(f == v0) && !(f == v1)`
  (∀ (field : Std.Usize) (v0 v1 : Std.U32) (vals : Slice PolicyVal),
      sigma_eval_field_pair field v0 v1 vals ⦃ b =>
        sigma_eval_neg_fixed_pair field v0 v1 vals ⦃ bn => bn = !b ⦄ ⦄) ∧
  -- (b) Live B1a refutation on `PolicyVal.Absent`
  (¬ ∀ (field : Std.Usize) (v0 v1 : Std.U32) (vals : Slice PolicyVal),
      sigma_eval_field_pair field v0 v1 vals ⦃ b =>
        sigma_eval_neg_buggy_pair field v0 v1 vals ⦃ bn => bn = !b ⦄ ⦄) ∧
  -- (c) Naive `!has(f) || (f != v0 && f != v1)` refutation on `PolicyVal.Present` (`B1b`)
  (¬ ∀ (field : Std.Usize) (v0 v1 : Std.U32) (vals : Slice PolicyVal),
      sigma_eval_field_pair field v0 v1 vals ⦃ b =>
        sigma_eval_neg_nothas_pair field v0 v1 vals ⦃ bn => bn = !b ⦄ ⦄)

end Capsem.AeneasCelDnfSigma
