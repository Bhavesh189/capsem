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

module

public import CelDnfSigma.Spec
public import CelDnfSigma.Proofs

/-!
# Formal Anti-Vacuity Mutant Refutations (`M1`–`M5`)

Proves inside Lean 4 that every seeded semantic mutant violates its
corresponding security theorem. (In addition, `scripts/check.sh` performs live
source-level mutant re-injection into `Spec.lean`, verifying `Spec.lean`
compiles cleanly while `Proofs.lean` fails `lake build`.)
-/

@[expose] public section

namespace Capsem.CelDnfSigma.Mutants

open Capsem.CelDnfSigma

/-- `M1`: Swapping `&&` and `||` in DNF compilation breaks `Spec_CelDnfSemanticEquivalence`. -/
def compileToDnf_M1_swapOps : CelExpr → Except String CompiledDnf
  | .atom a => do checkComplexity 1 1; .ok [[a]]
  | .or l r => do let dl ← compileToDnf_M1_swapOps l; let dr ← compileToDnf_M1_swapOps r; dnfConjoin dl dr
  | .and l r => do let dl ← compileToDnf_M1_swapOps l; let dr ← compileToDnf_M1_swapOps r; dnfDisjoin dl dr

theorem mutant_M1_violates_dnf_equivalence :
    ¬ ∀ (o : AtomOracle) (σ : Valuation) (e : CelExpr) (dnf : CompiledDnf),
        compileToDnf_M1_swapOps e = .ok dnf →
          evalDnf o σ dnf = evalAst o σ e := by
  intro h
  let o : AtomOracle := ⟨fun _ _ => false, fun _ => false⟩
  let σ : Valuation := fun f => if f == "a" then some (.str "1") else none
  let e : CelExpr := .and (.atom (.has "a")) (.atom (.has "b"))
  have hc : compileToDnf_M1_swapOps e = .ok [[.has "a"], [.has "b"]] := rfl
  have heq := h o σ e [[.has "a"], [.has "b"]] hc
  have h1 : evalDnf o σ [[.has "a"], [.has "b"]] = true := rfl
  have h2 : evalAst o σ e = false := rfl
  rw [h1, h2] at heq
  cases heq

/-- `M2`: Dropping `saturating_mul` in `checkConjoinComplexity` (using wrapping
    64-bit `UInt64` multiplication) allows `2^32 * 2^32 = 0 ≤ 1024` overflow bypass! -/
def checkConjoinComplexity_M2_wrapping (c1 a1 c2 a2 : UInt64) : Except String Unit :=
  checkComplexity (c1 * c2) (a1 * c2 + a2 * c1)

theorem mutant_M2_violates_complexity_ceiling :
    ¬ ∀ (c1 a1 c2 a2 : UInt64),
        checkConjoinComplexity_M2_wrapping c1 a1 c2 a2 = .ok () →
          c1.toNat * c2.toNat ≤ MAX_COMPILED_CLAUSES := by
  intro h
  have hc : checkConjoinComplexity_M2_wrapping (UInt64.ofNat 4294967296) 0 (UInt64.ofNat 4294967296) 0 = .ok () :=
    rfl
  have hle := h (UInt64.ofNat 4294967296) 0 (UInt64.ofNat 4294967296) 0 hc
  have hbig : ¬ ((UInt64.ofNat 4294967296).toNat * (UInt64.ofNat 4294967296).toNat ≤ MAX_COMPILED_CLAUSES) := by
    decide
  exact hbig hle

/-- `M3`: Dropping backslash-escape tracking in `splitTopLevel` causes escaped
    quotes containing `||` to split the condition erroneously. -/
def splitTopLevelFuel_M3_noEscape
    (op : List Char)
    : Nat → Option Char → Nat → List Char → List (List Char) → List Char → Except String (List (List Char))
  | 0, _, _, _, _, _ => .error "fuel"
  | _ + 1, quote, parenDepth, curRev, accRev, [] =>
    if quote.isSome then .error "unterminated"
    else if parenDepth != 0 then .error "unmatched"
    else
      let atom := trimChars curRev.reverse
      if atom.isEmpty then .error "empty"
      else .ok ((atom :: accRev).reverse)
  | fuel + 1, quote, parenDepth, curRev, accRev, c :: rest =>
    match quote with
    | some activeQuote =>
      let nextQuote := if c == activeQuote then none else some activeQuote
      splitTopLevelFuel_M3_noEscape op fuel nextQuote parenDepth (c :: curRev) accRev rest
    | none =>
      if c == '\'' || c == '"' then
        splitTopLevelFuel_M3_noEscape op fuel (some c) parenDepth (c :: curRev) accRev rest
      else if c == '(' then
        splitTopLevelFuel_M3_noEscape op fuel none (parenDepth + 1) (c :: curRev) accRev rest
      else if c == ')' then
        match parenDepth with
        | 0 => .error "unmatched ')'"
        | d + 1 => splitTopLevelFuel_M3_noEscape op fuel none d (c :: curRev) accRev rest
      else if parenDepth == 0 && op.isPrefixOf (c :: rest) then
        let atom := trimChars curRev.reverse
        if atom.isEmpty then .error "empty"
        else splitTopLevelFuel_M3_noEscape op fuel none 0 [] (atom :: accRev) ((c :: rest).drop op.length)
      else
        splitTopLevelFuel_M3_noEscape op fuel none parenDepth (c :: curRev) accRev rest

theorem mutant_M3_violates_escaped_quote_splitting :
    splitTopLevelFuel_M3_noEscape ['|', '|']
      (("http.path == \"say \\\" || \\\"\"").toList.length + 1) none 0 [] []
      ("http.path == \"say \\\" || \\\"\"").toList ≠
      .ok [("http.path == \"say \\\" || \\\"\"").toList] := by
  intro h
  cases h

/-- `M4`: Live Bug `B1a` (`sigma.rs` missing-field negation mismatch). -/
theorem mutant_M4_live_B1a_missing_field_negation :
    ¬ ∀ (oracle : AtomOracle) (σ : Valuation) (sel : SigmaSelection) (e : CelExpr),
        compileSigmaSelectionNegBuggy sel = some e →
          evalAst oracle σ e = !(evalSigmaSelection σ sel) :=
  theorem3a_sigma_buggy_refuted_missing_field

/-- `M5`: Naive `!has(f) || f != v` repair still fails on `PolicyValue.present` (`null`/`[]`/`{}`). -/
theorem mutant_M5_naive_nothas_fails_on_present :
    ¬ ∀ (oracle : AtomOracle) (σ : Valuation) (sel : SigmaSelection) (e : CelExpr),
        compileSigmaSelectionNegNotHas sel = some e →
          evalAst oracle σ e = !(evalSigmaSelection σ sel) :=
  theorem3c_sigma_nothas_refuted_present_null

end Capsem.CelDnfSigma.Mutants
