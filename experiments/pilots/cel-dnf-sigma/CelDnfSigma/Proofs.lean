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

/-!
# Machine-Checked Proofs for Capsem C-01 (`CEL -> DNF`, Complexity Ceiling, Sigma B1)

All proofs compile with zero `sorry`, zero `admit`, zero external Lake
dependencies, and audited kernel axioms `⊆ {propext, Quot.sound}`.
-/

@[expose] public section

namespace Capsem.CelDnfSigma

/-! ## 1. Helper Lemmas on `totalAtoms`, `evalClause`, `evalDnf`, and `foldExpr` -/

theorem foldl_add_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

theorem totalAtoms_nil : totalAtoms [] = 0 := rfl

theorem totalAtoms_cons (c : ConditionClause) (cs : CompiledDnf) :
    totalAtoms (c :: cs) = c.length + totalAtoms cs := by
  unfold totalAtoms
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_shift List.length cs c.length

theorem totalAtoms_append (a b : CompiledDnf) :
    totalAtoms (a ++ b) = totalAtoms a + totalAtoms b := by
  induction a with
  | nil => simp [totalAtoms_nil]
  | cons c cs ih =>
    simp only [List.cons_append, totalAtoms_cons, ih]
    omega

theorem totalAtoms_map_append (c : ConditionClause) (b : CompiledDnf) :
    totalAtoms (b.map (fun c2 => c ++ c2)) = c.length * b.length + totalAtoms b := by
  induction b with
  | nil => simp [totalAtoms_nil]
  | cons c2 cs ih =>
    simp only [List.map_cons, totalAtoms_cons, List.length_append, List.length_cons, ih]
    have hmul : c.length * (cs.length + 1) = c.length * cs.length + c.length := Nat.mul_succ _ _
    omega

theorem totalAtoms_product (a b : CompiledDnf) :
    totalAtoms (a.flatMap fun c1 => b.map fun c2 => c1 ++ c2) =
      totalAtoms a * b.length + totalAtoms b * a.length := by
  induction a with
  | nil => simp [totalAtoms_nil]
  | cons c1 cs ih =>
    simp only [List.flatMap_cons, totalAtoms_append, totalAtoms_map_append,
      totalAtoms_cons, List.length_cons, ih]
    have h1 : (c1.length + totalAtoms cs) * b.length =
        c1.length * b.length + totalAtoms cs * b.length := Nat.add_mul _ _ _
    have h2 : totalAtoms b * (cs.length + 1) =
        totalAtoms b * cs.length + totalAtoms b := Nat.mul_succ _ _
    omega

theorem length_product (a b : CompiledDnf) :
    (a.flatMap fun c1 => b.map fun c2 => c1 ++ c2).length = a.length * b.length := by
  induction a with
  | nil => simp
  | cons c1 cs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    have h : (cs.length + 1) * b.length = cs.length * b.length + b.length := Nat.succ_mul _ _
    omega

theorem evalClause_append (o : AtomOracle) (σ : Valuation) (c1 c2 : ConditionClause) :
    evalClause o σ (c1 ++ c2) = (evalClause o σ c1 && evalClause o σ c2) := by
  unfold evalClause
  exact List.all_append

theorem evalDnf_nil (o : AtomOracle) (σ : Valuation) : evalDnf o σ [] = false := rfl

theorem evalDnf_cons (o : AtomOracle) (σ : Valuation) (c : ConditionClause) (cs : CompiledDnf) :
    evalDnf o σ (c :: cs) = (evalClause o σ c || evalDnf o σ cs) := by
  simp [evalDnf]

theorem evalDnf_append (o : AtomOracle) (σ : Valuation) (a b : CompiledDnf) :
    evalDnf o σ (a ++ b) = (evalDnf o σ a || evalDnf o σ b) := by
  unfold evalDnf
  exact List.any_append

theorem evalDnf_map_append (o : AtomOracle) (σ : Valuation) (c1 : ConditionClause) (b : CompiledDnf) :
    evalDnf o σ (b.map fun c2 => c1 ++ c2) = (evalClause o σ c1 && evalDnf o σ b) := by
  induction b with
  | nil => simp [evalDnf_nil]
  | cons c2 cs ih =>
    simp only [List.map_cons, evalDnf_cons, evalClause_append, ih]
    cases evalClause o σ c1 <;> cases evalClause o σ c2 <;> cases evalDnf o σ cs <;> rfl

theorem evalDnf_product (o : AtomOracle) (σ : Valuation) (a b : CompiledDnf) :
    evalDnf o σ (a.flatMap fun c1 => b.map fun c2 => c1 ++ c2) =
      (evalDnf o σ a && evalDnf o σ b) := by
  induction a with
  | nil => simp [evalDnf_nil]
  | cons c1 cs ih =>
    simp only [List.flatMap_cons, evalDnf_append, evalDnf_map_append, evalDnf_cons, ih]
    cases evalClause o σ c1 <;> cases evalDnf o σ cs <;> cases evalDnf o σ b <;> rfl

/-! ## 2. 64-bit Saturating Arithmetic Non-Overflow Lemmas -/

theorem uint64_ofNat_toNat_eq (n : Nat) (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp only [UInt64.toNat, UInt64.ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem satAdd64_toNat (a b : UInt64) :
    (satAdd64 a b).toNat = min USIZE_MAX (a.toNat + b.toNat) := by
  unfold satAdd64
  apply uint64_ofNat_toNat_eq
  have h1 : min USIZE_MAX (a.toNat + b.toNat) ≤ USIZE_MAX := Nat.min_le_left _ _
  have h2 : USIZE_MAX < 2 ^ 64 := by decide
  omega

theorem satMul64_toNat (a b : UInt64) :
    (satMul64 a b).toNat = min USIZE_MAX (a.toNat * b.toNat) := by
  unfold satMul64
  apply uint64_ofNat_toNat_eq
  have h1 : min USIZE_MAX (a.toNat * b.toNat) ≤ USIZE_MAX := Nat.min_le_left _ _
  have h2 : USIZE_MAX < 2 ^ 64 := by decide
  omega

theorem checkComplexity_ok_iff (c a : UInt64) :
    checkComplexity c a = .ok () ↔
      c.toNat ≤ MAX_COMPILED_CLAUSES ∧ a.toNat ≤ MAX_COMPILED_ATOMS := by
  unfold checkComplexity
  by_cases hc : c.toNat > MAX_COMPILED_CLAUSES
  · simp only [hc, decide_true, Bool.true_or, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    omega
  · by_cases ha : a.toNat > MAX_COMPILED_ATOMS
    · simp only [hc, ha, decide_false, decide_true, Bool.false_or, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      omega
    · simp only [hc, ha, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, true_iff]
      omega

theorem checkDisjoinComplexity_sound (c1 a1 c2 a2 : UInt64)
    (h : checkDisjoinComplexity c1 a1 c2 a2 = .ok ()) :
    c1.toNat + c2.toNat ≤ MAX_COMPILED_CLAUSES ∧
    a1.toNat + a2.toNat ≤ MAX_COMPILED_ATOMS := by
  unfold checkDisjoinComplexity at h
  rw [checkComplexity_ok_iff, satAdd64_toNat, satAdd64_toNat] at h
  obtain ⟨hc, ha⟩ := h
  have hmaxC : MAX_COMPILED_CLAUSES < USIZE_MAX := by decide
  have hmaxA : MAX_COMPILED_ATOMS < USIZE_MAX := by decide
  constructor <;> omega

theorem checkConjoinComplexity_sound (c1 a1 c2 a2 : UInt64)
    (h : checkConjoinComplexity c1 a1 c2 a2 = .ok ()) :
    c1.toNat * c2.toNat ≤ MAX_COMPILED_CLAUSES ∧
    a1.toNat * c2.toNat + a2.toNat * c1.toNat ≤ MAX_COMPILED_ATOMS := by
  unfold checkConjoinComplexity at h
  rw [checkComplexity_ok_iff, satMul64_toNat, satAdd64_toNat, satMul64_toNat, satMul64_toNat] at h
  obtain ⟨hc, ha⟩ := h
  have hmaxC : MAX_COMPILED_CLAUSES < USIZE_MAX := by decide
  have hmaxA : MAX_COMPILED_ATOMS < USIZE_MAX := by decide
  constructor <;> omega

/-! ## 3. Theorem 1 & Theorem 2: CEL AST vs. DNF Equivalence & Complexity Ceiling -/

theorem compileToDnf_invariants (e : CelExpr) (dnf : CompiledDnf)
    (h : compileToDnf e = .ok dnf) :
    (∀ o σ, evalDnf o σ dnf = evalAst o σ e) ∧
    1 ≤ dnf.length ∧
    dnf.length ≤ MAX_COMPILED_CLAUSES ∧
    totalAtoms dnf ≤ MAX_COMPILED_ATOMS := by
  induction e generalizing dnf with
  | atom a =>
    have hchk1 : checkComplexity 1 1 = .ok () := rfl
    simp only [compileToDnf, hchk1, bind, Except.bind] at h
    cases h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o σ
      simp [evalDnf, evalClause, evalAst]
    · simp
    · simp [MAX_COMPILED_CLAUSES]
    · simp [totalAtoms, MAX_COMPILED_ATOMS]
  | or l r ihl ihr =>
    simp only [compileToDnf, bind, Except.bind] at h
    cases hl : compileToDnf l with
    | error err => rw [hl] at h; cases h
    | ok dl =>
      rw [hl] at h
      cases hr : compileToDnf r with
      | error err => rw [hr] at h; cases h
      | ok dr =>
        rw [hr] at h
        obtain ⟨hevalL, hgeL, hleCL, hleAL⟩ := ihl dl hl
        obtain ⟨hevalR, hgeR, hleCR, hleAR⟩ := ihr dr hr
        unfold dnfDisjoin at h
        simp only [bind, Except.bind] at h
        cases hchk : checkDisjoinComplexity
            (UInt64.ofNat dl.length) (UInt64.ofNat (totalAtoms dl))
            (UInt64.ofNat dr.length) (UInt64.ofNat (totalAtoms dr)) with
        | error err => rw [hchk] at h; cases h
        | ok u =>
          rw [hchk] at h
          cases h
          have hbound := checkDisjoinComplexity_sound _ _ _ _ hchk
          have hszC : MAX_COMPILED_CLAUSES < 2 ^ 64 := by decide
          have hszA : MAX_COMPILED_ATOMS < 2 ^ 64 := by decide
          rw [uint64_ofNat_toNat_eq dl.length (by omega),
              uint64_ofNat_toNat_eq dr.length (by omega),
              uint64_ofNat_toNat_eq (totalAtoms dl) (by omega),
              uint64_ofNat_toNat_eq (totalAtoms dr) (by omega)] at hbound
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro o σ
            rw [evalDnf_append, hevalL o σ, hevalR o σ]
            rfl
          · simp only [List.length_append]; omega
          · simp only [List.length_append]; exact hbound.1
          · rw [totalAtoms_append]; exact hbound.2
  | and l r ihl ihr =>
    simp only [compileToDnf, bind, Except.bind] at h
    cases hl : compileToDnf l with
    | error err => rw [hl] at h; cases h
    | ok dl =>
      rw [hl] at h
      cases hr : compileToDnf r with
      | error err => rw [hr] at h; cases h
      | ok dr =>
        rw [hr] at h
        obtain ⟨hevalL, hgeL, hleCL, hleAL⟩ := ihl dl hl
        obtain ⟨hevalR, hgeR, hleCR, hleAR⟩ := ihr dr hr
        unfold dnfConjoin at h
        simp only [bind, Except.bind] at h
        cases hchk : checkConjoinComplexity
            (UInt64.ofNat dl.length) (UInt64.ofNat (totalAtoms dl))
            (UInt64.ofNat dr.length) (UInt64.ofNat (totalAtoms dr)) with
        | error err => rw [hchk] at h; cases h
        | ok u =>
          rw [hchk] at h
          cases h
          have hbound := checkConjoinComplexity_sound _ _ _ _ hchk
          have hszC : MAX_COMPILED_CLAUSES < 2 ^ 64 := by decide
          have hszA : MAX_COMPILED_ATOMS < 2 ^ 64 := by decide
          rw [uint64_ofNat_toNat_eq dl.length (by omega),
              uint64_ofNat_toNat_eq dr.length (by omega),
              uint64_ofNat_toNat_eq (totalAtoms dl) (by omega),
              uint64_ofNat_toNat_eq (totalAtoms dr) (by omega)] at hbound
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro o σ
            rw [evalDnf_product, hevalL o σ, hevalR o σ]
            rfl
          · rw [length_product]
            exact Nat.mul_pos hgeL hgeR
          · rw [length_product]; exact hbound.1
          · rw [totalAtoms_product]; exact hbound.2

/-- **Top-Level Theorem 1 (`Spec_CelDnfSemanticEquivalence`)**. -/
theorem theorem1_cel_dnf_semantic_equivalence : Spec_CelDnfSemanticEquivalence := by
  intro o σ e dnf h
  obtain ⟨heval, hge, _, _⟩ := compileToDnf_invariants e dnf h
  exact ⟨heval o σ, hge⟩

/-- **Top-Level Theorem 2 (`Spec_ComplexityCeilingSoundness`)**. -/
theorem theorem2_complexity_ceiling_soundness : Spec_ComplexityCeilingSoundness := by
  refine ⟨?_, checkConjoinComplexity_sound, checkDisjoinComplexity_sound⟩
  intro e dnf h
  obtain ⟨_, hge, hleC, hleA⟩ := compileToDnf_invariants e dnf h
  exact ⟨hge, hleC, hleA⟩

/-- Concrete exponential blowup witness: `11` conjoined 2-way disjunctions
    (`2^11 = 2048 > 1024` clauses) are rejected by `compileToDnf`. -/
def blowupBase : CelExpr :=
  .or (.atom (.comparison "http.path" .eq "a")) (.atom (.comparison "http.path" .eq "b"))

def blowupExpr : Nat → CelExpr
  | 0 => blowupBase
  | n + 1 => .and (blowupExpr n) blowupBase

theorem blowupExpr_succ (n : Nat) :
    blowupExpr (n + 1) = .and (blowupExpr n) blowupBase := rfl

theorem compileToDnf_and (l r : CelExpr) :
    compileToDnf (.and l r) = (do
      let dl ← compileToDnf l
      let dr ← compileToDnf r
      dnfConjoin dl dr) := rfl

theorem blowupBase_ok :
    compileToDnf blowupBase =
      .ok [[.comparison "http.path" .eq "a"], [.comparison "http.path" .eq "b"]] := by
  simp only [blowupBase, compileToDnf, dnfDisjoin, checkDisjoinComplexity, checkComplexity,
    satAdd64, totalAtoms, bind, Except.bind]
  rfl

/-- Algebraic proof of exact exponential clause/atom growth for `blowupExpr n`
    up to the `1024`-clause ceiling (`n ≤ 9`, `2^10 = 1024`, `10 * 1024 = 10240`). -/
theorem blowupExpr_ok :
    ∀ n : Nat, n ≤ 9 →
      ∃ dnf, compileToDnf (blowupExpr n) = .ok dnf ∧
        dnf.length = 2 ^ (n + 1) ∧
        totalAtoms dnf = (n + 1) * 2 ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨[[.comparison "http.path" .eq "a"], [.comparison "http.path" .eq "b"]],
      blowupBase_ok, rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨dk, hdk, hlenK, hatomK⟩ := ih (by omega)
    have hpow : 2 ^ (k + 1) ≤ 512 := by
      have h1 : k + 1 ≤ 9 := by omega
      have h2 : 2 ^ (k + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by omega) h1
      omega
    have hchk :
        checkConjoinComplexity
          (UInt64.ofNat dk.length) (UInt64.ofNat (totalAtoms dk))
          (UInt64.ofNat 2) (UInt64.ofNat 2) = .ok () := by
      rw [hlenK, hatomK]
      unfold checkConjoinComplexity
      rw [checkComplexity_ok_iff, satMul64_toNat, satAdd64_toNat, satMul64_toNat, satMul64_toNat]
      have hsz1 : 2 ^ (k + 1) < 2 ^ 64 := by omega
      have hsz2 : (k + 1) * 2 ^ (k + 1) < 2 ^ 64 := by
        have : (k + 1) * 2 ^ (k + 1) ≤ 9 * 512 := Nat.mul_le_mul (by omega) hpow
        omega
      rw [uint64_ofNat_toNat_eq (2 ^ (k + 1)) hsz1,
          uint64_ofNat_toNat_eq ((k + 1) * 2 ^ (k + 1)) hsz2,
          uint64_ofNat_toNat_eq 2 (by decide)]
      have hboundA : (k + 1) * 2 ^ (k + 1) * 2 + 2 * 2 ^ (k + 1) ≤ MAX_COMPILED_ATOMS := by
        have h1 : (k + 1) * 2 ^ (k + 1) * 2 = (k + 1) * (2 ^ (k + 1) * 2) := Nat.mul_assoc _ _ _
        have h2 : 2 * 2 ^ (k + 1) = 1 * (2 ^ (k + 1) * 2) := by omega
        have h3 : (k + 1) * (2 ^ (k + 1) * 2) + 1 * (2 ^ (k + 1) * 2) =
            (k + 2) * (2 ^ (k + 1) * 2) := (Nat.add_mul (k + 1) 1 (2 ^ (k + 1) * 2)).symm
        have hle : (k + 2) * (2 ^ (k + 1) * 2) ≤ 10 * 1024 :=
          Nat.mul_le_mul (by omega) (by omega)
        unfold MAX_COMPILED_ATOMS
        omega
      unfold MAX_COMPILED_CLAUSES USIZE_MAX at *
      omega
    refine ⟨dk.flatMap fun c1 =>
        [[.comparison "http.path" .eq "a"], [.comparison "http.path" .eq "b"]].map fun c2 => c1 ++ c2,
      ?_, ?_, ?_⟩
    · rw [blowupExpr_succ, compileToDnf_and, hdk, blowupBase_ok]
      simp only [bind, Except.bind, dnfConjoin]
      have hlen2 : ([[ConditionAtom.comparison "http.path" .eq "a"], [.comparison "http.path" .eq "b"]]).length = 2 := rfl
      have hatom2 : totalAtoms [[ConditionAtom.comparison "http.path" .eq "a"], [.comparison "http.path" .eq "b"]] = 2 := rfl
      rw [hlen2, hatom2, hchk]
    · rw [length_product, hlenK]
      simp [Nat.pow_succ]
    · rw [totalAtoms_product, hlenK, hatomK]
      have hlen2 : ([[ConditionAtom.comparison "http.path" .eq "a"], [.comparison "http.path" .eq "b"]]).length = 2 := rfl
      have hatom2 : totalAtoms [[ConditionAtom.comparison "http.path" .eq "a"], [.comparison "http.path" .eq "b"]] = 2 := rfl
      rw [hlen2, hatom2]
      have hpowS : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
      rw [hpowS]
      have hassoc : (k + 1) * 2 ^ (k + 1) * 2 = (k + 1) * (2 ^ (k + 1) * 2) := Nat.mul_assoc _ _ _
      have hmul : (k + 1 + 1) * (2 ^ (k + 1) * 2) = (k + 1) * (2 ^ (k + 1) * 2) + 1 * (2 ^ (k + 1) * 2) :=
        Nat.add_mul (k + 1) 1 (2 ^ (k + 1) * 2)
      omega

theorem blowup_10_clauses_accepted :
    ∃ dnf, compileToDnf (blowupExpr 9) = .ok dnf ∧
      dnf.length = 1024 ∧ totalAtoms dnf = 10240 :=
  blowupExpr_ok 9 (by omega)

theorem blowup_11_clauses_rejected :
    compileToDnf (blowupExpr 10) =
      .error "policy condition is too complex after expanding grouped alternatives" := by
  obtain ⟨d9, hd9, hlen9, hatom9⟩ := blowup_10_clauses_accepted
  rw [blowupExpr_succ 9, compileToDnf_and, hd9, blowupBase_ok]
  simp only [bind, Except.bind, dnfConjoin]
  have hlen2 : ([[ConditionAtom.comparison "http.path" .eq "a"], [.comparison "http.path" .eq "b"]]).length = 2 := rfl
  have hatom2 : totalAtoms [[ConditionAtom.comparison "http.path" .eq "a"], [.comparison "http.path" .eq "b"]] = 2 := rfl
  rw [hlen9, hatom9, hlen2, hatom2]
  rfl

/-! ## 4. Scanner & Precedence Soundness (Protects Against Mutants M1 & M3) -/

/-- `||` binds strictly looser than `&&` in `parseExprFuel` (kills Mutant `M1`). -/
theorem parse_precedence_and_tighter_than_or :
    let dummyAtom := fun s => Except.ok (ConditionAtom.has s)
    parseExprFuel dummyAtom 10 "a || b && c" =
      .ok (.or (.atom (.has "a")) (.and (.atom (.has "b")) (.atom (.has "c")))) := rfl

/-- Escaped quotes inside string literals never leak operators to top level (kills Mutant `M3`). -/
theorem splitTopLevel_respects_escaped_quotes :
    splitTopLevel "http.path == \"say \\\" || \\\"\"" "||" =
      .ok ["http.path == \"say \\\" || \\\"\""] ∧
    splitTopLevel "http.path == 'it\\'s && ok'" "&&" =
      .ok ["http.path == 'it\\'s && ok'"] ∧
    splitTopLevel "http.path == \"a\\\\\" || http.method == \"GET\"" "||" =
      .ok ["http.path == \"a\\\\\"", "http.method == \"GET\""] :=
  ⟨rfl, rfl, rfl⟩

/-! ## 5. Theorem 3: Sigma Negation Soundness, Live Bug B1a, B1b, & Verified Fix -/

theorem foldExpr_cons_ne_none (f : CelExpr → CelExpr → CelExpr) (x : CelExpr) (xs : List CelExpr) :
    foldExpr f (x :: xs) ≠ none := by
  cases xs with
  | nil => simp [foldExpr]
  | cons y ys =>
    simp only [foldExpr]
    cases foldExpr f (y :: ys) <;> simp

/-- Helper lemma: evaluating `foldExpr .or`. -/
theorem evalAst_foldExpr_or (o : AtomOracle) (σ : Valuation) (es : List CelExpr) (e : CelExpr)
    (h : foldExpr CelExpr.or es = some e) :
    evalAst o σ e = es.any (evalAst o σ) := by
  induction es generalizing e with
  | nil => simp [foldExpr] at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [foldExpr] at h
      subst h
      simp
    | cons y ys =>
      simp only [foldExpr] at h
      cases hrec : foldExpr CelExpr.or (y :: ys) with
      | none => exact absurd hrec (foldExpr_cons_ne_none CelExpr.or y ys)
      | some rest =>
        rw [hrec] at h
        cases h
        simp only [evalAst, List.any_cons]
        rw [ih rest hrec]
        rfl

/-- Helper lemma: evaluating `foldExpr .and`. -/
theorem evalAst_foldExpr_and (o : AtomOracle) (σ : Valuation) (es : List CelExpr) (e : CelExpr)
    (h : foldExpr CelExpr.and es = some e) :
    evalAst o σ e = es.all (evalAst o σ) := by
  induction es generalizing e with
  | nil => simp [foldExpr] at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [foldExpr] at h
      subst h
      simp
    | cons y ys =>
      simp only [foldExpr] at h
      cases hrec : foldExpr CelExpr.and (y :: ys) with
      | none => exact absurd hrec (foldExpr_cons_ne_none CelExpr.and y ys)
      | some rest =>
        rw [hrec] at h
        cases h
        simp only [evalAst, List.all_cons]
        rw [ih rest hrec]
        rfl

/-- Positive field compilation matches exact Sigma field semantics. -/
theorem evalAst_compileSigmaFieldPos (o : AtomOracle) (σ : Valuation)
    (fr : SigmaFieldRule) (e : CelExpr)
    (h : compileSigmaFieldPos fr = some e) :
    evalAst o σ e = evalSigmaField σ fr := by
  unfold compileSigmaFieldPos at h
  rw [evalAst_foldExpr_or o σ _ e h, List.any_map]
  unfold evalSigmaField
  cases hval : (σ fr.field).bind PolicyValue.asString with
  | none =>
    induction fr.values with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.any_cons, Function.comp_apply, evalAst, evalAtom, hval, Bool.false_or]
      exact ih
  | some actual =>
    induction fr.values with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.any_cons, Function.comp_apply, evalAst, evalAtom, hval]
      rw [ih]

theorem mapM_all_pos (o : AtomOracle) (σ : Valuation)
    (sel : SigmaSelection) (exprs : List CelExpr)
    (hmap : sel.mapM compileSigmaFieldPos = some exprs) :
    exprs.all (evalAst o σ) = sel.all (evalSigmaField σ) := by
  induction sel generalizing exprs with
  | nil =>
    simp at hmap
    subst hmap
    rfl
  | cons fr frs ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hmap
    cases hfr : compileSigmaFieldPos fr with
    | none => rw [hfr] at hmap; cases hmap
    | some fe =>
      rw [hfr] at hmap
      cases hrest : frs.mapM compileSigmaFieldPos with
      | none => rw [hrest] at hmap; cases hmap
      | some rest =>
        rw [hrest] at hmap
        cases hmap
        simp only [List.all_cons]
        rw [evalAst_compileSigmaFieldPos o σ fr fe hfr, ih rest hrest]

/-- Positive selection compilation matches exact Sigma selection semantics. -/
theorem evalAst_compileSigmaSelectionPos (o : AtomOracle) (σ : Valuation)
    (sel : SigmaSelection) (e : CelExpr)
    (h : compileSigmaSelectionPos sel = some e) :
    evalAst o σ e = evalSigmaSelection σ sel := by
  unfold compileSigmaSelectionPos at h
  cases hmap : sel.mapM compileSigmaFieldPos with
  | none => rw [hmap] at h; cases h
  | some exprs =>
    rw [hmap] at h
    rw [evalAst_foldExpr_and o σ exprs e h]
    exact mapM_all_pos o σ sel exprs hmap

/-- Fixed negated field compilation (`!(f == v1) && ...`) equals `!evalSigmaField`
    for EVERY `Valuation` (`none`, `some .present`, `some (.str _)`, `some (.bool _)`). -/
theorem evalAst_compileSigmaFieldNegFixed (o : AtomOracle) (σ : Valuation)
    (fr : SigmaFieldRule) (e : CelExpr)
    (h : compileSigmaFieldNegFixed fr = some e) :
    evalAst o σ e = !(evalSigmaField σ fr) := by
  unfold compileSigmaFieldNegFixed at h
  rw [evalAst_foldExpr_and o σ _ e h, List.all_map]
  unfold evalSigmaField
  cases hval : (σ fr.field).bind PolicyValue.asString with
  | none =>
    induction fr.values with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.all_cons, Function.comp_apply, evalAst, evalAtom, hval,
        Bool.not_false, Bool.true_and]
      exact ih
  | some actual =>
    induction fr.values with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.all_cons, List.any_cons, Function.comp_apply, evalAst, evalAtom, hval,
        Bool.not_or]
      rw [ih]

theorem mapM_any_negFixed (o : AtomOracle) (σ : Valuation)
    (sel : SigmaSelection) (exprs : List CelExpr)
    (hmap : sel.mapM compileSigmaFieldNegFixed = some exprs) :
    exprs.any (evalAst o σ) = !(sel.all (evalSigmaField σ)) := by
  induction sel generalizing exprs with
  | nil =>
    simp at hmap
    subst hmap
    rfl
  | cons fr frs ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hmap
    cases hfr : compileSigmaFieldNegFixed fr with
    | none => rw [hfr] at hmap; cases hmap
    | some fe =>
      rw [hfr] at hmap
      cases hrest : frs.mapM compileSigmaFieldNegFixed with
      | none => rw [hrest] at hmap; cases hmap
      | some rest =>
        rw [hrest] at hmap
        cases hmap
        simp only [List.any_cons, List.all_cons, Bool.not_and]
        rw [evalAst_compileSigmaFieldNegFixed o σ fr fe hfr, ih rest hrest]

/-- Fixed negated selection compilation equals `!evalSigmaSelection` universally. -/
theorem evalAst_compileSigmaSelectionNegFixed (o : AtomOracle) (σ : Valuation)
    (sel : SigmaSelection) (e : CelExpr)
    (h : compileSigmaSelectionNegFixed sel = some e) :
    evalAst o σ e = !(evalSigmaSelection σ sel) := by
  unfold compileSigmaSelectionNegFixed at h
  cases hmap : sel.mapM compileSigmaFieldNegFixed with
  | none => rw [hmap] at h; cases h
  | some exprs =>
    rw [hmap] at h
    rw [evalAst_foldExpr_or o σ exprs e h]
    exact mapM_any_negFixed o σ sel exprs hmap

/-- Fixed full Sigma condition compiler soundness (AST level). -/
theorem evalAst_compileSigmaCondFixed (o : AtomOracle) (σ : Valuation)
    (cond : SigmaCond) (e : CelExpr)
    (h : compileSigmaCondFixed cond = some e) :
    evalAst o σ e = evalSigmaCond σ cond := by
  induction cond generalizing e with
  | sel s =>
    exact evalAst_compileSigmaSelectionPos o σ s e h
  | notSel s =>
    exact evalAst_compileSigmaSelectionNegFixed o σ s e h
  | and l r ihl ihr =>
    simp only [compileSigmaCondFixed, bind, Option.bind] at h
    cases hl : compileSigmaCondFixed l with
    | none => rw [hl] at h; cases h
    | some el =>
      rw [hl] at h
      cases hr : compileSigmaCondFixed r with
      | none => rw [hr] at h; cases h
      | some er =>
        rw [hr] at h
        cases h
        simp only [evalAst, evalSigmaCond]
        rw [ihl el hl, ihr er hr]
  | or l r ihl ihr =>
    simp only [compileSigmaCondFixed, bind, Option.bind] at h
    cases hl : compileSigmaCondFixed l with
    | none => rw [hl] at h; cases h
    | some el =>
      rw [hl] at h
      cases hr : compileSigmaCondFixed r with
      | none => rw [hr] at h; cases h
      | some er =>
        rw [hr] at h
        cases h
        simp only [evalAst, evalSigmaCond]
        rw [ihl el hl, ihr er hr]

/-- **Theorem 3a (Live Bug B1a Refutation)**: Current `sigma.rs` (`f != "v"`) is
    unsound when `σ("http.method") = none` (missing field). -/
theorem theorem3a_sigma_buggy_refuted_missing_field :
    ¬ ∀ (oracle : AtomOracle) (σ : Valuation) (sel : SigmaSelection) (e : CelExpr),
        compileSigmaSelectionNegBuggy sel = some e →
          evalAst oracle σ e = !(evalSigmaSelection σ sel) := by
  intro h
  let oracle : AtomOracle := ⟨fun _ _ => false, fun _ => false⟩
  let σ : Valuation := fun f => if f == "tcp.port" then some (.str "443") else none
  let sel : SigmaSelection := [{ field := "http.method", values := ["GET"] }]
  have hcomp : compileSigmaSelectionNegBuggy sel =
      some (.atom (.comparison "http.method" .notEq "GET")) := rfl
  have heq := h oracle σ sel (.atom (.comparison "http.method" .notEq "GET")) hcomp
  have hfalse : evalAst oracle σ (.atom (.comparison "http.method" .notEq "GET")) = false := rfl
  have hsel : evalSigmaSelection σ sel = false := rfl
  rw [hfalse, hsel] at heq
  cases heq

/-- **Theorem 3b (Monotone Impossibility in Current `condition.rs`)**: Every
    expression built from unmodified `condition.rs` atoms evaluates to `false`
    on the all-missing valuation `fun _ => none`. Proves B1 CANNOT be fixed in
    `sigma.rs` alone without extending `condition.rs` with negation. -/
theorem theorem3b_sigma_monotone_impossibility (oracle : AtomOracle) (e : CelExpr)
    (hcur : e.isCurrentConditionRs = true) :
    evalAst oracle (fun _ => none) e = false := by
  induction e with
  | atom a =>
    cases a with
    | has f => rfl
    | stringMethod f m => rfl
    | containsPii f => rfl
    | comparison f op v => rfl
    | notAtom inner => simp [CelExpr.isCurrentConditionRs, ConditionAtom.isCurrentConditionRs] at hcur
  | and l r ihl ihr =>
    simp only [CelExpr.isCurrentConditionRs, Bool.and_eq_true] at hcur
    simp [evalAst, ihl hcur.1, ihr hcur.2]
  | or l r ihl ihr =>
    simp only [CelExpr.isCurrentConditionRs, Bool.and_eq_true] at hcur
    simp [evalAst, ihl hcur.1, ihr hcur.2]

/-- **Theorem 3c (Live Bug B1b Discovery)**: Even the naive `(!has(f) || f != "v")`
    repair STILL fails when `σ(f) = some .present` (JSON `null`, array, or object),
    where `has(f) = true` while `as_string() = none`! -/
theorem theorem3c_sigma_nothas_refuted_present_null :
    ¬ ∀ (oracle : AtomOracle) (σ : Valuation) (sel : SigmaSelection) (e : CelExpr),
        compileSigmaSelectionNegNotHas sel = some e →
          evalAst oracle σ e = !(evalSigmaSelection σ sel) := by
  intro h
  let oracle : AtomOracle := ⟨fun _ _ => false, fun _ => false⟩
  let σ : Valuation := fun f =>
    if f == "http.method" then some .present else none
  let sel : SigmaSelection := [{ field := "http.method", values := ["GET"] }]
  have hcomp : compileSigmaSelectionNegNotHas sel =
      some (.or (.atom (.notAtom (.has "http.method")))
                (.atom (.comparison "http.method" .notEq "GET"))) := rfl
  have heq := h oracle σ sel _ hcomp
  have hfalse : evalAst oracle σ
      (.or (.atom (.notAtom (.has "http.method")))
           (.atom (.comparison "http.method" .notEq "GET"))) = false := rfl
  have hsel : evalSigmaSelection σ sel = false := rfl
  rw [hfalse, hsel] at heq
  cases heq

/-- **Theorem 3d (End-to-End Repaired Sigma Soundness)** and **Top-Level Theorem 3**. -/
theorem theorem3_sigma_negation_soundness : Spec_SigmaNegationSoundness := by
  refine ⟨theorem3a_sigma_buggy_refuted_missing_field,
          theorem3b_sigma_monotone_impossibility,
          theorem3c_sigma_nothas_refuted_present_null,
          ?_⟩
  intro o σ cond e hcomp
  have hast := evalAst_compileSigmaCondFixed o σ cond e hcomp
  refine ⟨hast, ?_⟩
  intro dnf hdnf
  rw [(theorem1_cel_dnf_semantic_equivalence o σ e dnf hdnf).1, hast]

end Capsem.CelDnfSigma
