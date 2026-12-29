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

import AeneasCelDnfSigma.Spec

/-!
# Machine-Checked Proofs Over Aeneas-Extracted `CelDnfSigmaCore.lean`

Zero `sorry`, zero `admit`, zero external Rust/Aeneas axioms.
-/

open Aeneas Aeneas.Std Result
open cel_dnf_sigma_core

namespace Capsem.AeneasCelDnfSigma

/-! ## 1. Complexity Ceiling & Saturating Arithmetic Non-Overflow Proofs -/

private theorem saturating_add_usize_val (a b : Std.Usize) :
    (core.num.Usize.saturating_add a b).val = min Usize.max (a.val + b.val) := by
  have hmax_eq : UScalar.max UScalarTy.Usize = Usize.max := by
    simp [UScalar.max, Usize.max, Usize.numBits, UScalarTy.numBits]
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat, hmax_eq]
  have hlt : min Usize.max (a.bv.toNat + b.bv.toNat) < 2 ^ UScalarTy.Usize.numBits := by
    have h1 : min Usize.max (a.bv.toNat + b.bv.toNat) ≤ Usize.max := Nat.min_le_left _ _
    have h2 : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
      simp [Usize.max, Usize.numBits, UScalarTy.numBits]
    have h3 : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
    omega
  exact Nat.mod_eq_of_lt hlt

@[step]
theorem saturating_mul_usize_spec (a b : Std.Usize) :
    saturating_mul_usize a b ⦃ r => r.val = min Usize.max (a.val * b.val) ⦄ := by
  unfold saturating_mul_usize
  split
  · rename_i ha
    subst ha
    simp
  · rename_i ha
    have ha_pos : 0 < a.val := by scalar_tac
    step as ⟨q, hq⟩
    split
    · rename_i hgt
      simp
      have hbq : q.val < b.val := by scalar_tac
      have hmul_gt : Usize.max < a.val * b.val := by
        have h1 : Usize.max / a.val + 1 ≤ b.val := by omega
        have h2 : a.val * (Usize.max / a.val + 1) ≤ a.val * b.val := Nat.mul_le_mul_left _ h1
        have hdiv_mod : Usize.max = a.val * (Usize.max / a.val) + Usize.max % a.val :=
          (Nat.div_add_mod Usize.max a.val).symm
        have hmod_lt : Usize.max % a.val < a.val := Nat.mod_lt _ ha_pos
        have h3 : a.val * (Usize.max / a.val + 1) = a.val * (Usize.max / a.val) + a.val :=
          Nat.mul_succ _ _
        omega
      have hmax_val : core.num.Usize.MAX.val = Usize.max := by scalar_tac
      omega
    · rename_i hle
      have hbq : b.val ≤ q.val := by scalar_tac
      have hmul_le : a.val * b.val ≤ Usize.max := by
        have h1 : a.val * b.val ≤ a.val * (Usize.max / a.val) := Nat.mul_le_mul_left _ (by omega)
        have h2 : a.val * (Usize.max / a.val) ≤ Usize.max := Nat.mul_div_le Usize.max a.val
        omega
      step as ⟨p, hp⟩
      omega

@[step]
theorem check_complexity_spec (c a : Std.Usize) :
    check_complexity c a ⦃ res =>
      res = .Ok () ↔ c.val ≤ 1024 ∧ a.val ≤ 16384 ⦄ := by
  unfold check_complexity
  have hmc : MAX_COMPILED_CLAUSES.val = 1024 := by
    unfold MAX_COMPILED_CLAUSES; scalar_tac
  have hma : MAX_COMPILED_ATOMS.val = 16384 := by
    unfold MAX_COMPILED_ATOMS; scalar_tac
  split
  · rename_i hc
    simp
    intro h; scalar_tac
  · rename_i hnc
    split
    · rename_i ha
      simp
      intro h; scalar_tac
    · rename_i hna
      simp
      constructor <;> scalar_tac

theorem check_disjoin_complexity_spec (lhs rhs : DnfCounts) :
    check_disjoin_complexity lhs rhs ⦃ res =>
      match res with
      | .Ok out =>
        lhs.clauses.val + rhs.clauses.val ≤ 1024 ∧
        lhs.atoms.val + rhs.atoms.val ≤ 16384 ∧
        out.clauses.val = lhs.clauses.val + rhs.clauses.val ∧
        out.atoms.val = lhs.atoms.val + rhs.atoms.val
      | .Err _ =>
        lhs.clauses.val + rhs.clauses.val > 1024 ∨
        lhs.atoms.val + rhs.atoms.val > 16384 ⦄ := by
  unfold check_disjoin_complexity
  simp only [lift]
  set nc := core.num.Usize.saturating_add lhs.clauses rhs.clauses
  set na := core.num.Usize.saturating_add lhs.atoms rhs.atoms
  have hnc : nc.val = min Usize.max (lhs.clauses.val + rhs.clauses.val) :=
    saturating_add_usize_val lhs.clauses rhs.clauses
  have hna : na.val = min Usize.max (lhs.atoms.val + rhs.atoms.val) :=
    saturating_add_usize_val lhs.atoms rhs.atoms
  have hmax : 16384 < Usize.max := by scalar_tac
  step as ⟨r, hr⟩
  cases r with
  | Ok u =>
    have hle := hr.mp rfl
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    omega
  | Err e =>
    have hgt : ¬ (nc.val ≤ 1024 ∧ na.val ≤ 16384) := fun h => by
      have := hr.mpr h
      cases this
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    omega

theorem check_conjoin_complexity_spec (lhs rhs : DnfCounts) :
    check_conjoin_complexity lhs rhs ⦃ res =>
      match res with
      | .Ok out =>
        lhs.clauses.val * rhs.clauses.val ≤ 1024 ∧
        lhs.atoms.val * rhs.clauses.val + rhs.atoms.val * lhs.clauses.val ≤ 16384 ∧
        out.clauses.val = lhs.clauses.val * rhs.clauses.val ∧
        out.atoms.val = lhs.atoms.val * rhs.clauses.val + rhs.atoms.val * lhs.clauses.val
      | .Err _ =>
        lhs.clauses.val * rhs.clauses.val > 1024 ∨
        lhs.atoms.val * rhs.clauses.val + rhs.atoms.val * lhs.clauses.val > 16384 ⦄ := by
  unfold check_conjoin_complexity
  have hmax : 16384 < Usize.max := by scalar_tac
  step as ⟨nc, hnc⟩
  step as ⟨lt, hlt⟩
  step as ⟨rt, hrt⟩
  simp only [lift]
  set na := core.num.Usize.saturating_add lt rt
  have hna : na.val = min Usize.max (lt.val + rt.val) := saturating_add_usize_val lt rt
  step as ⟨r, hr⟩
  cases r with
  | Ok u =>
    have hle := hr.mp rfl
    simp [core.result.Result.Insts.CoreOpsTry.branch]
    omega
  | Err e =>
    have hgt : ¬ (nc.val ≤ 1024 ∧ na.val ≤ 16384) := fun h => by
      have := hr.mpr h
      cases this
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    omega

theorem theorem1_aeneas_complexity_ceiling : Spec_Aeneas_ComplexityCeiling :=
  ⟨saturating_mul_usize_spec,
   check_complexity_spec,
   check_disjoin_complexity_spec,
   check_conjoin_complexity_spec⟩

/-! ## 2. Total Evaluation & DNF 2×2 Distribution Equivalence -/

private def lookupModel (vals : Slice PolicyVal) (field : Std.Usize) : PolicyVal :=
  if h : field.val < vals.val.length then
    vals.val[field.val]'h
  else
    PolicyVal.Absent

@[step]
theorem lookup_field_spec (vals : Slice PolicyVal) (field : Std.Usize) :
    lookup_field vals field ⦃ pv => pv = lookupModel vals field ⦄ := by
  unfold lookup_field lookupModel
  dsimp only
  split
  · rename_i hlt
    have hlt' : field.val < vals.val.length := by scalar_tac
    step as ⟨pv, hpv⟩
    simp [hlt', hpv]
  · rename_i hge
    have hge' : ¬ (field.val < vals.val.length) := by scalar_tac
    simp [hge']

private def evalAtomModel (atom : CoreAtom) (vals : Slice PolicyVal) : Bool :=
  match atom with
  | CoreAtom.Has field =>
    match lookupModel vals field with
    | PolicyVal.Absent => false
    | PolicyVal.Present | PolicyVal.StrId _ => true
  | CoreAtom.NotHas field =>
    match lookupModel vals field with
    | PolicyVal.Absent => true
    | PolicyVal.Present | PolicyVal.StrId _ => false
  | CoreAtom.Eq field expected =>
    match lookupModel vals field with
    | PolicyVal.StrId actual => decide (actual = expected)
    | PolicyVal.Absent | PolicyVal.Present => false
  | CoreAtom.NotEq field expected =>
    match lookupModel vals field with
    | PolicyVal.StrId actual => actual != expected
    | PolicyVal.Absent | PolicyVal.Present => false
  | CoreAtom.NotEqExact field expected =>
    match lookupModel vals field with
    | PolicyVal.StrId actual => actual != expected
    | PolicyVal.Absent | PolicyVal.Present => true

@[step]
theorem eval_atom_spec (atom : CoreAtom) (vals : Slice PolicyVal) :
    eval_atom atom vals ⦃ b => b = evalAtomModel atom vals ⦄ := by
  cases atom with
  | Has f =>
    unfold eval_atom evalAtomModel
    step as ⟨pv, hpv⟩
    subst hpv
    cases lookupModel vals f <;> simp [PolicyVal.is_present]
  | NotHas f =>
    unfold eval_atom evalAtomModel
    step as ⟨pv, hpv⟩
    subst hpv
    cases lookupModel vals f <;> simp [PolicyVal.is_present]
  | Eq f v =>
    unfold eval_atom evalAtomModel
    step as ⟨pv, hpv⟩
    subst hpv
    cases lookupModel vals f <;> simp [PolicyVal.as_str_id]
  | NotEq f v =>
    unfold eval_atom evalAtomModel
    step as ⟨pv, hpv⟩
    subst hpv
    cases lookupModel vals f <;> simp [PolicyVal.as_str_id]
  | NotEqExact f v =>
    unfold eval_atom evalAtomModel
    step as ⟨pv, hpv⟩
    subst hpv
    cases lookupModel vals f <;> simp [PolicyVal.as_str_id]

@[step]
theorem eval_dnf_2x2_product_spec (a0 a1 b0 b1 : CoreAtom) (vals : Slice PolicyVal) :
    eval_dnf_2x2_product a0 a1 b0 b1 vals ⦃ b =>
      b = ((evalAtomModel a0 vals || evalAtomModel a1 vals) &&
           (evalAtomModel b0 vals || evalAtomModel b1 vals)) ⦄ := by
  unfold eval_dnf_2x2_product
  step as ⟨va0, ha0⟩
  cases va0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨va1, ha1⟩
    cases va1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp [← ha0, ← ha1]
    · simp only [↓reduceIte]
      step as ⟨vb0, hb0⟩
      step as ⟨vb1, hb1⟩
      cases vb0 <;> cases vb1 <;> simp [← ha0, ← ha1, ← hb0, ← hb1]
  · simp only [↓reduceIte]
    step as ⟨vb0, hb0⟩
    step as ⟨vb1, hb1⟩
    step as ⟨va1, ha1⟩
    cases va1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases vb0 <;> cases vb1 <;> simp [← ha0, ← ha1, ← hb0, ← hb1]
    · simp only [↓reduceIte]
      step as ⟨vb0', hb0'⟩
      step as ⟨vb1', hb1'⟩
      cases vb0 <;> cases vb1 <;> simp_all

@[step]
theorem eval_ast_2x2_conj_of_disj_spec (a0 a1 b0 b1 : CoreAtom) (vals : Slice PolicyVal) :
    eval_ast_2x2_conj_of_disj a0 a1 b0 b1 vals ⦃ b =>
      b = ((evalAtomModel a0 vals || evalAtomModel a1 vals) &&
           (evalAtomModel b0 vals || evalAtomModel b1 vals)) ⦄ := by
  unfold eval_ast_2x2_conj_of_disj
  step as ⟨va0, ha0⟩
  cases va0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨va1, ha1⟩
    cases va1
    · simp [← ha0, ← ha1]
    · simp only [↓reduceIte]
      step as ⟨vb0, hb0⟩
      cases vb0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨vb1, hb1⟩
        simp [← ha0, ← ha1, ← hb0, ← hb1]
      · simp [← ha0, ← ha1, ← hb0]
  · simp only [↓reduceIte]
    step as ⟨vb0, hb0⟩
    cases vb0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step as ⟨vb1, hb1⟩
      simp [← ha0, ← hb0, ← hb1]
    · simp [← ha0, ← hb0]

theorem theorem2_aeneas_dnf_distribution : Spec_Aeneas_DnfDistribution := by
  intro a0 a1 b0 b1 vals
  step as ⟨b, hb⟩
  step as ⟨b', hb'⟩
  rw [hb, hb']

/-! ## 3. Sigma Negation Soundness & B1a/B1b Refutations Over Aeneas Output -/

private def sigmaFieldModel (field : Std.Usize) (v0 v1 : Std.U32) (vals : Slice PolicyVal) : Bool :=
  match lookupModel vals field with
  | PolicyVal.StrId actual => decide (actual = v0) || decide (actual = v1)
  | PolicyVal.Absent | PolicyVal.Present => false

@[step]
theorem sigma_eval_field_pair_spec (field : Std.Usize) (v0 v1 : Std.U32) (vals : Slice PolicyVal) :
    sigma_eval_field_pair field v0 v1 vals ⦃ b => b = sigmaFieldModel field v0 v1 vals ⦄ := by
  unfold sigma_eval_field_pair sigmaFieldModel
  step as ⟨pv, hpv⟩
  subst hpv
  cases lookupModel vals field with
  | Absent => simp [PolicyVal.as_str_id]
  | Present => simp [PolicyVal.as_str_id]
  | StrId actual =>
    simp only [PolicyVal.as_str_id]
    by_cases h0 : actual = v0 <;> simp [h0]

@[step]
theorem sigma_eval_neg_fixed_pair_spec (field : Std.Usize) (v0 v1 : Std.U32) (vals : Slice PolicyVal) :
    sigma_eval_neg_fixed_pair field v0 v1 vals ⦃ bn => bn = !(sigmaFieldModel field v0 v1 vals) ⦄ := by
  unfold sigma_eval_neg_fixed_pair sigmaFieldModel
  step as ⟨b0, hb0⟩
  cases h : lookupModel vals field with
  | Absent =>
    simp [evalAtomModel, h] at hb0; subst hb0
    simp only [↓reduceIte]
    step as ⟨b1, hb1⟩
    simp [evalAtomModel, h] at hb1; subst hb1
    rfl
  | Present =>
    simp [evalAtomModel, h] at hb0; subst hb0
    simp only [↓reduceIte]
    step as ⟨b1, hb1⟩
    simp [evalAtomModel, h] at hb1; subst hb1
    rfl
  | StrId actual =>
    by_cases h0 : actual = v0
    · simp [evalAtomModel, h, h0] at hb0; subst hb0
      simp [h0]
    · have h0ne : (actual != v0) = true := bne_iff_ne.mpr h0
      simp [evalAtomModel, h, h0ne] at hb0; subst hb0
      simp only [↓reduceIte]
      step as ⟨b1, hb1⟩
      by_cases h1 : actual = v1
      · simp [evalAtomModel, h, h1] at hb1; subst hb1; simp [h1]
      · have h1ne : (actual != v1) = true := bne_iff_ne.mpr h1
        simp [evalAtomModel, h, h1ne] at hb1; subst hb1; simp [h0, h1]

theorem aeneas_sigma_neg_fixed_sound
    (field : Std.Usize) (v0 v1 : Std.U32) (vals : Slice PolicyVal) :
    sigma_eval_field_pair field v0 v1 vals ⦃ b =>
      sigma_eval_neg_fixed_pair field v0 v1 vals ⦃ bn => bn = !b ⦄ ⦄ := by
  step as ⟨b, hb⟩
  step as ⟨bn, hbn⟩
  rw [hb, hbn]

private def mkSingletonSlice (pv : PolicyVal) : Slice PolicyVal :=
  { leng := 1, list := .cons pv .nil, bound := by scalar_tac }

private theorem lookupModel_singleton (pv : PolicyVal) :
    lookupModel (mkSingletonSlice pv) 0#usize = pv := by
  unfold lookupModel mkSingletonSlice
  have hval : ({ leng := 1, list := Data.ListN.ListN.cons pv .nil, bound := by scalar_tac } : Slice PolicyVal).val = [pv] := rfl
  simp [hval]

private theorem spec_imp_false {α : Type} {m : Result α} {P Q : α → Prop}
    (h1 : m ⦃ x => P x ⦄) (h2 : m ⦃ x => Q x ⦄) (hcontra : ∀ x, P x → Q x → False) : False := by
  have hboth : m ⦃ _ => False ⦄ :=
    Aeneas.Std.WP.spec_mono (Aeneas.Std.WP.spec_and h1 h2) (fun x ⟨hp, hq⟩ => hcontra x hp hq)
  cases m with
  | ret _ => simp at hboth
  | div => exact Aeneas.Std.WP.spec_div.mp hboth
  | vis e k => exact (Aeneas.Std.WP.spec_vis e k).mp hboth

theorem aeneas_sigma_neg_buggy_refuted_B1a :
    ¬ ∀ (field : Std.Usize) (v0 v1 : Std.U32) (vals : Slice PolicyVal),
        sigma_eval_field_pair field v0 v1 vals ⦃ b =>
          sigma_eval_neg_buggy_pair field v0 v1 vals ⦃ bn => bn = !b ⦄ ⦄ := by
  intro h
  let vals := mkSingletonSlice PolicyVal.Absent
  have h1 := h 0#usize 1#u32 2#u32 vals
  have hpos : sigma_eval_field_pair 0#usize 1#u32 2#u32 vals ⦃ b => b = false ⦄ :=
    Aeneas.Std.WP.spec_mono (sigma_eval_field_pair_spec 0#usize 1#u32 2#u32 vals) (fun b hb => by
      simpa [sigmaFieldModel, vals, lookupModel_singleton] using hb)
  have hneg : sigma_eval_neg_buggy_pair 0#usize 1#u32 2#u32 vals ⦃ bn => bn = false ⦄ := by
    unfold sigma_eval_neg_buggy_pair
    step as ⟨b0, hb0⟩
    simp [evalAtomModel, vals, lookupModel_singleton] at hb0; subst hb0
    simp
  exact spec_imp_false h1 hpos (fun b hnb hb => by
    subst hb
    exact spec_imp_false hnb hneg (fun bn h1' h2' => by subst h2'; cases h1'))

theorem aeneas_sigma_neg_nothas_refuted_B1b :
    ¬ ∀ (field : Std.Usize) (v0 v1 : Std.U32) (vals : Slice PolicyVal),
        sigma_eval_field_pair field v0 v1 vals ⦃ b =>
          sigma_eval_neg_nothas_pair field v0 v1 vals ⦃ bn => bn = !b ⦄ ⦄ := by
  intro h
  let vals := mkSingletonSlice PolicyVal.Present
  have h1 := h 0#usize 1#u32 2#u32 vals
  have hpos : sigma_eval_field_pair 0#usize 1#u32 2#u32 vals ⦃ b => b = false ⦄ :=
    Aeneas.Std.WP.spec_mono (sigma_eval_field_pair_spec 0#usize 1#u32 2#u32 vals) (fun b hb => by
      simpa [sigmaFieldModel, vals, lookupModel_singleton] using hb)
  have hneg : sigma_eval_neg_nothas_pair 0#usize 1#u32 2#u32 vals ⦃ bn => bn = false ⦄ := by
    unfold sigma_eval_neg_nothas_pair
    step as ⟨bnh, hbnh⟩
    simp [evalAtomModel, vals, lookupModel_singleton] at hbnh; subst hbnh
    simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨b0, hb0⟩
    simp [evalAtomModel, vals, lookupModel_singleton] at hb0; subst hb0
    simp
  exact spec_imp_false h1 hpos (fun b hnb hb => by
    subst hb
    exact spec_imp_false hnb hneg (fun bn h1' h2' => by subst h2'; cases h1'))

theorem theorem3_aeneas_sigma_negation : Spec_Aeneas_SigmaNegation :=
  ⟨aeneas_sigma_neg_fixed_sound,
   aeneas_sigma_neg_buggy_refuted_B1a,
   aeneas_sigma_neg_nothas_refuted_B1b⟩

end Capsem.AeneasCelDnfSigma
