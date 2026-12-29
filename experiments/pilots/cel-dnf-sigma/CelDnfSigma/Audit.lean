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
public import CelDnfSigma.Mutants

@[expose] public section

namespace Capsem.CelDnfSigma.Audit

/-- Closed `Exists` non-vacuity witness for `Spec_CelDnfSemanticEquivalence` hypotheses. -/
theorem spec_celDnf_preconditions_inhabited :
    ∃ (e : CelExpr) (dnf : CompiledDnf), compileToDnf e = .ok dnf :=
  ⟨.atom (.has "http.method"), [[.has "http.method"]], rfl⟩

/-- Closed `Exists` non-vacuity witness for `Spec_ComplexityCeilingSoundness` hypotheses. -/
theorem spec_complexity_preconditions_inhabited :
    ∃ (c1 a1 c2 a2 : UInt64),
      checkConjoinComplexity c1 a1 c2 a2 = .ok () ∧
      checkDisjoinComplexity c1 a1 c2 a2 = .ok () :=
  ⟨2, 3, 4, 5, rfl, rfl⟩

/-- Closed `Exists` non-vacuity witness for `Spec_SigmaNegationSoundness` hypotheses. -/
theorem spec_sigma_preconditions_inhabited :
    (∃ (e : CelExpr), e.isCurrentConditionRs = true) ∧
    (∃ (cond : SigmaCond) (e : CelExpr), compileSigmaCondFixed cond = some e) :=
  ⟨⟨.atom (.has "http.method"), rfl⟩,
   ⟨.notSel [{ field := "http.method", values := ["GET"] }],
    .atom (.notAtom (.comparison "http.method" .eq "GET")), rfl⟩⟩

/-- info: 'Capsem.CelDnfSigma.theorem1_cel_dnf_semantic_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.theorem1_cel_dnf_semantic_equivalence

/-- info: 'Capsem.CelDnfSigma.theorem2_complexity_ceiling_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.theorem2_complexity_ceiling_soundness

/-- info: 'Capsem.CelDnfSigma.theorem3_sigma_negation_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.theorem3_sigma_negation_soundness

/--
info: 'Capsem.CelDnfSigma.theorem3a_sigma_buggy_refuted_missing_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.theorem3a_sigma_buggy_refuted_missing_field

/-- info: 'Capsem.CelDnfSigma.theorem3b_sigma_monotone_impossibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.theorem3b_sigma_monotone_impossibility

/--
info: 'Capsem.CelDnfSigma.theorem3c_sigma_nothas_refuted_present_null' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.theorem3c_sigma_nothas_refuted_present_null

/-- info: 'Capsem.CelDnfSigma.blowup_10_clauses_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.blowup_10_clauses_accepted

/-- info: 'Capsem.CelDnfSigma.blowup_11_clauses_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.blowup_11_clauses_rejected

/-- info: 'Capsem.CelDnfSigma.parse_precedence_and_tighter_than_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.parse_precedence_and_tighter_than_or

/-- info: 'Capsem.CelDnfSigma.splitTopLevel_respects_escaped_quotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.splitTopLevel_respects_escaped_quotes

/--
info: 'Capsem.CelDnfSigma.Mutants.mutant_M1_violates_dnf_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.Mutants.mutant_M1_violates_dnf_equivalence

/-- info: 'Capsem.CelDnfSigma.Mutants.mutant_M2_violates_complexity_ceiling' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.Mutants.mutant_M2_violates_complexity_ceiling

/--
info: 'Capsem.CelDnfSigma.Mutants.mutant_M3_violates_escaped_quote_splitting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.Mutants.mutant_M3_violates_escaped_quote_splitting

/--
info: 'Capsem.CelDnfSigma.Mutants.mutant_M4_live_B1a_missing_field_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.Mutants.mutant_M4_live_B1a_missing_field_negation

/--
info: 'Capsem.CelDnfSigma.Mutants.mutant_M5_naive_nothas_fails_on_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.Mutants.mutant_M5_naive_nothas_fails_on_present

/-- info: 'Capsem.CelDnfSigma.Audit.spec_celDnf_preconditions_inhabited' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.Audit.spec_celDnf_preconditions_inhabited

/-- info: 'Capsem.CelDnfSigma.Audit.spec_complexity_preconditions_inhabited' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.Audit.spec_complexity_preconditions_inhabited

/-- info: 'Capsem.CelDnfSigma.Audit.spec_sigma_preconditions_inhabited' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.CelDnfSigma.Audit.spec_sigma_preconditions_inhabited

end Capsem.CelDnfSigma.Audit
