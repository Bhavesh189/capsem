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
import AeneasCelDnfSigma.Proofs

open Aeneas Aeneas.Std Result
open cel_dnf_sigma_core

namespace Capsem.AeneasCelDnfSigma.Audit

/-- Closed `Exists` non-vacuity witness for `Spec_Aeneas_ComplexityCeiling` bounds. -/
theorem aeneas_complexity_preconditions_inhabited :
    ∃ (c a : Std.Usize), c.val ≤ 1024 ∧ a.val ≤ 16384 :=
  ⟨1#usize, 1#usize, by decide, by decide⟩

/-- info: 'Capsem.AeneasCelDnfSigma.theorem1_aeneas_complexity_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.AeneasCelDnfSigma.theorem1_aeneas_complexity_ceiling

/-- info: 'Capsem.AeneasCelDnfSigma.theorem2_aeneas_dnf_distribution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.AeneasCelDnfSigma.theorem2_aeneas_dnf_distribution

/-- info: 'Capsem.AeneasCelDnfSigma.theorem3_aeneas_sigma_negation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.AeneasCelDnfSigma.theorem3_aeneas_sigma_negation

/-- info: 'Capsem.AeneasCelDnfSigma.saturating_mul_usize_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.AeneasCelDnfSigma.saturating_mul_usize_spec

/-- info: 'Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_fixed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_fixed_sound

/-- info: 'Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_buggy_refuted_B1a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_buggy_refuted_B1a

/--
info: 'Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_nothas_refuted_B1b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_nothas_refuted_B1b

/--
info: 'Capsem.AeneasCelDnfSigma.Audit.aeneas_complexity_preconditions_inhabited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.AeneasCelDnfSigma.Audit.aeneas_complexity_preconditions_inhabited

end Capsem.AeneasCelDnfSigma.Audit
