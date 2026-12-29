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

import AeneasRuleDecision.Proofs

/-!
# Axiom Audit & Non-Vacuity Witnesses Over Aeneas-Extracted Functions

Prints kernel axioms of theorems proved over `RuleDecisionCore.lean` and checks
concrete witness reductions on Aeneas-generated `Result` functions.
-/

open Aeneas Aeneas.Std Result
open rule_decision_core

namespace Capsem.AeneasRuleDecision.Audit

private def sampleNetConnect : SecurityEventView :=
  { event_type := .NetworkConnect
    decision := { effective := .Allow } }

/-- Witness: Aeneas-extracted `security_enforcement_decision` blocks unmatched `NetworkConnect`. -/
example :
    ∃ enf ev',
      security_enforcement_decision none sampleNetConnect = ok (enf, ev') ∧
      enf.action = .Block ∧
      ev'.decision.effective = .Block := by
  simp [sampleNetConnect, security_enforcement_decision,
    SecurityEnforcementDecision.allow, requested_boundary_decision,
    SecurityEventView.request_decision, SecurityDecisionState.request,
    SecurityDecisionKind.merge, SecurityDecisionKind.rank]

/-- Witness: Aeneas-extracted `SecurityDecisionKind.merge .Block .Allow` evaluates to `ok .Block`. -/
example : SecurityDecisionKind.merge .Block .Allow = ok .Block := by
  simp [SecurityDecisionKind.merge, SecurityDecisionKind.rank]

/-- Closed `Exists` non-vacuity witness for `Spec_Aeneas_DefaultDenyNetworkBoundary`. -/
theorem aeneas_defaultDeny_preconditions_inhabited :
    ∃ ev : SecurityEventView, ev.event_type = .NetworkConnect ∨ ev.event_type = .NetworkProbe :=
  ⟨sampleNetConnect, Or.inl rfl⟩

/-- info: 'Capsem.AeneasRuleDecision.theorem1_escalate_only_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.AeneasRuleDecision.theorem1_escalate_only_lattice

/--
info: 'Capsem.AeneasRuleDecision.theorem2_default_deny_network_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.AeneasRuleDecision.theorem2_default_deny_network_boundary

/--
info: 'Capsem.AeneasRuleDecision.theorem3_plugin_escalation_metadata_integrity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.AeneasRuleDecision.theorem3_plugin_escalation_metadata_integrity

/--
info: 'Capsem.AeneasRuleDecision.mutant_M1_violates_aeneas_monotonicity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.AeneasRuleDecision.mutant_M1_violates_aeneas_monotonicity

/-- info: 'Capsem.AeneasRuleDecision.Audit.aeneas_defaultDeny_preconditions_inhabited' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.AeneasRuleDecision.Audit.aeneas_defaultDeny_preconditions_inhabited

end Capsem.AeneasRuleDecision.Audit
