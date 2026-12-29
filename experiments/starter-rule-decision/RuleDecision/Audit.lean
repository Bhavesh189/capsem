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

public import RuleDecision.Proofs
public import RuleDecision.Mutants

/-!
# Mechanical Axiom Audit & Executable Non-Vacuity Witnesses

Compiling this module prints the exact axiom set of every top-level theorem and
mutant refutation via `#print axioms`, and verifies concrete non-vacuity
witnesses by kernel reduction (`rfl`).
-/

@[expose] public section

namespace Capsem.RuleDecision.Audit

/-! ### Non-Vacuity Witnesses (Concrete Satisfiable Inputs) -/

private def sampleAllowRule : CompiledSecurityRuleView :=
  { ruleId := "profiles.rules.allow_docs"
    name := "allow_docs"
    action := .allow
    reason := some "explicit allow" }

private def sampleAskDecision : SecurityEnforcementDecision :=
  { action := .ask
    ruleId := some "profiles.rules.ask_api"
    ruleName := some "ask_api"
    reason := some "needs approval"
    askId := some "ask-0001" }

private def sampleNetConnectEvent : SecurityEventView :=
  { eventType := .networkConnect
    decision := SecurityDecisionState.init }

/-- Witness: `NetworkConnect` with `none` rule blocks and escalates event state. -/
example :
    (securityEnforcementDecision none sampleNetConnectEvent).1.action = .block ∧
    (securityEnforcementDecision none sampleNetConnectEvent).2.decision.effective = .block :=
  ⟨rfl, rfl⟩

/-- Witness: `NetworkConnect` with an explicit `Allow` rule is allowed. -/
example :
    (securityEnforcementDecision (some sampleAllowRule) sampleNetConnectEvent).1.action = .allow :=
  rfl

/-- Witness: a matching `Approved` ask resolution transitions `Ask -> Allow`. -/
example :
    (sampleAskDecision.withAskResolution "ask-0001" .approved none).map (·.action) = .ok .allow :=
  rfl

/-- Witness: escalating `sampleAskDecision` to `Block` clears `ruleId`, `ruleName`,
    and `askId`, updates `reason`, and rejects a subsequent `Approved` resolution. -/
example :
    let blockEvent : SecurityEventView :=
      { eventType := .httpRequest, decision := { effective := .block } }
    let escalated := applyEventDecisionToEnforcement blockEvent sampleAskDecision
    escalated.action = .block ∧
    escalated.ruleId = none ∧
    escalated.ruleName = none ∧
    escalated.askId = none ∧
    escalated.reason = some "http.request blocked by plugin" ∧
    (escalated.withAskResolution "ask-0001" .approved none).isOk = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness: escalating an `Allow` decision to `Ask` retains `ruleId` and `ruleName`
    (so approval enforcement can still resolve the matched rule), clears `askId`,
    and updates `reason` to attribute the plugin approval requirement. -/
example :
    let allowRuleDecision : SecurityEnforcementDecision :=
      { action := .allow
        ruleId := some "profiles.rules.allow_proxy"
        ruleName := some "allow_proxy"
        reason := some "Explicitly allowed"
        askId := some "stale-ask" }
    let askEvent : SecurityEventView :=
      { eventType := .httpRequest, decision := { effective := .ask } }
    let escalated := applyEventDecisionToEnforcement askEvent allowRuleDecision
    escalated.action = .ask ∧
    escalated.ruleId = some "profiles.rules.allow_proxy" ∧
    escalated.ruleName = some "allow_proxy" ∧
    escalated.askId = none ∧
    escalated.reason = some "http.request requires plugin approval" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Witness: a `Block` plugin over an already-`Block` rule preserves the rule's
    `ruleId`, `ruleName`, and `reason` untouched. -/
example :
    let blockRuleDecision : SecurityEnforcementDecision :=
      { action := .block
        ruleId := some "corp.rules.block_curl"
        ruleName := some "block_curl"
        reason := some "curl is blocked"
        askId := none }
    let blockEvent : SecurityEventView :=
      { eventType := .processExec, decision := { effective := .block } }
    applyEventDecisionToEnforcement blockEvent blockRuleDecision = blockRuleDecision :=
  rfl

/-- Closed `Exists` non-vacuity witness for `Spec_DefaultDenyNetworkBoundary` hypotheses. -/
theorem spec_defaultDeny_preconditions_inhabited :
    ∃ (eval : SecurityRuleEvaluationView) (ev : SecurityEventView),
      selectedEnforcementRule eval = none ∧
      (ev.eventType = .networkConnect ∨ ev.eventType = .networkProbe) :=
  ⟨{ matchedRules := [] }, sampleNetConnectEvent, rfl, Or.inl rfl⟩

/-- Closed `Exists` non-vacuity witness for `Spec_AskResolutionIntegrity` hypotheses. -/
theorem spec_askResolution_preconditions_inhabited :
    ∃ (enf : SecurityEnforcementDecision) (aid : String) (status : SecurityAskStatus),
      enf.action = .ask ∧ enf.askId = some aid ∧ status ≠ .pending :=
  ⟨sampleAskDecision, "ask-0001", .approved, rfl, rfl, by decide⟩

/-! ### Compile-Time Axiom Pins (`#guard_msgs in #print axioms`) -/

/-- info: 'Capsem.RuleDecision.theorem1_escalate_only_lattice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.RuleDecision.theorem1_escalate_only_lattice

/-- info: 'Capsem.RuleDecision.theorem2_default_deny_network_boundary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.RuleDecision.theorem2_default_deny_network_boundary

/-- info: 'Capsem.RuleDecision.theorem3_ask_resolution_integrity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Capsem.RuleDecision.theorem3_ask_resolution_integrity

/-- info: 'Capsem.RuleDecision.theorem4_plugin_escalation_metadata_integrity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.RuleDecision.theorem4_plugin_escalation_metadata_integrity

/-- info: 'Capsem.RuleDecision.selected_enforcement_rule_is_enforcing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.RuleDecision.selected_enforcement_rule_is_enforcing

/-- info: 'Capsem.RuleDecision.security_enforcement_decision_ask_id_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.RuleDecision.security_enforcement_decision_ask_id_none

/-- info: 'Capsem.RuleDecision.apply_event_decision_action_only_monotone' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.RuleDecision.apply_event_decision_action_only_monotone

/-- info: 'Capsem.RuleDecision.evaluate_boundary_upstream_default_deny_network' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.RuleDecision.evaluate_boundary_upstream_default_deny_network

/-- info: 'Capsem.RuleDecision.Mutants.mutant_M1_violates_monotonicity' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.RuleDecision.Mutants.mutant_M1_violates_monotonicity

/-- info: 'Capsem.RuleDecision.Mutants.mutant_M2_violates_default_deny_network' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.RuleDecision.Mutants.mutant_M2_violates_default_deny_network

/-- info: 'Capsem.RuleDecision.Mutants.mutant_M3_violates_stale_ask_non_downgrade' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.RuleDecision.Mutants.mutant_M3_violates_stale_ask_non_downgrade

/-- info: 'Capsem.RuleDecision.Mutants.mutant_M4_violates_ask_resolution_integrity' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.RuleDecision.Mutants.mutant_M4_violates_ask_resolution_integrity

/-- info: 'Capsem.RuleDecision.Mutants.mutant_M5_violates_escalation_metadata_integrity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.RuleDecision.Mutants.mutant_M5_violates_escalation_metadata_integrity

/-- info: 'Capsem.RuleDecision.Audit.spec_defaultDeny_preconditions_inhabited' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.RuleDecision.Audit.spec_defaultDeny_preconditions_inhabited

/-- info: 'Capsem.RuleDecision.Audit.spec_askResolution_preconditions_inhabited' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.RuleDecision.Audit.spec_askResolution_preconditions_inhabited

end Capsem.RuleDecision.Audit
