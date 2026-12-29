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

public import RuleDecision.Spec

/-!
# Proofs for Capsem `rule_decision.rs`

All proofs in this file are completely mechanized with **zero `sorry`** and
**zero extra axioms** (verified by `RuleDecision/Audit.lean` via `#print axioms`).
-/

@[expose] public section

namespace Capsem.RuleDecision

/-! ### Auxiliary Order & Lattice Lemmas -/

theorem SecurityDecisionKind.le_refl (a : SecurityDecisionKind) : a ≤ a := by
  cases a <;> decide

theorem SecurityDecisionKind.le_trans {a b c : SecurityDecisionKind}
    (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> exact Nat.le_trans hab hbc

theorem SecurityDecisionKind.le_antisymm {a b : SecurityDecisionKind}
    (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd (Nat.le_antisymm hab hba) (by decide)

theorem SecurityDecisionKind.le_block (a : SecurityDecisionKind) : a ≤ .block := by
  cases a <;> decide

theorem SecurityDecisionKind.allow_le (a : SecurityDecisionKind) : .allow ≤ a := by
  cases a <;> decide

theorem SecurityDecisionKind.merge_comm (a b : SecurityDecisionKind) :
    a.merge b = b.merge a := by
  cases a <;> cases b <;> rfl

theorem SecurityDecisionKind.merge_assoc (a b c : SecurityDecisionKind) :
    (a.merge b).merge c = a.merge (b.merge c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem SecurityDecisionKind.merge_idem (a : SecurityDecisionKind) :
    a.merge a = a := by
  cases a <;> rfl

theorem SecurityDecisionKind.merge_allow_left (a : SecurityDecisionKind) :
    SecurityDecisionKind.allow.merge a = a := by
  cases a <;> rfl

theorem SecurityDecisionKind.merge_allow_right (a : SecurityDecisionKind) :
    a.merge .allow = a := by
  cases a <;> rfl

theorem SecurityDecisionKind.merge_block_left (a : SecurityDecisionKind) :
    SecurityDecisionKind.block.merge a = .block := by
  cases a <;> rfl

theorem SecurityDecisionKind.merge_block_right (a : SecurityDecisionKind) :
    a.merge .block = .block := by
  cases a <;> rfl

theorem SecurityDecisionKind.merge_monotone_left (a b : SecurityDecisionKind) :
    a ≤ a.merge b := by
  cases a <;> cases b <;> decide

theorem SecurityDecisionKind.merge_monotone_right (a b : SecurityDecisionKind) :
    b ≤ a.merge b := by
  cases a <;> cases b <;> decide

theorem SecurityDecisionKind.merge_lub {a b c : SecurityDecisionKind}
    (ha : a ≤ c) (hb : b ≤ c) : a.merge b ≤ c := by
  cases a <;> cases b <;> cases c <;> first | exact ha | exact hb

theorem SecurityDecisionKind.merge_ask_ne_allow (b : SecurityDecisionKind) :
    SecurityDecisionKind.ask.merge b ≠ .allow := by
  cases b <;> decide

theorem SecurityDecisionState.request_spec
    (st : SecurityDecisionState) (req : SecurityDecisionKind) :
    let (prev, eff, st') := st.request req
    prev = st.effective ∧ st'.effective = eff ∧ st.effective ≤ eff ∧ req ≤ eff := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact SecurityDecisionKind.merge_monotone_left st.effective req
  · exact SecurityDecisionKind.merge_monotone_right st.effective req

theorem SecurityDecisionState.requestMany_monotone
    (st : SecurityDecisionState) (reqs : List SecurityDecisionKind) :
    st.effective ≤ (st.requestMany reqs).effective := by
  induction reqs generalizing st with
  | nil =>
    exact SecurityDecisionKind.le_refl st.effective
  | cons r rs ih =>
    have hstep : st.effective ≤ (st.request r).2.2.effective :=
      SecurityDecisionKind.merge_monotone_left st.effective r
    exact SecurityDecisionKind.le_trans hstep (ih (st.request r).2.2)

theorem SecurityDecisionState.requestMany_ge_member
    (st : SecurityDecisionState) (reqs : List SecurityDecisionKind)
    {r : SecurityDecisionKind} (hr : r ∈ reqs) :
    r ≤ (st.requestMany reqs).effective := by
  induction reqs generalizing st with
  | nil => cases hr
  | cons x xs ih =>
    cases hr with
    | head _ =>
      have h1 : r ≤ (st.request r).2.2.effective :=
        SecurityDecisionKind.merge_monotone_right st.effective r
      exact SecurityDecisionKind.le_trans h1 (requestMany_monotone (st.request r).2.2 xs)
    | tail _ hmem =>
      exact ih (st.request x).2.2 hmem

theorem SecurityDecisionState.requestMany_preserves_block
    (st : SecurityDecisionState) (reqs : List SecurityDecisionKind)
    (h : st.effective = .block) :
    (st.requestMany reqs).effective = .block := by
  have hle : SecurityDecisionKind.block ≤ (st.requestMany reqs).effective := by
    rw [← h]
    exact requestMany_monotone st reqs
  exact SecurityDecisionKind.le_antisymm
    (SecurityDecisionKind.le_block _) hle

theorem apply_event_decision_action_eq_merge
    (ev : SecurityEventView) (enf : SecurityEnforcementDecision) :
    (applyEventDecisionToEnforcement ev enf).action =
      SecurityEnforcementAction.ofDecisionKind
        (enf.action.toDecisionKind.merge ev.decision.effective) := by
  cases ev with
  | mk et dec =>
    cases dec with
    | mk eff =>
      cases enf with
      | mk act rid rname rsn aid =>
        cases eff <;> cases act <;> rfl

theorem apply_event_decision_action_only_monotone
    (ev : SecurityEventView) (enf : SecurityEnforcementDecision) :
    enf.action ≤ (applyEventDecisionActionOnly ev enf).action ∧
    SecurityEnforcementAction.ofDecisionKind ev.decision.effective ≤
      (applyEventDecisionActionOnly ev enf).action := by
  cases ev with
  | mk et dec =>
    cases dec with
    | mk eff =>
      cases enf with
      | mk act rid rname rsn aid =>
        cases eff <;> cases act <;>
          simp only [applyEventDecisionActionOnly,
            SecurityEnforcementAction.ofDecisionKind] <;>
          decide

theorem apply_event_decision_monotone
    (ev : SecurityEventView) (enf : SecurityEnforcementDecision) :
    enf.action ≤ (applyEventDecisionToEnforcement ev enf).action ∧
    SecurityEnforcementAction.ofDecisionKind ev.decision.effective ≤
      (applyEventDecisionToEnforcement ev enf).action := by
  cases ev with
  | mk et dec =>
    cases dec with
    | mk eff =>
      cases enf with
      | mk act rid rname rsn aid =>
        cases eff <;> cases act <;>
          simp only [applyEventDecisionToEnforcement, escalateEnforcementForPlugin,
            SecurityEnforcementAction.ofDecisionKind] <;>
          decide

theorem apply_plugin_decision_monotone
    (p : SecurityDecisionKind) (boundary : String) (enf : SecurityEnforcementDecision) :
    enf.action ≤ (applyPluginDecisionToEnforcementLabelled p boundary enf).action ∧
    SecurityEnforcementAction.ofDecisionKind p ≤
      (applyPluginDecisionToEnforcementLabelled p boundary enf).action := by
  cases enf with
  | mk act rid rname rsn aid =>
    cases p <;> cases act <;>
      simp only [applyPluginDecisionToEnforcementLabelled, escalateEnforcementForPlugin,
        SecurityEnforcementAction.ofDecisionKind] <;>
      decide

/-! ### Top-Level Theorem 1: Escalate-Only Decision Lattice -/

theorem theorem1_escalate_only_lattice : Spec_EscalateOnlyLattice := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact ⟨SecurityDecisionKind.merge_monotone_left a b,
           SecurityDecisionKind.merge_monotone_right a b⟩
  · intro b
    exact ⟨SecurityDecisionKind.merge_block_left b,
           SecurityDecisionKind.merge_ask_ne_allow b⟩
  · intro st req
    exact SecurityDecisionState.request_spec st req
  · intro ev enf
    exact apply_event_decision_monotone ev enf
  · intro p boundary enf
    exact apply_plugin_decision_monotone p boundary enf

/-! ### Auxiliary Rule Selection & Default-Deny Lemmas -/

private theorem head_filter_enforcing
    (rules : List CompiledSecurityRuleView) (r : CompiledSecurityRuleView)
    (h : (rules.filter fun rule =>
            match rule.action with
            | .allow | .ask | .block => true
            | .preprocess | .rewrite | .postprocess => false).head? = some r) :
    r.action = .allow ∨ r.action = .ask ∨ r.action = .block := by
  induction rules with
  | nil => cases h
  | cons x xs ih =>
    cases hx : x.action <;>
      simp only [List.filter_cons, hx, ↓reduceIte, Bool.false_eq_true, List.head?_cons] at h
    · cases h; exact Or.inl hx
    · cases h; exact Or.inr (Or.inl hx)
    · cases h; exact Or.inr (Or.inr hx)
    · exact ih h
    · exact ih h
    · exact ih h

theorem selected_enforcement_rule_is_enforcing
    (eval : SecurityRuleEvaluationView) (r : CompiledSecurityRuleView)
    (h : selectedEnforcementRule eval = some r) :
    r.action = .allow ∨ r.action = .ask ∨ r.action = .block := by
  cases eval with
  | mk rules =>
    exact head_filter_enforcing rules r h

theorem decision_stage_partitions_actions (action : SecurityRuleAction) :
    decisionStageForRule action = .rule ↔
      (action = .allow ∨ action = .ask ∨ action = .block) := by
  cases action <;> simp [decisionStageForRule]

theorem requested_boundary_decision_default_deny_iff (kind : RuntimeSecurityEventType) :
    requestedBoundaryDecision none kind = .block ↔
      (kind = .networkConnect ∨ kind = .networkProbe) := by
  cases kind <;> simp [requestedBoundaryDecision]

theorem security_enforcement_decision_ask_id_none
    (rule : Option CompiledSecurityRuleView) (ev : SecurityEventView) :
    (securityEnforcementDecision rule ev).1.askId = none := by
  cases rule with
  | none =>
    simp only [securityEnforcementDecision]
    split <;> rfl
  | some r =>
    simp [securityEnforcementDecision]

theorem security_enforcement_decision_default_deny_network
    (ev : SecurityEventView)
    (hnet : ev.eventType = .networkConnect ∨ ev.eventType = .networkProbe) :
    let (enf, ev') := securityEnforcementDecision none ev
    enf.action = .block ∧
    enf.isAllowed = false ∧
    enf.askId = none ∧
    ev'.decision.effective = .block := by
  have hreq : requestedBoundaryDecision none ev.eventType = .block :=
    (requested_boundary_decision_default_deny_iff ev.eventType).mpr hnet
  simp [securityEnforcementDecision, hreq,
    SecurityEnforcementDecision.allow, SecurityEnforcementDecision.isAllowed,
    SecurityEventView.requestDecision, SecurityDecisionState.request,
    SecurityDecisionKind.merge_block_right]

theorem evaluate_boundary_with_default_deny_network
    (applyStep : SecurityEventView → SecurityEnforcementDecision → SecurityEnforcementDecision)
    (hstep : ∀ (ev : SecurityEventView) (enf : SecurityEnforcementDecision),
      enf.action = .block → ev.decision.effective = .block → (applyStep ev enf).action = .block)
    (eval : SecurityRuleEvaluationView)
    (preReqs postReqs : List SecurityDecisionKind)
    (ev : SecurityEventView)
    (hnone : selectedEnforcementRule eval = none)
    (hnet : ev.eventType = .networkConnect ∨ ev.eventType = .networkProbe) :
    let (enf, ev') := evaluateBoundaryDecisionWith applyStep eval preReqs postReqs ev
    enf.action = .block ∧
    enf.isAllowed = false ∧
    ev'.decision.effective = .block := by
  have hreq : requestedBoundaryDecision none ev.eventType = .block :=
    (requested_boundary_decision_default_deny_iff ev.eventType).mpr hnet
  unfold evaluateBoundaryDecisionWith
  simp only [hnone, hreq, securityEnforcementDecision, ↓reduceIte,
    SecurityEnforcementDecision.allow, SecurityEventView.requestDecision,
    SecurityDecisionState.request, SecurityDecisionKind.merge_block_right]
  have hpost :
      (SecurityDecisionState.requestMany { effective := .block } postReqs).effective = .block :=
    SecurityDecisionState.requestMany_preserves_block { effective := .block } postReqs rfl
  let ev3 : SecurityEventView := { eventType := ev.eventType, decision := { effective := .block } }
  let enf0 : SecurityEnforcementDecision :=
    { action := .block, ruleId := none, ruleName := none,
      reason := some "network operation requires an explicit allow rule", askId := none }
  have h1 : (applyStep ev3 enf0).action = .block := hstep ev3 enf0 rfl rfl
  let ev4 : SecurityEventView := { ev3 with decision := ev3.decision.requestMany postReqs }
  have h2 : (applyStep ev4 (applyStep ev3 enf0)).action = .block :=
    hstep ev4 (applyStep ev3 enf0) h1 hpost
  refine ⟨h2, ?_, hpost⟩
  cases heq : applyStep ev4 (applyStep ev3 enf0) with
  | mk act rid rname rsn aid =>
    simp only [heq] at h2
    simp [SecurityEnforcementDecision.isAllowed, h2]

theorem evaluate_boundary_default_deny_network
    (eval : SecurityRuleEvaluationView)
    (preReqs postReqs : List SecurityDecisionKind)
    (ev : SecurityEventView)
    (hnone : selectedEnforcementRule eval = none)
    (hnet : ev.eventType = .networkConnect ∨ ev.eventType = .networkProbe) :
    let (enf, ev') := evaluateBoundaryDecision eval preReqs postReqs ev
    enf.action = .block ∧
    enf.isAllowed = false ∧
    ev'.decision.effective = .block := by
  refine evaluate_boundary_with_default_deny_network applyEventDecisionToEnforcement ?_ eval preReqs postReqs ev hnone hnet
  intro ev' enf' hact heff
  cases enf' with
  | mk act rid rname rsn aid =>
    simp only at hact
    subst hact
    simp [applyEventDecisionToEnforcement, escalateEnforcementForPlugin, heff]

theorem evaluate_boundary_upstream_default_deny_network
    (eval : SecurityRuleEvaluationView)
    (preReqs postReqs : List SecurityDecisionKind)
    (ev : SecurityEventView)
    (hnone : selectedEnforcementRule eval = none)
    (hnet : ev.eventType = .networkConnect ∨ ev.eventType = .networkProbe) :
    let (enf, ev') := evaluateBoundaryDecisionUpstream eval preReqs postReqs ev
    enf.action = .block ∧
    enf.isAllowed = false ∧
    ev'.decision.effective = .block := by
  refine evaluate_boundary_with_default_deny_network applyEventDecisionActionOnly ?_ eval preReqs postReqs ev hnone hnet
  intro ev' enf' _ heff
  simp [applyEventDecisionActionOnly, heff]

/-! ### Top-Level Theorem 2: Default-Deny Network Boundary -/

theorem theorem2_default_deny_network_boundary : Spec_DefaultDenyNetworkBoundary := by
  refine ⟨?_, ?_, ?_⟩
  · exact requested_boundary_decision_default_deny_iff
  · exact security_enforcement_decision_default_deny_network
  · exact evaluate_boundary_default_deny_network

/-! ### Auxiliary Ask-Resolution Lemmas -/

theorem with_ask_resolution_ok_iff
    (enf : SecurityEnforcementDecision)
    (aid : String)
    (status : SecurityAskStatus)
    (reason : Option String) :
    (∃ resolved, enf.withAskResolution aid status reason = .ok resolved) ↔
      (enf.action = .ask ∧ enf.askId = some aid ∧ status ≠ .pending) := by
  constructor
  · rintro ⟨resolved, h⟩
    cases ha : enf.action with
    | allow =>
      simp [SecurityEnforcementDecision.withAskResolution, ha] at h
    | block =>
      simp [SecurityEnforcementDecision.withAskResolution, ha] at h
    | ask =>
      simp only [SecurityEnforcementDecision.withAskResolution, ha] at h
      by_cases hid : enf.askId = some aid
      · simp [hid] at h
        cases status with
        | pending => simp at h
        | approved => exact ⟨rfl, hid, by decide⟩
        | denied => exact ⟨rfl, hid, by decide⟩
      · simp [hid] at h
  · rintro ⟨ha, hid, hst⟩
    cases status with
    | pending => exact absurd rfl hst
    | approved =>
      refine ⟨{
        action := .allow
        ruleId := enf.ruleId
        ruleName := enf.ruleName
        reason := match reason with | some r => some r | none => enf.reason
        askId := enf.askId
      }, ?_⟩
      simp [SecurityEnforcementDecision.withAskResolution, ha, hid]
      rfl
    | denied =>
      refine ⟨{
        action := .block
        ruleId := enf.ruleId
        ruleName := enf.ruleName
        reason := match reason with | some r => some r | none => enf.reason
        askId := enf.askId
      }, ?_⟩
      simp [SecurityEnforcementDecision.withAskResolution, ha, hid]
      rfl

theorem with_ask_resolution_approved
    (enf resolved : SecurityEnforcementDecision)
    (aid : String) (reason : Option String)
    (h : enf.withAskResolution aid .approved reason = .ok resolved) :
    resolved.action = .allow ∧ resolved.askId = some aid := by
  cases ha : enf.action with
  | allow => simp [SecurityEnforcementDecision.withAskResolution, ha] at h
  | block => simp [SecurityEnforcementDecision.withAskResolution, ha] at h
  | ask =>
    simp only [SecurityEnforcementDecision.withAskResolution, ha] at h
    by_cases hid : enf.askId = some aid
    · simp [hid] at h
      cases h
      exact ⟨rfl, rfl⟩
    · simp [hid] at h

theorem with_ask_resolution_denied
    (enf resolved : SecurityEnforcementDecision)
    (aid : String) (reason : Option String)
    (h : enf.withAskResolution aid .denied reason = .ok resolved) :
    resolved.action = .block ∧ resolved.isAllowed = false ∧ resolved.askId = some aid := by
  cases ha : enf.action with
  | allow => simp [SecurityEnforcementDecision.withAskResolution, ha] at h
  | block => simp [SecurityEnforcementDecision.withAskResolution, ha] at h
  | ask =>
    simp only [SecurityEnforcementDecision.withAskResolution, ha] at h
    by_cases hid : enf.askId = some aid
    · simp [hid] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    · simp [hid] at h

/-- Escalating a non-`Block` decision to `Block` clears `ask_id = none` and
    causes `with_ask_resolution` to reject every resolution attempt. -/
theorem escalated_block_clears_ask_and_rejects_resolution
    (ev : SecurityEventView) (enf : SecurityEnforcementDecision)
    (aid : String) (status : SecurityAskStatus) (reason : Option String)
    (hblk : ev.decision.effective = .block)
    (hne : enf.action ≠ .block) :
    let escalated := applyEventDecisionToEnforcement ev enf
    escalated.askId = none ∧
    ∀ resolved, escalated.withAskResolution aid status reason ≠ .ok resolved := by
  cases enf with
  | mk act rid rname rsn aid0 =>
    cases act with
    | block => exact absurd rfl hne
    | allow =>
      refine ⟨?_, ?_⟩
      · simp [applyEventDecisionToEnforcement, escalateEnforcementForPlugin, hblk]
      · intro resolved h
        simp [applyEventDecisionToEnforcement, escalateEnforcementForPlugin, hblk,
          SecurityEnforcementDecision.withAskResolution] at h
    | ask =>
      refine ⟨?_, ?_⟩
      · simp [applyEventDecisionToEnforcement, escalateEnforcementForPlugin, hblk]
      · intro resolved h
        simp [applyEventDecisionToEnforcement, escalateEnforcementForPlugin, hblk,
          SecurityEnforcementDecision.withAskResolution] at h

theorem plugin_escalated_block_clears_ask_and_rejects_resolution
    (boundary : String) (enf : SecurityEnforcementDecision)
    (aid : String) (status : SecurityAskStatus) (reason : Option String)
    (hne : enf.action ≠ .block) :
    let escalated := applyPluginDecisionToEnforcementLabelled .block boundary enf
    escalated.askId = none ∧
    ∀ resolved, escalated.withAskResolution aid status reason ≠ .ok resolved := by
  cases enf with
  | mk act rid rname rsn aid0 =>
    cases act with
    | block => exact absurd rfl hne
    | allow =>
      refine ⟨?_, ?_⟩
      · simp [applyPluginDecisionToEnforcementLabelled, escalateEnforcementForPlugin]
      · intro resolved h
        simp [applyPluginDecisionToEnforcementLabelled, escalateEnforcementForPlugin,
          SecurityEnforcementDecision.withAskResolution] at h
    | ask =>
      refine ⟨?_, ?_⟩
      · simp [applyPluginDecisionToEnforcementLabelled, escalateEnforcementForPlugin]
      · intro resolved h
        simp [applyPluginDecisionToEnforcementLabelled, escalateEnforcementForPlugin,
          SecurityEnforcementDecision.withAskResolution] at h

theorem block_rejects_stale_ask_resolution
    (enf : SecurityEnforcementDecision)
    (aid : String) (status : SecurityAskStatus) (reason : Option String)
    (hblk : enf.action = .block) :
    ∀ resolved, enf.withAskResolution aid status reason ≠ .ok resolved := by
  intro resolved h
  simp [SecurityEnforcementDecision.withAskResolution, hblk] at h

/-! ### Top-Level Theorem 3: Ask-Resolution Integrity -/

theorem theorem3_ask_resolution_integrity : Spec_AskResolutionIntegrity := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact with_ask_resolution_ok_iff
  · exact with_ask_resolution_approved
  · exact with_ask_resolution_denied
  · exact escalated_block_clears_ask_and_rejects_resolution
  · exact plugin_escalated_block_clears_ask_and_rejects_resolution
  · exact block_rejects_stale_ask_resolution

/-! ### Top-Level Theorem 4: Plugin-Escalation Metadata Integrity -/

theorem escalate_clears_metadata_on_actual_escalation
    (p : SecurityDecisionKind) (boundary : String) (enf : SecurityEnforcementDecision) :
    enf.action < SecurityEnforcementAction.ofDecisionKind p →
    let out := escalateEnforcementForPlugin p boundary enf
    out.action = SecurityEnforcementAction.ofDecisionKind p ∧
    out.ruleId = (match p with | .ask => enf.ruleId | .block | .allow => none) ∧
    out.ruleName = (match p with | .ask => enf.ruleName | .block | .allow => none) ∧
    out.askId = none ∧
    out.reason = some (match p with
      | .ask => s!"{boundary} requires plugin approval"
      | .block => s!"{boundary} blocked by plugin"
      | .allow => "") := by
  intro hlt
  cases enf with
  | mk act rid rname rsn aid =>
    cases p <;> cases act <;>
      first
      | (dsimp at hlt; exact absurd hlt (by decide))
      | simp [escalateEnforcementForPlugin, SecurityEnforcementAction.ofDecisionKind]

theorem escalate_preserves_metadata_on_non_escalation
    (p : SecurityDecisionKind) (boundary : String) (enf : SecurityEnforcementDecision) :
    SecurityEnforcementAction.ofDecisionKind p ≤ enf.action →
    escalateEnforcementForPlugin p boundary enf = enf := by
  intro hle
  cases enf with
  | mk act rid rname rsn aid =>
    cases p <;> cases act <;>
      first
      | (dsimp at hle; exact absurd hle (by decide))
      | rfl

theorem theorem4_plugin_escalation_metadata_integrity :
    Spec_PluginEscalationMetadataIntegrity := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ev enf hlt
    exact escalate_clears_metadata_on_actual_escalation
      ev.decision.effective ev.eventType.asStr enf hlt
  · intro p boundary enf hlt
    exact escalate_clears_metadata_on_actual_escalation p boundary enf hlt
  · intro ev enf hle
    exact escalate_preserves_metadata_on_non_escalation
      ev.decision.effective ev.eventType.asStr enf hle
  · intro p boundary enf hle
    exact escalate_preserves_metadata_on_non_escalation p boundary enf hle

end Capsem.RuleDecision
