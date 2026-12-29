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

import AeneasRuleDecision.Spec

/-!
# Proofs Over Aeneas-Extracted `RuleDecisionCore.lean`

Discharges `theorem1_escalate_only_lattice` and
`theorem2_default_deny_network_boundary` directly over the Charon + Aeneas
generated Lean 4 functions in `RuleDecisionCore.lean`, with **zero `sorry`** and
**zero custom axioms**.
-/

open Aeneas Aeneas.Std Result
open rule_decision_core

namespace Capsem.AeneasRuleDecision

/-! ### Order & Lattice Lemmas on Aeneas Types -/

theorem kindLe_refl (a : SecurityDecisionKind) : kindLe a a :=
  Nat.le_refl _

theorem kindLe_trans {a b c : SecurityDecisionKind}
    (hab : kindLe a b) (hbc : kindLe b c) : kindLe a c :=
  Nat.le_trans hab hbc

theorem kindLe_block_eq {a : SecurityDecisionKind}
    (h : kindLe .Block a) : a = .Block := by
  cases a with
  | Allow => exact absurd h (by decide)
  | Ask => exact absurd h (by decide)
  | Block => rfl

theorem merge_spec (a b : SecurityDecisionKind) :
    ∃ m, SecurityDecisionKind.merge a b = ok m ∧ kindLe a m ∧ kindLe b m := by
  cases a <;> cases b <;>
    simp [SecurityDecisionKind.merge, SecurityDecisionKind.rank, kindLe, kindRank]

theorem merge_block_left (b : SecurityDecisionKind) :
    SecurityDecisionKind.merge .Block b = ok .Block := by
  cases b <;> simp [SecurityDecisionKind.merge, SecurityDecisionKind.rank]

theorem merge_block_right (a : SecurityDecisionKind) :
    SecurityDecisionKind.merge a .Block = ok .Block := by
  cases a <;> simp [SecurityDecisionKind.merge, SecurityDecisionKind.rank]

theorem merge_ask_ne_allow (b : SecurityDecisionKind) :
    SecurityDecisionKind.merge .Ask b ≠ ok .Allow := by
  cases b <;> simp [SecurityDecisionKind.merge, SecurityDecisionKind.rank]

theorem state_request_spec
    (st : SecurityDecisionState) (req : SecurityDecisionKind) :
    ∃ eff st',
      SecurityDecisionState.request st req = ok ((st.effective, eff), st') ∧
      st'.effective = eff ∧
      kindLe st.effective eff ∧
      kindLe req eff := by
  obtain ⟨m, hm, hle1, hle2⟩ := merge_spec st.effective req
  refine ⟨m, { effective := m }, ?_, rfl, hle1, hle2⟩
  simp [SecurityDecisionState.request, hm]

theorem requestMany_spec
    (st : SecurityDecisionState) (reqs : List SecurityDecisionKind) :
    ∃ st',
      requestMany st reqs = ok st' ∧
      kindLe st.effective st'.effective ∧
      (st.effective = .Block → st'.effective = .Block) := by
  induction reqs generalizing st with
  | nil =>
    exact ⟨st, rfl, kindLe_refl st.effective, fun h => h⟩
  | cons r rs ih =>
    obtain ⟨eff, st1, hreq, heff, hle_st, _⟩ := state_request_spec st r
    obtain ⟨st2, hmany, hle_many, _⟩ := ih st1
    have hmono : kindLe st.effective st2.effective :=
      kindLe_trans (heff ▸ hle_st) hle_many
    refine ⟨st2, ?_, hmono, ?_⟩
    · simp [requestMany, hreq, hmany]
    · intro hblk
      have hle_blk : kindLe .Block st2.effective := hblk ▸ hmono
      exact kindLe_block_eq hle_blk

theorem apply_event_decision_spec
    (ev : SecurityEventView) (enf : SecurityEnforcementDecision) :
    ∃ enf',
      apply_event_decision_to_enforcement ev enf = ok enf' ∧
      actionLe enf.action enf'.action ∧
      actionLe (actionOfKind ev.decision.effective) enf'.action := by
  cases ev with
  | mk et dec =>
    cases dec with
    | mk eff =>
      cases enf with
      | mk act rid rname rsn aid =>
        cases eff <;> cases act <;>
          simp [apply_event_decision_to_enforcement, escalate_enforcement_for_plugin,
            actionLe, actionRank, actionOfKind]

theorem apply_plugin_decision_spec
    (p : SecurityDecisionKind) (enf : SecurityEnforcementDecision) :
    ∃ enf',
      apply_plugin_decision_to_enforcement p enf = ok enf' ∧
      actionLe enf.action enf'.action ∧
      actionLe (actionOfKind p) enf'.action := by
  cases enf with
  | mk act rid rname rsn aid =>
    cases p <;> cases act <;>
      simp [apply_plugin_decision_to_enforcement, escalate_enforcement_for_plugin,
        actionLe, actionRank, actionOfKind]

/-! ### Top-Level Theorem 1 Over Aeneas-Extracted Functions -/

theorem theorem1_escalate_only_lattice : Spec_Aeneas_EscalateOnlyLattice := by
  refine ⟨merge_spec, ?_, state_request_spec, requestMany_spec,
          apply_event_decision_spec, apply_plugin_decision_spec⟩
  intro b
  exact ⟨merge_block_left b, merge_ask_ne_allow b⟩

/-! ### Default-Deny Network Boundary Over Aeneas-Extracted Functions -/

theorem requested_boundary_default_deny_iff (kind : RuntimeSecurityEventType) :
    requested_boundary_decision none kind = ok .Block ↔
      (kind = .NetworkConnect ∨ kind = .NetworkProbe) := by
  cases kind <;> simp [requested_boundary_decision]

theorem security_enforcement_default_deny_network
    (ev : SecurityEventView)
    (hnet : ev.event_type = .NetworkConnect ∨ ev.event_type = .NetworkProbe) :
    ∃ enf ev',
      security_enforcement_decision none ev = ok (enf, ev') ∧
      enf.action = .Block ∧
      SecurityEnforcementDecision.is_allowed enf = ok false ∧
      enf.ask_id = none ∧
      ev'.decision.effective = .Block := by
  have hreq : requested_boundary_decision none ev.event_type = ok .Block :=
    (requested_boundary_default_deny_iff ev.event_type).mpr hnet
  simp [security_enforcement_decision, SecurityEnforcementDecision.allow,
    SecurityEnforcementDecision.is_allowed, SecurityEventView.request_decision,
    SecurityDecisionState.request, merge_block_right, hreq]

theorem evaluate_boundary_pipeline_default_deny_network
    (preReqs postReqs : List SecurityDecisionKind)
    (ev : SecurityEventView)
    (hnet : ev.event_type = .NetworkConnect ∨ ev.event_type = .NetworkProbe) :
    ∃ enf ev',
      evaluateBoundaryPipeline none preReqs postReqs ev = ok (enf, ev') ∧
      enf.action = .Block ∧
      SecurityEnforcementDecision.is_allowed enf = ok false ∧
      ev'.decision.effective = .Block := by
  obtain ⟨dec1, hpre, _, _⟩ := requestMany_spec ev.decision preReqs
  have hreq : requested_boundary_decision none ev.event_type = ok .Block :=
    (requested_boundary_default_deny_iff ev.event_type).mpr hnet
  obtain ⟨dec4, hpost, _, hpost_blk⟩ :=
    requestMany_spec { effective := .Block } postReqs
  have hdec4 : dec4.effective = .Block := hpost_blk rfl
  simp [evaluateBoundaryPipeline, hpre, hreq, SecurityEventView.request_decision,
    SecurityDecisionState.request, merge_block_right, security_enforcement_decision,
    SecurityEnforcementDecision.allow, apply_event_decision_to_enforcement,
    escalate_enforcement_for_plugin, hpost, hdec4, SecurityEnforcementDecision.is_allowed]

theorem theorem2_default_deny_network_boundary :
    Spec_Aeneas_DefaultDenyNetworkBoundary :=
  ⟨requested_boundary_default_deny_iff,
   security_enforcement_default_deny_network,
   evaluate_boundary_pipeline_default_deny_network⟩

/-! ### Plugin-Escalation Metadata Integrity Over Aeneas-Extracted Functions -/

theorem escalate_clears_metadata_spec
    (p : SecurityDecisionKind) (enf : SecurityEnforcementDecision) :
    actionRank enf.action < actionRank (actionOfKind p) →
    ∃ enf',
      escalate_enforcement_for_plugin p enf = ok enf' ∧
      enf'.action = actionOfKind p ∧
      enf'.rule_id = (match p with | .Ask => enf.rule_id | .Block | .Allow => none) ∧
      enf'.rule_name = (match p with | .Ask => enf.rule_name | .Block | .Allow => none) ∧
      enf'.ask_id = none ∧
      enf'.reason = some (match p with
        | .Ask => .PluginApprovalRequired
        | .Block => .PluginBlocked
        | .Allow => .PluginBlocked) := by
  intro hlt
  cases enf with
  | mk act rid rname rsn aid =>
    cases p <;> cases act <;>
      first
      | (dsimp [actionRank, actionOfKind] at hlt; exact absurd hlt (by decide))
      | simp [escalate_enforcement_for_plugin, actionOfKind]

theorem escalate_preserves_metadata_spec
    (p : SecurityDecisionKind) (enf : SecurityEnforcementDecision) :
    actionRank (actionOfKind p) ≤ actionRank enf.action →
    escalate_enforcement_for_plugin p enf = ok enf := by
  intro hle
  cases enf with
  | mk act rid rname rsn aid =>
    cases p <;> cases act <;>
      first
      | (dsimp [actionRank, actionOfKind] at hle; exact absurd hle (by decide))
      | simp [escalate_enforcement_for_plugin]

theorem theorem3_plugin_escalation_metadata_integrity :
    Spec_Aeneas_PluginEscalationMetadataIntegrity := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ev enf hlt
    exact escalate_clears_metadata_spec ev.decision.effective enf hlt
  · intro p enf hlt
    exact escalate_clears_metadata_spec p enf hlt
  · intro ev enf hle
    exact escalate_preserves_metadata_spec ev.decision.effective enf hle
  · intro p enf hle
    exact escalate_preserves_metadata_spec p enf hle

/-! ### Anti-Vacuity: Mutant Refutation in the Aeneas `Result` Monad -/

def mergeMutant_AllowDowngradesBlock
    (_self requested : SecurityDecisionKind) : Result SecurityDecisionKind :=
  ok requested

theorem mutant_M1_violates_aeneas_monotonicity :
    ¬ (∀ a b : SecurityDecisionKind,
        ∃ m, mergeMutant_AllowDowngradesBlock a b = ok m ∧ kindLe a m ∧ kindLe b m) := by
  intro h
  obtain ⟨m, hm, hle, _⟩ := h .Block .Allow
  simp [mergeMutant_AllowDowngradesBlock] at hm
  subst hm
  exact absurd hle (by decide)

end Capsem.AeneasRuleDecision
