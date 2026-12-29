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
# Semantic Anti-Vacuity: Formal Mutant Refutations

Each mutant below injects a single realistic semantic bug into a decision
function and proves **in Lean** (zero `sorry`, zero extra axioms) that the
corresponding specification proposition becomes **provably false** (`¬ ...`).

This complements the build-failure mutation gate in `scripts/check.sh`:
1. `scripts/check.sh` patches each bug directly into a temporary copy of
   `RuleDecision/Spec.lean` and confirms `lake build` fails.
2. This module proves mathematically that *no* proof script can recover the
   theorem under any of these mutants, ruling out brittle-tactic false positives.
-/

@[expose] public section

namespace Capsem.RuleDecision.Mutants

/-- **Mutant M1**: `merge` takes the incoming `requested` decision unconditionally,
    allowing a downstream `Allow` to downgrade a prior `Block`. -/
def mergeMutant_AllowDowngradesBlock (_self requested : SecurityDecisionKind) :
    SecurityDecisionKind :=
  requested

theorem mutant_M1_violates_monotonicity :
    ¬ (∀ a b : SecurityDecisionKind, a ≤ mergeMutant_AllowDowngradesBlock a b) := by
  intro h
  have hbad : SecurityDecisionKind.block ≤
      mergeMutant_AllowDowngradesBlock .block .allow := h .block .allow
  exact absurd hbad (by decide)

/-- **Mutant M2**: `requested_boundary_decision` forgets `NetworkConnect` when
    no rule matches (`rule = none`), returning `Allow` instead of `Block`. -/
def requestedBoundaryDecisionMutant_NetworkConnectAllow
    (rule : Option CompiledSecurityRuleView)
    (kind : RuntimeSecurityEventType) : SecurityDecisionKind :=
  match rule with
  | some r => requestedDecisionForRule r.action
  | none =>
    match kind with
    | .networkProbe => .block
    | _ => .allow

theorem mutant_M2_violates_default_deny_network :
    ¬ (∀ kind : RuntimeSecurityEventType,
        requestedBoundaryDecisionMutant_NetworkConnectAllow none kind = .block ↔
          (kind = .networkConnect ∨ kind = .networkProbe)) := by
  intro h
  have hbad := (h .networkConnect).mpr (Or.inl rfl)
  simp [requestedBoundaryDecisionMutant_NetworkConnectAllow] at hbad

/-- **Mutant M3**: `with_ask_resolution` omits the `action == Ask` guard and checks
    only `ask_id`, letting a stale `ask_id` left behind by `rule_decision.rs:44`
    downgrade an escalated `Block` decision back to `Allow`. -/
def withAskResolutionMutant_IgnoresAction
    (self : SecurityEnforcementDecision)
    (askId : String)
    (status : SecurityAskStatus)
    (reason : Option String) : Except String SecurityEnforcementDecision :=
  if self.askId ≠ some askId then
    .error "mismatch"
  else
    match status with
    | .pending => .error "pending"
    | .approved => .ok { self with action := .allow, reason := reason }
    | .denied => .ok { self with action := .block, reason := reason }

private theorem ite_false_eq {α : Type} {c : Prop} [Decidable c] {a b : α}
    (hnc : ¬c) : (if c then a else b) = b := by
  cases ‹Decidable c› with
  | isTrue hc => exact absurd hc hnc
  | isFalse _ => rfl

theorem mutant_M3_violates_stale_ask_non_downgrade :
    ¬ (∀ (enf : SecurityEnforcementDecision)
         (aid : String) (status : SecurityAskStatus) (reason : Option String),
        enf.action = .block →
        ∀ resolved,
          withAskResolutionMutant_IgnoresAction enf aid status reason ≠ .ok resolved) := by
  intro h
  let enf : SecurityEnforcementDecision :=
    { action := .block, ruleId := some "r1", ruleName := some "ask_r1",
      reason := none, askId := some "ask-123" }
  have hbad := h enf "ask-123" .approved none rfl { enf with action := .allow, reason := none }
  apply hbad
  simp only [enf, withAskResolutionMutant_IgnoresAction]
  exact ite_false_eq (fun hne => hne rfl)

/-- **Mutant M4**: `with_ask_resolution` fails to reject `SecurityAskStatus.pending`,
    treating an unresolved pending ask as `Allow`. -/
def withAskResolutionMutant_AcceptsPending
    (self : SecurityEnforcementDecision)
    (askId : String)
    (status : SecurityAskStatus)
    (reason : Option String) : Except String SecurityEnforcementDecision :=
  match self.action with
  | .ask =>
    if self.askId ≠ some askId then
      .error "mismatch"
    else
      match status with
      | .pending | .approved => .ok { self with action := .allow, reason := reason }
      | .denied => .ok { self with action := .block, reason := reason }
  | .allow | .block => .error "not ask"

theorem mutant_M4_violates_ask_resolution_integrity :
    ¬ (∀ (enf : SecurityEnforcementDecision) (aid : String)
         (status : SecurityAskStatus) (reason : Option String),
        (∃ resolved, withAskResolutionMutant_AcceptsPending enf aid status reason = .ok resolved) ↔
          (enf.action = .ask ∧ enf.askId = some aid ∧ status ≠ .pending)) := by
  intro h
  let enf : SecurityEnforcementDecision :=
    { action := .ask, ruleId := none, ruleName := none,
      reason := none, askId := some "ask-456" }
  have hok : ∃ resolved,
      withAskResolutionMutant_AcceptsPending enf "ask-456" .pending none = .ok resolved := by
    refine ⟨{ enf with action := .allow, reason := none }, ?_⟩
    simp only [enf, withAskResolutionMutant_AcceptsPending]
    exact ite_false_eq (fun hne => hne rfl)
  have hbad := ((h enf "ask-456" .pending none).mp hok).2.2
  exact hbad rfl

/-- **Mutant M5**: `escalateEnforcementForPlugin` only updates `action` (the pre-fix
    `rule_decision.rs` bug), leaving stale `ruleId`/`ruleName`/`reason`/`askId` on
    escalation. -/
def escalateMutant_StaleMetadata
    (decision : SecurityDecisionKind)
    (_boundary : String)
    (enforcement : SecurityEnforcementDecision) : SecurityEnforcementDecision :=
  match decision with
  | .block => { enforcement with action := .block }
  | .ask =>
    match enforcement.action with
    | .allow => { enforcement with action := .ask }
    | .ask | .block => enforcement
  | .allow => enforcement

theorem mutant_M5_violates_escalation_metadata_integrity :
    ¬ (∀ (p : SecurityDecisionKind) (boundary : String) (enf : SecurityEnforcementDecision),
        enf.action < SecurityEnforcementAction.ofDecisionKind p →
        p = .block →
        (escalateMutant_StaleMetadata p boundary enf).ruleId = none) := by
  intro h
  let enf : SecurityEnforcementDecision :=
    { action := .allow, ruleId := some "allow_rule", ruleName := some "allow_rule",
      reason := some "Explicitly allowed", askId := none }
  have hbad := h .block "http.request" enf (by decide) rfl
  simp [escalateMutant_StaleMetadata, enf] at hbad

end Capsem.RuleDecision.Mutants
