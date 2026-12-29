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

/-!
# Capsem `rule_decision.rs` Formal Specification (Pure Lean 4 Model)

Faithful, zero-dependency Lean 4 formalization of Capsem's pure security rule
decision core:

- `crates/capsem-core/src/security_engine/rule_decision.rs` (all 6 functions)
- `crates/capsem-core/src/security_engine/mod.rs`
  (`SecurityDecisionKind::{rank, merge}`, `SecurityDecisionState::request`,
  `SecurityEnforcementAction`,
  `SecurityEnforcementDecision::{allow, is_allowed, with_ask_resolution}`,
  `apply_plugin_decision_to_emission_labelled`,
  `evaluate_security_boundary_with_registry` decision slice)
- `crates/capsem-core/src/security_engine/event_type.rs`
  (`RuntimeSecurityEventType`, all 21 variants)
- `crates/capsem-config/src/security_rule_profile.rs`
  (`SecurityRuleAction`, `SecurityRuleEvaluation::enforcement_rules`)
- `crates/capsem-logger/src/events.rs`
  (`SecurityDecisionStage`, `SecurityAskStatus`)

This file contains **only** the model definitions and human-auditable top-level
specification propositions (`Prop`). All proofs live in `RuleDecision/Proofs.lean`.
-/

@[expose] public section

namespace Capsem.RuleDecision

/-- Mirrors `capsem_config::SecurityRuleAction` (`security_rule_profile.rs:214-222`). -/
inductive SecurityRuleAction where
  | allow
  | ask
  | block
  | preprocess
  | rewrite
  | postprocess
  deriving Repr, DecidableEq, BEq

/-- Mirrors `capsem_logger::SecurityDecisionStage` (`events.rs:118-124`),
    imported as `LoggedSecurityDecisionStage` in `security_engine/mod.rs:6`. -/
inductive LoggedSecurityDecisionStage where
  | preprocess
  | rule
  | rewrite
  | postprocess
  | askResolution
  deriving Repr, DecidableEq, BEq

/-- Mirrors `capsem_core::security_engine::RuntimeSecurityEventType`
    (`event_type.rs:51-75`, all 21 variants in source order). -/
inductive RuntimeSecurityEventType where
  | networkConnect
  | networkConnectResult
  | networkClose
  | networkLifecycle
  | networkProbe
  | networkProbeResult
  | httpRequest
  | modelCall
  | mcpToolCall
  | mcpToolList
  | mcpEvent
  | dnsQuery
  | fileEvent
  | fileImport
  | fileExport
  | processExec
  | processExecComplete
  | processAudit
  | credentialSubstitution
  | securityRule
  | securityAsk
  deriving Repr, DecidableEq, BEq

namespace RuntimeSecurityEventType

/-- Mirrors `RuntimeSecurityEventType::as_str` (`event_type.rs`). -/
def asStr : RuntimeSecurityEventType → String
  | .networkConnect => "network.connect"
  | .networkConnectResult => "network.connect_result"
  | .networkClose => "network.close"
  | .networkLifecycle => "network.lifecycle"
  | .networkProbe => "network.probe"
  | .networkProbeResult => "network.probe_result"
  | .httpRequest => "http.request"
  | .modelCall => "model.call"
  | .mcpToolCall => "mcp.tool_call"
  | .mcpToolList => "mcp.tool_list"
  | .mcpEvent => "mcp.event"
  | .dnsQuery => "dns.query"
  | .fileEvent => "file.event"
  | .fileImport => "file.import"
  | .fileExport => "file.export"
  | .processExec => "process.exec"
  | .processExecComplete => "process.exec_complete"
  | .processAudit => "process.audit"
  | .credentialSubstitution => "credential.substitution"
  | .securityRule => "security.rule"
  | .securityAsk => "security.ask"

end RuntimeSecurityEventType

/-- Mirrors `capsem_core::security_engine::SecurityDecisionKind` (`mod.rs:790-820`). -/
inductive SecurityDecisionKind where
  | allow
  | ask
  | block
  deriving Repr, DecidableEq, BEq

namespace SecurityDecisionKind

/-- Mirrors `SecurityDecisionKind::rank` (`mod.rs:805-811`). -/
def rank : SecurityDecisionKind → Nat
  | .allow => 0
  | .ask => 1
  | .block => 2

/-- Escalation order `Allow < Ask < Block`. -/
instance : LE SecurityDecisionKind where
  le a b := a.rank ≤ b.rank

instance : LT SecurityDecisionKind where
  lt a b := a.rank < b.rank

instance (a b : SecurityDecisionKind) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.rank ≤ b.rank))

instance (a b : SecurityDecisionKind) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.rank < b.rank))

/-- Mirrors `SecurityDecisionKind::merge` (`mod.rs:813-819`). -/
def merge (self requested : SecurityDecisionKind) : SecurityDecisionKind :=
  if self.rank ≥ requested.rank then self else requested

end SecurityDecisionKind

/-- Mirrors `capsem_core::security_engine::SecurityDecisionState` (`mod.rs:833-851`). -/
structure SecurityDecisionState where
  effective : SecurityDecisionKind := .allow
  deriving Repr, DecidableEq, BEq

namespace SecurityDecisionState

/-- Mirrors `Default::default` (`mod.rs:837-843`). -/
def init : SecurityDecisionState :=
  { effective := .allow }

/-- Mirrors `SecurityDecisionState::request(&mut self, requested)` (`mod.rs:846-850`).
    Returns `(previous, effective, updated_state)`. -/
def request (self : SecurityDecisionState) (requested : SecurityDecisionKind) :
    SecurityDecisionKind × SecurityDecisionKind × SecurityDecisionState :=
  let previous := self.effective
  let next := self.effective.merge requested
  (previous, next, { effective := next })

/-- Apply a sequence of rule/plugin decision requests left-to-right. -/
def requestMany (self : SecurityDecisionState) :
    List SecurityDecisionKind → SecurityDecisionState
  | [] => self
  | r :: rs => (self.request r).2.2.requestMany rs

end SecurityDecisionState

/-- Mirrors `capsem_core::security_engine::SecurityEnforcementAction` (`mod.rs:595-599`). -/
inductive SecurityEnforcementAction where
  | allow
  | ask
  | block
  deriving Repr, DecidableEq, BEq

namespace SecurityEnforcementAction

def rank : SecurityEnforcementAction → Nat
  | .allow => 0
  | .ask => 1
  | .block => 2

instance : LE SecurityEnforcementAction where
  le a b := a.rank ≤ b.rank

instance : LT SecurityEnforcementAction where
  lt a b := a.rank < b.rank

instance (a b : SecurityEnforcementAction) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.rank ≤ b.rank))

instance (a b : SecurityEnforcementAction) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.rank < b.rank))

def ofDecisionKind : SecurityDecisionKind → SecurityEnforcementAction
  | .allow => .allow
  | .ask => .ask
  | .block => .block

def toDecisionKind : SecurityEnforcementAction → SecurityDecisionKind
  | .allow => .allow
  | .ask => .ask
  | .block => .block

end SecurityEnforcementAction

/-- Mirrors `capsem_logger::SecurityAskStatus` (`events.rs:300-304`),
    which `SecurityEnforcementDecision::with_ask_resolution` consumes. -/
inductive SecurityAskStatus where
  | pending
  | approved
  | denied
  deriving Repr, DecidableEq, BEq

/-- Mirrors `capsem_core::security_engine::SecurityEnforcementDecision` (`mod.rs:536-592`).
    `SecurityEventId` is modeled by its canonical string representation (`as_str()`). -/
structure SecurityEnforcementDecision where
  action : SecurityEnforcementAction
  ruleId : Option String
  ruleName : Option String
  reason : Option String
  askId : Option String
  deriving Repr, DecidableEq, BEq

namespace SecurityEnforcementDecision

/-- Mirrors `SecurityEnforcementDecision::allow` (`mod.rs:545-553`). -/
def allow : SecurityEnforcementDecision :=
  { action := .allow
    ruleId := none
    ruleName := none
    reason := none
    askId := none }

/-- Mirrors `SecurityEnforcementDecision::is_allowed` (`mod.rs:555-557`). -/
def isAllowed (self : SecurityEnforcementDecision) : Bool :=
  match self.action with
  | .allow => true
  | .ask | .block => false

/-- Mirrors `SecurityEnforcementDecision::with_ask_resolution` (`mod.rs:561-591`). -/
def withAskResolution
    (self : SecurityEnforcementDecision)
    (askId : String)
    (status : SecurityAskStatus)
    (reason : Option String) : Except String SecurityEnforcementDecision :=
  match self.action with
  | .ask =>
    if self.askId ≠ some askId then
      .error s!"ask resolution '{askId}' does not match enforcement ask id"
    else
      match status with
      | .pending =>
        .error s!"ask '{askId}' is still pending"
      | .approved =>
        .ok {
          action := .allow
          ruleId := self.ruleId
          ruleName := self.ruleName
          reason := match reason with | some r => some r | none => self.reason
          askId := self.askId
        }
      | .denied =>
        .ok {
          action := .block
          ruleId := self.ruleId
          ruleName := self.ruleName
          reason := match reason with | some r => some r | none => self.reason
          askId := self.askId
        }
  | .allow | .block =>
    .error "only ask enforcement decisions can consume ask resolutions"

end SecurityEnforcementDecision

/-- Projection of `capsem_config::CompiledSecurityRule` (`security_rule_profile.rs:365-381`)
    retaining every field read by `rule_decision.rs`. -/
structure CompiledSecurityRuleView where
  ruleId : String
  name : String
  action : SecurityRuleAction
  reason : Option String
  deriving Repr, DecidableEq, BEq

/-- Projection of `capsem_config::SecurityRuleEvaluation` (`security_rule_profile.rs:389-391`). -/
structure SecurityRuleEvaluationView where
  matchedRules : List CompiledSecurityRuleView
  deriving Repr, DecidableEq, BEq

namespace SecurityRuleEvaluationView

/-- Mirrors `SecurityRuleEvaluation::enforcement_rules` (`security_rule_profile.rs:672-683`). -/
def enforcementRules (self : SecurityRuleEvaluationView) : List CompiledSecurityRuleView :=
  self.matchedRules.filter fun rule =>
    match rule.action with
    | .allow | .ask | .block => true
    | .preprocess | .rewrite | .postprocess => false

end SecurityRuleEvaluationView

/-- Projection of `capsem_core::security_engine::SecurityEvent` (`mod.rs:885-908`)
    retaining every field read or mutated by `rule_decision.rs`. -/
structure SecurityEventView where
  eventType : RuntimeSecurityEventType
  decision : SecurityDecisionState
  deriving Repr, DecidableEq, BEq

namespace SecurityEventView

/-- Mirrors `SecurityEvent::request_decision` (`mod.rs:1076-1081`). -/
def requestDecision (self : SecurityEventView) (requested : SecurityDecisionKind) :
    SecurityDecisionKind × SecurityDecisionKind × SecurityEventView :=
  let (prev, eff, nextDecision) := self.decision.request requested
  (prev, eff, { self with decision := nextDecision })

end SecurityEventView

/-! ### Functions from `crates/capsem-core/src/security_engine/rule_decision.rs` -/

/-- Mirrors `requested_decision_for_rule` (`rule_decision.rs:5-14`). -/
def requestedDecisionForRule (action : SecurityRuleAction) : SecurityDecisionKind :=
  match action with
  | .allow | .preprocess | .rewrite | .postprocess => .allow
  | .ask => .ask
  | .block => .block

/-- Mirrors `decision_stage_for_rule` (`rule_decision.rs:16-25`). -/
def decisionStageForRule (action : SecurityRuleAction) : LoggedSecurityDecisionStage :=
  match action with
  | .preprocess => .preprocess
  | .rewrite => .rewrite
  | .postprocess => .postprocess
  | .allow | .ask | .block => .rule

/-- Mirrors `selected_enforcement_rule` (`rule_decision.rs:27-31`). -/
def selectedEnforcementRule (evaluation : SecurityRuleEvaluationView) :
    Option CompiledSecurityRuleView :=
  evaluation.enforcementRules.head?

/-- Mirrors unmodified `upstream-main` `apply_event_decision_to_enforcement`
    (`rule_decision.rs:39-52`), which updates only `enforcement.action` and
    leaves `ruleId`, `ruleName`, `reason`, and `askId` untouched. -/
def applyEventDecisionActionOnly
    (event : SecurityEventView)
    (enforcement : SecurityEnforcementDecision) : SecurityEnforcementDecision :=
  match event.decision.effective with
  | .block => { enforcement with action := .block }
  | .ask =>
    match enforcement.action with
    | .allow => { enforcement with action := .ask }
    | .ask | .block => enforcement
  | .allow => enforcement

/-- Mirrors `escalate_enforcement_for_plugin` (`rule_decision.rs`).
    Only mutates metadata on an actual escalation (`Allow -> Ask`, `Allow -> Block`,
    `Ask -> Block`): `Block` escalations clear stale `ruleId`, `ruleName`, and `askId`;
    `Allow -> Ask` clears `askId` while keeping `ruleId` and `ruleName` so proxy/MCP
    approval prompts can still resolve the matched rule. Both transitions update
    `reason` to attribute the plugin decision for `boundary`. Non-escalating calls
    (including `Block + Block`, `Block + Ask`, `Ask + Ask`, or `Allow`) preserve
    existing metadata untouched. -/
def escalateEnforcementForPlugin
    (decision : SecurityDecisionKind)
    (boundary : String)
    (enforcement : SecurityEnforcementDecision) : SecurityEnforcementDecision :=
  match decision with
  | .allow => enforcement
  | .ask =>
    match enforcement.action with
    | .allow =>
      { action := .ask
        ruleId := enforcement.ruleId
        ruleName := enforcement.ruleName
        reason := some s!"{boundary} requires plugin approval"
        askId := none }
    | .ask | .block => enforcement
  | .block =>
    match enforcement.action with
    | .allow | .ask =>
      { action := .block
        ruleId := none
        ruleName := none
        reason := some s!"{boundary} blocked by plugin"
        askId := none }
    | .block => enforcement

/-- Mirrors `apply_event_decision_to_enforcement` (`rule_decision.rs`). -/
def applyEventDecisionToEnforcement
    (event : SecurityEventView)
    (enforcement : SecurityEnforcementDecision) : SecurityEnforcementDecision :=
  escalateEnforcementForPlugin event.decision.effective event.eventType.asStr enforcement

/-- Mirrors `requested_boundary_decision` (`rule_decision.rs:54-69`). -/
def requestedBoundaryDecision
    (rule : Option CompiledSecurityRuleView)
    (kind : RuntimeSecurityEventType) : SecurityDecisionKind :=
  match rule with
  | some r => requestedDecisionForRule r.action
  | none =>
    match kind with
    | .networkConnect | .networkProbe => .block
    | _ => .allow

/-- Mirrors `security_enforcement_decision` (`rule_decision.rs:71-98`).
    Returns `(enforcement, updated_event)` modeling the `&mut SecurityEvent` parameter. -/
def securityEnforcementDecision
    (rule : Option CompiledSecurityRuleView)
    (event : SecurityEventView) : SecurityEnforcementDecision × SecurityEventView :=
  match rule with
  | none =>
    let decision := SecurityEnforcementDecision.allow
    if requestedBoundaryDecision none event.eventType = .block then
      let (_, _, event') := event.requestDecision .block
      ( { decision with
          action := .block
          reason := some "network operation requires an explicit allow rule" },
        event' )
    else
      (decision, event)
  | some r =>
    let action : SecurityEnforcementAction :=
      match r.action with
      | .allow => .allow
      | .ask => .ask
      | .block => .block
      | .preprocess | .rewrite | .postprocess => .allow
    ( { action := action
        ruleId := some r.ruleId
        ruleName := some r.name
        reason := r.reason
        askId := none },
      event )

/-- Mirrors `apply_plugin_decision_to_emission_labelled` (`mod.rs`), delegating
    to the same `escalate_enforcement_for_plugin` contract as `rule_decision.rs`. -/
def applyPluginDecisionToEnforcementLabelled
    (pluginDecision : SecurityDecisionKind)
    (boundary : String)
    (enforcement : SecurityEnforcementDecision) : SecurityEnforcementDecision :=
  escalateEnforcementForPlugin pluginDecision boundary enforcement

/-- Parameterized decision pipeline from `evaluate_security_boundary_with_registry`
    (`mod.rs:722-736`): preprocess plugin decisions -> matched rule selection &
    decision request -> enforcement synthesis -> `applyStep` -> postprocess
    plugin decisions -> `applyStep`. -/
def evaluateBoundaryDecisionWith
    (applyStep : SecurityEventView → SecurityEnforcementDecision → SecurityEnforcementDecision)
    (evaluation : SecurityRuleEvaluationView)
    (prePluginRequests postPluginRequests : List SecurityDecisionKind)
    (event : SecurityEventView) : SecurityEnforcementDecision × SecurityEventView :=
  let event1 : SecurityEventView :=
    { event with decision := event.decision.requestMany prePluginRequests }
  let selectedRule := selectedEnforcementRule evaluation
  let (_, _, event2) :=
    event1.requestDecision (requestedBoundaryDecision selectedRule event1.eventType)
  let (enf0, event3) := securityEnforcementDecision selectedRule event2
  let enf1 := applyStep event3 enf0
  let event4 : SecurityEventView :=
    { event3 with decision := event3.decision.requestMany postPluginRequests }
  let enf2 := applyStep event4 enf1
  (enf2, event4)

/-- Boundary decision pipeline using unmodified `upstream-main`
    action-only escalation (`applyEventDecisionActionOnly`). -/
def evaluateBoundaryDecisionUpstream
    (evaluation : SecurityRuleEvaluationView)
    (prePluginRequests postPluginRequests : List SecurityDecisionKind)
    (event : SecurityEventView) : SecurityEnforcementDecision × SecurityEventView :=
  evaluateBoundaryDecisionWith applyEventDecisionActionOnly
    evaluation prePluginRequests postPluginRequests event

/-- Boundary decision pipeline using plugin-escalation metadata clearing
    (`applyEventDecisionToEnforcement`). -/
def evaluateBoundaryDecision
    (evaluation : SecurityRuleEvaluationView)
    (prePluginRequests postPluginRequests : List SecurityDecisionKind)
    (event : SecurityEventView) : SecurityEnforcementDecision × SecurityEventView :=
  evaluateBoundaryDecisionWith applyEventDecisionToEnforcement
    evaluation prePluginRequests postPluginRequests event

/-! ### Top-Level Human-Auditable Specification Propositions -/

/-- **Theorem 1 (Escalate-Only Decision Lattice Monotonicity)**:
    `SecurityDecisionKind::merge`, `SecurityDecisionState::request`,
    `apply_event_decision_to_enforcement`, and
    `apply_plugin_decision_to_emission_labelled` are all monotone on
    `Allow < Ask < Block`: no rule or plugin transition can ever downgrade
    `Block` to `Ask`/`Allow` or `Ask` to `Allow`. -/
def Spec_EscalateOnlyLattice : Prop :=
  -- (1a) `merge` is monotone in both arguments and never downgrades Block or Ask
  (∀ a b : SecurityDecisionKind,
    a ≤ a.merge b ∧ b ≤ a.merge b) ∧
  (∀ b : SecurityDecisionKind,
    SecurityDecisionKind.block.merge b = .block ∧
    SecurityDecisionKind.ask.merge b ≠ .allow) ∧
  -- (1b) `SecurityDecisionState::request` is monotone and preserves `previous`
  (∀ (st : SecurityDecisionState) (req : SecurityDecisionKind),
    let (prev, eff, st') := st.request req
    prev = st.effective ∧ st'.effective = eff ∧ st.effective ≤ eff ∧ req ≤ eff) ∧
  -- (1c) `apply_event_decision_to_enforcement` is monotone in both inputs
  (∀ (ev : SecurityEventView) (enf : SecurityEnforcementDecision),
    let enf' := applyEventDecisionToEnforcement ev enf
    enf.action ≤ enf'.action ∧
    SecurityEnforcementAction.ofDecisionKind ev.decision.effective ≤ enf'.action) ∧
  -- (1d) `apply_plugin_decision_to_emission_labelled` is monotone in both inputs
  (∀ (p : SecurityDecisionKind) (boundary : String) (enf : SecurityEnforcementDecision),
    let enf' := applyPluginDecisionToEnforcementLabelled p boundary enf
    enf.action ≤ enf'.action ∧
    SecurityEnforcementAction.ofDecisionKind p ≤ enf'.action)

/-- **Theorem 2 (Default-Deny Network Boundary)**:
    When no enforcement rule matches (`rule = none`) and the event is
    `NetworkConnect` or `NetworkProbe`:
    - `requested_boundary_decision` returns `Block`,
    - `security_enforcement_decision` returns `SecurityEnforcementAction::Block`
      (not allowed, `askId = none`) and escalates `event.decision.effective` to `Block`,
    - even across arbitrary pre/post plugin requests in the boundary pipeline,
      the final enforcement action and `event.decision.effective` remain `Block`. -/
def Spec_DefaultDenyNetworkBoundary : Prop :=
  -- (2a) Exact boundary rule characterization
  (∀ kind : RuntimeSecurityEventType,
    requestedBoundaryDecision none kind = .block ↔
      (kind = .networkConnect ∨ kind = .networkProbe)) ∧
  -- (2b) `security_enforcement_decision` blocks and escalates event state
  (∀ ev : SecurityEventView,
    (ev.eventType = .networkConnect ∨ ev.eventType = .networkProbe) →
    let (enf, ev') := securityEnforcementDecision none ev
    enf.action = .block ∧
    enf.isAllowed = false ∧
    enf.askId = none ∧
    ev'.decision.effective = .block) ∧
  -- (2c) End-to-end boundary pipeline cannot be downgraded by plugins when no rule matches
  (∀ (eval : SecurityRuleEvaluationView)
     (preReqs postReqs : List SecurityDecisionKind)
     (ev : SecurityEventView),
    selectedEnforcementRule eval = none →
    (ev.eventType = .networkConnect ∨ ev.eventType = .networkProbe) →
    let (enf, ev') := evaluateBoundaryDecision eval preReqs postReqs ev
    enf.action = .block ∧
    enf.isAllowed = false ∧
    ev'.decision.effective = .block)

/-- **Theorem 3 (Ask-Resolution Integrity & Escalation Ask-Clearing Defense-in-Depth)**:
    - `with_ask_resolution` succeeds iff `action == Ask`, `ask_id` matches, and
      `status != Pending`;
    - `Approved` transitions to `Allow`, `Denied` transitions to `Block`;
    - Freshly created enforcement decisions carry `ask_id = None`;
    - Escalating a non-`Block` decision to `Block` via either
      `apply_event_decision_to_enforcement` or
      `apply_plugin_decision_to_emission_labelled` clears `ask_id = None` AND
      `with_ask_resolution` rejects every resolution attempt (and even on a
      synthetic `Block` decision carrying a stale `ask_id`, `with_ask_resolution`
      still rejects every resolution attempt). -/
def Spec_AskResolutionIntegrity : Prop :=
  -- (3a) Exact success characterization
  (∀ (enf : SecurityEnforcementDecision) (aid : String)
     (status : SecurityAskStatus) (reason : Option String),
    (∃ resolved, enf.withAskResolution aid status reason = .ok resolved) ↔
      (enf.action = .ask ∧ enf.askId = some aid ∧ status ≠ .pending)) ∧
  -- (3b) Approved -> Allow, Denied -> Block
  (∀ (enf resolved : SecurityEnforcementDecision) (aid : String)
     (reason : Option String),
    enf.withAskResolution aid .approved reason = .ok resolved →
    resolved.action = .allow ∧ resolved.askId = some aid) ∧
  (∀ (enf resolved : SecurityEnforcementDecision) (aid : String)
     (reason : Option String),
    enf.withAskResolution aid .denied reason = .ok resolved →
    resolved.action = .block ∧ resolved.isAllowed = false ∧ resolved.askId = some aid) ∧
  -- (3c) Escalating a non-Block decision to Block clears ask_id and rejects resolution
  (∀ (ev : SecurityEventView) (enf : SecurityEnforcementDecision)
     (aid : String) (status : SecurityAskStatus) (reason : Option String),
    ev.decision.effective = .block →
    enf.action ≠ .block →
    let escalated := applyEventDecisionToEnforcement ev enf
    escalated.askId = none ∧
    ∀ resolved, escalated.withAskResolution aid status reason ≠ .ok resolved) ∧
  -- (3d) Same ask_id clearing & rejection for plugin escalation
  (∀ (boundary : String) (enf : SecurityEnforcementDecision)
     (aid : String) (status : SecurityAskStatus) (reason : Option String),
    enf.action ≠ .block →
    let escalated := applyPluginDecisionToEnforcementLabelled .block boundary enf
    escalated.askId = none ∧
    ∀ resolved, escalated.withAskResolution aid status reason ≠ .ok resolved) ∧
  -- (3e) Defense-in-depth: even a synthetic Block decision with a stale ask_id rejects resolution
  (∀ (enf : SecurityEnforcementDecision)
     (aid : String) (status : SecurityAskStatus) (reason : Option String),
    enf.action = .block →
    ∀ resolved, enf.withAskResolution aid status reason ≠ .ok resolved)

/-- **Theorem 4 (Plugin-Escalation Metadata Integrity)**:
    - (4a) On an actual escalation (`Allow -> Ask`, `Allow -> Block`, `Ask -> Block`),
      both `apply_event_decision_to_enforcement` and
      `apply_plugin_decision_to_emission_labelled` clear `ask_id`, clear stale `rule_id`
      and `rule_name` on `Block` escalations while retaining them on `Allow -> Ask`
      (so approval enforcement can still resolve the matched rule), and set a
      plugin-attributed `reason`.
    - (4b) On non-escalating calls (`decision ≤ enf.action`, including `Block + Block`,
      `Block + Ask`, `Ask + Ask`, and `* + Allow`), both functions leave `enf`
      completely untouched — never clobbering a blocking rule's `rule_id`, `rule_name`,
      or `reason` (or default-deny network reason). -/
def Spec_PluginEscalationMetadataIntegrity : Prop :=
  -- (4a) Actual escalation updates reason, clears askId, and clears rule identity on Block
  (∀ (ev : SecurityEventView) (enf : SecurityEnforcementDecision),
    enf.action < SecurityEnforcementAction.ofDecisionKind ev.decision.effective →
    let out := applyEventDecisionToEnforcement ev enf
    out.action = SecurityEnforcementAction.ofDecisionKind ev.decision.effective ∧
    out.ruleId = (match ev.decision.effective with | .ask => enf.ruleId | .block | .allow => none) ∧
    out.ruleName = (match ev.decision.effective with | .ask => enf.ruleName | .block | .allow => none) ∧
    out.askId = none ∧
    out.reason = some (match ev.decision.effective with
      | .ask => s!"{ev.eventType.asStr} requires plugin approval"
      | .block => s!"{ev.eventType.asStr} blocked by plugin"
      | .allow => "")) ∧
  (∀ (p : SecurityDecisionKind) (boundary : String) (enf : SecurityEnforcementDecision),
    enf.action < SecurityEnforcementAction.ofDecisionKind p →
    let out := applyPluginDecisionToEnforcementLabelled p boundary enf
    out.action = SecurityEnforcementAction.ofDecisionKind p ∧
    out.ruleId = (match p with | .ask => enf.ruleId | .block | .allow => none) ∧
    out.ruleName = (match p with | .ask => enf.ruleName | .block | .allow => none) ∧
    out.askId = none ∧
    out.reason = some (match p with
      | .ask => s!"{boundary} requires plugin approval"
      | .block => s!"{boundary} blocked by plugin"
      | .allow => "")) ∧
  -- (4b) Non-escalation preserves existing rule metadata untouched
  (∀ (ev : SecurityEventView) (enf : SecurityEnforcementDecision),
    SecurityEnforcementAction.ofDecisionKind ev.decision.effective ≤ enf.action →
    applyEventDecisionToEnforcement ev enf = enf) ∧
  (∀ (p : SecurityDecisionKind) (boundary : String) (enf : SecurityEnforcementDecision),
    SecurityEnforcementAction.ofDecisionKind p ≤ enf.action →
    applyPluginDecisionToEnforcementLabelled p boundary enf = enf)

end Capsem.RuleDecision
