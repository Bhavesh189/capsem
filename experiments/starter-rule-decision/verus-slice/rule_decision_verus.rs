// Copyright 2026 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Verus counterpart for the Week-1 feasibility comparison against Lean 4 / Aeneas.
//!
//! Run with:
//!   verus rule_decision_verus.rs
//!
//! To confirm anti-vacuity (mutant kill check), pass `--cfg mutant_allow_downgrades`:
//!   verus --cfg mutant_allow_downgrades rule_decision_verus.rs

use vstd::prelude::*;

verus! {

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SecurityRuleAction {
    Allow,
    Ask,
    Block,
    Preprocess,
    Rewrite,
    Postprocess,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum RuntimeSecurityEventType {
    NetworkConnect,
    NetworkConnectResult,
    NetworkClose,
    NetworkLifecycle,
    NetworkProbe,
    NetworkProbeResult,
    HttpRequest,
    ModelCall,
    McpToolCall,
    McpToolList,
    McpEvent,
    DnsQuery,
    FileEvent,
    FileImport,
    FileExport,
    ProcessExec,
    ProcessExecComplete,
    ProcessAudit,
    CredentialSubstitution,
    SecurityRule,
    SecurityAsk,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SecurityDecisionKind {
    Allow,
    Ask,
    Block,
}

pub open spec fn decision_rank(d: SecurityDecisionKind) -> nat {
    match d {
        SecurityDecisionKind::Allow => 0,
        SecurityDecisionKind::Ask => 1,
        SecurityDecisionKind::Block => 2,
    }
}

pub open spec fn is_network_boundary(k: RuntimeSecurityEventType) -> bool {
    matches!(k, RuntimeSecurityEventType::NetworkConnect | RuntimeSecurityEventType::NetworkProbe)
}

impl SecurityDecisionKind {
    pub fn rank(self) -> (r: u8)
        ensures r as nat == decision_rank(self),
    {
        match self {
            SecurityDecisionKind::Allow => 0,
            SecurityDecisionKind::Ask => 1,
            SecurityDecisionKind::Block => 2,
        }
    }

    pub fn merge(self, requested: Self) -> (out: Self)
        ensures
            decision_rank(self) <= decision_rank(out),
            decision_rank(requested) <= decision_rank(out),
            self == SecurityDecisionKind::Block ==> out == SecurityDecisionKind::Block,
            self == SecurityDecisionKind::Ask ==> out != SecurityDecisionKind::Allow,
    {
        #[cfg(mutant_allow_downgrades)]
        {
            requested
        }
        #[cfg(not(mutant_allow_downgrades))]
        {
            if self.rank() >= requested.rank() {
                self
            } else {
                requested
            }
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct SecurityDecisionState {
    pub effective: SecurityDecisionKind,
}

impl SecurityDecisionState {
    pub fn request(&mut self, requested: SecurityDecisionKind) -> (out: (SecurityDecisionKind, SecurityDecisionKind))
        ensures
            out.0 == old(self).effective,
            out.1 == final(self).effective,
            decision_rank(old(self).effective) <= decision_rank(final(self).effective),
            decision_rank(requested) <= decision_rank(final(self).effective),
            old(self).effective == SecurityDecisionKind::Block ==> final(self).effective == SecurityDecisionKind::Block,
    {
        let previous = self.effective;
        self.effective = self.effective.merge(requested);
        (previous, self.effective)
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SecurityEnforcementAction {
    Allow,
    Ask,
    Block,
}

pub open spec fn enforcement_rank(a: SecurityEnforcementAction) -> nat {
    match a {
        SecurityEnforcementAction::Allow => 0,
        SecurityEnforcementAction::Ask => 1,
        SecurityEnforcementAction::Block => 2,
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SecurityAskStatus {
    Pending,
    Approved,
    Denied,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SecurityActionError {
    NotAnAskDecision,
    AskIdMismatch,
    AskStillPending,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum EnforcementReason {
    NetworkRequiresExplicitAllow,
    RuleReason(u64),
    PluginApprovalRequired,
    PluginBlocked,
    ResolutionReason(u64),
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct SecurityEnforcementDecision {
    pub action: SecurityEnforcementAction,
    pub rule_id: Option<u64>,
    pub rule_name: Option<u64>,
    pub reason: Option<EnforcementReason>,
    pub ask_id: Option<u64>,
}

impl SecurityEnforcementDecision {
    pub fn allow() -> (out: Self)
        ensures
            out.action == SecurityEnforcementAction::Allow,
            out.rule_id.is_none(),
            out.rule_name.is_none(),
            out.reason.is_none(),
            out.ask_id.is_none(),
    {
        Self {
            action: SecurityEnforcementAction::Allow,
            rule_id: None,
            rule_name: None,
            reason: None,
            ask_id: None,
        }
    }

    pub fn with_ask_resolution(
        &self,
        ask_id: u64,
        status: SecurityAskStatus,
    ) -> (out: Result<Self, SecurityActionError>)
        ensures
            out.is_ok() <==> (
                self.action == SecurityEnforcementAction::Ask
                && self.ask_id == Some(ask_id)
                && status != SecurityAskStatus::Pending
            ),
            out.is_ok() && status == SecurityAskStatus::Approved
                ==> out->Ok_0.action == SecurityEnforcementAction::Allow,
            out.is_ok() && status == SecurityAskStatus::Denied
                ==> out->Ok_0.action == SecurityEnforcementAction::Block,
    {
        match self.action {
            SecurityEnforcementAction::Ask => {}
            SecurityEnforcementAction::Allow | SecurityEnforcementAction::Block => {
                return Err(SecurityActionError::NotAnAskDecision);
            }
        }
        match self.ask_id {
            Some(current) if current == ask_id => {}
            _ => return Err(SecurityActionError::AskIdMismatch),
        }
        let action = match status {
            SecurityAskStatus::Pending => return Err(SecurityActionError::AskStillPending),
            SecurityAskStatus::Approved => SecurityEnforcementAction::Allow,
            SecurityAskStatus::Denied => SecurityEnforcementAction::Block,
        };
        Ok(Self {
            action,
            rule_id: self.rule_id,
            rule_name: self.rule_name,
            reason: self.reason,
            ask_id: self.ask_id,
        })
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CompiledSecurityRuleView {
    pub rule_id: u64,
    pub name: u64,
    pub action: SecurityRuleAction,
    pub reason: Option<EnforcementReason>,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct SecurityEventView {
    pub event_type: RuntimeSecurityEventType,
    pub decision: SecurityDecisionState,
}

pub fn requested_decision_for_rule(action: SecurityRuleAction) -> (out: SecurityDecisionKind)
    ensures
        action == SecurityRuleAction::Block ==> out == SecurityDecisionKind::Block,
        action == SecurityRuleAction::Ask ==> out == SecurityDecisionKind::Ask,
{
    match action {
        SecurityRuleAction::Allow
        | SecurityRuleAction::Preprocess
        | SecurityRuleAction::Rewrite
        | SecurityRuleAction::Postprocess => SecurityDecisionKind::Allow,
        SecurityRuleAction::Ask => SecurityDecisionKind::Ask,
        SecurityRuleAction::Block => SecurityDecisionKind::Block,
    }
}

pub fn apply_event_decision_to_enforcement(
    event: &SecurityEventView,
    enforcement: &mut SecurityEnforcementDecision,
)
    ensures
        enforcement_rank(old(enforcement).action) <= enforcement_rank(final(enforcement).action),
        decision_rank(event.decision.effective) <= enforcement_rank(final(enforcement).action),
        event.decision.effective == SecurityDecisionKind::Block
            ==> final(enforcement).action == SecurityEnforcementAction::Block,
        // Metadata integrity on actual escalation (strictly higher decision rank):
        // Block escalations clear stale rule_id/rule_name; Allow -> Ask retains them
        // so approval enforcement can still resolve the matched rule.
        decision_rank(event.decision.effective) > enforcement_rank(old(enforcement).action) ==> (
            final(enforcement).ask_id.is_none()
            && (event.decision.effective == SecurityDecisionKind::Block ==> (
                final(enforcement).rule_id.is_none()
                && final(enforcement).rule_name.is_none()
                && final(enforcement).reason == Some(EnforcementReason::PluginBlocked)
            ))
            && (event.decision.effective == SecurityDecisionKind::Ask ==> (
                final(enforcement).rule_id == old(enforcement).rule_id
                && final(enforcement).rule_name == old(enforcement).rule_name
                && final(enforcement).reason == Some(EnforcementReason::PluginApprovalRequired)
            ))
        ),
        // Non-escalation preserves all existing rule metadata untouched:
        decision_rank(event.decision.effective) <= enforcement_rank(old(enforcement).action)
            ==> *final(enforcement) == *old(enforcement),
{
    #[cfg(mutant_stale_metadata)]
    {
        match event.decision.effective {
            SecurityDecisionKind::Block => enforcement.action = SecurityEnforcementAction::Block,
            SecurityDecisionKind::Ask => {
                if let SecurityEnforcementAction::Allow = enforcement.action {
                    enforcement.action = SecurityEnforcementAction::Ask;
                }
            }
            SecurityDecisionKind::Allow => {}
        }
    }
    #[cfg(not(mutant_stale_metadata))]
    {
        match event.decision.effective {
            SecurityDecisionKind::Block => match enforcement.action {
                SecurityEnforcementAction::Allow | SecurityEnforcementAction::Ask => {
                    enforcement.action = SecurityEnforcementAction::Block;
                    enforcement.rule_id = None;
                    enforcement.rule_name = None;
                    enforcement.ask_id = None;
                    enforcement.reason = Some(EnforcementReason::PluginBlocked);
                }
                SecurityEnforcementAction::Block => {}
            },
            SecurityDecisionKind::Ask => {
                if let SecurityEnforcementAction::Allow = enforcement.action {
                    enforcement.action = SecurityEnforcementAction::Ask;
                    enforcement.ask_id = None;
                    enforcement.reason = Some(EnforcementReason::PluginApprovalRequired);
                }
            }
            SecurityDecisionKind::Allow => {}
        }
    }
}

pub fn requested_boundary_decision(
    rule: Option<&CompiledSecurityRuleView>,
    kind: RuntimeSecurityEventType,
) -> (out: SecurityDecisionKind)
    ensures
        rule.is_none() ==> (out == SecurityDecisionKind::Block <==> is_network_boundary(kind)),
{
    match rule {
        Some(r) => requested_decision_for_rule(r.action),
        None => match kind {
            RuntimeSecurityEventType::NetworkConnect | RuntimeSecurityEventType::NetworkProbe => {
                SecurityDecisionKind::Block
            }
            _ => SecurityDecisionKind::Allow,
        },
    }
}

pub fn security_enforcement_decision(
    rule: Option<&CompiledSecurityRuleView>,
    event: &mut SecurityEventView,
) -> (out: SecurityEnforcementDecision)
    ensures
        out.ask_id.is_none(),
        decision_rank(old(event).decision.effective) <= decision_rank(final(event).decision.effective),
        (rule.is_none() && is_network_boundary(old(event).event_type)) ==> (
            out.action == SecurityEnforcementAction::Block
            && out.reason == Some(EnforcementReason::NetworkRequiresExplicitAllow)
            && final(event).decision.effective == SecurityDecisionKind::Block
        ),
{
    match rule {
        None => {
            let mut decision = SecurityEnforcementDecision::allow();
            if let SecurityDecisionKind::Block = requested_boundary_decision(None, event.event_type) {
                let _ = event.decision.request(SecurityDecisionKind::Block);
                decision.action = SecurityEnforcementAction::Block;
                decision.reason = Some(EnforcementReason::NetworkRequiresExplicitAllow);
            }
            decision
        }
        Some(r) => {
            let action = match r.action {
                SecurityRuleAction::Allow => SecurityEnforcementAction::Allow,
                SecurityRuleAction::Ask => SecurityEnforcementAction::Ask,
                SecurityRuleAction::Block => SecurityEnforcementAction::Block,
                SecurityRuleAction::Preprocess
                | SecurityRuleAction::Rewrite
                | SecurityRuleAction::Postprocess => SecurityEnforcementAction::Allow,
            };
            SecurityEnforcementDecision {
                action,
                rule_id: Some(r.rule_id),
                rule_name: Some(r.name),
                reason: r.reason,
                ask_id: None,
            }
        }
    }
}

/// Defense-in-depth theorem matching `RuleDecision/Proofs.lean`:
/// escalating an `Ask` decision to `Block` clears `ask_id`, `rule_id`, and
/// `rule_name`, sets `PluginBlocked`, and `with_ask_resolution` rejects every
/// resolution attempt.
pub fn escalated_block_clears_metadata_and_rejects_ask_resolution(
    event: &SecurityEventView,
    enforcement: &mut SecurityEnforcementDecision,
    ask_id: u64,
    status: SecurityAskStatus,
) -> (res: Result<SecurityEnforcementDecision, SecurityActionError>)
    requires
        event.decision.effective == SecurityDecisionKind::Block,
        old(enforcement).action != SecurityEnforcementAction::Block,
    ensures
        final(enforcement).action == SecurityEnforcementAction::Block,
        final(enforcement).rule_id.is_none(),
        final(enforcement).rule_name.is_none(),
        final(enforcement).ask_id.is_none(),
        final(enforcement).reason == Some(EnforcementReason::PluginBlocked),
        res.is_err(),
{
    apply_event_decision_to_enforcement(event, enforcement);
    enforcement.with_ask_resolution(ask_id, status)
}

pub fn main() {}

} // verus!
