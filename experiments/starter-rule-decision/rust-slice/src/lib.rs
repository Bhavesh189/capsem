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

//! Standalone pure safe-Rust mirror of Capsem's rule-decision core:
//! - `crates/capsem-core/src/security_engine/rule_decision.rs`
//! - `crates/capsem-core/src/security_engine/mod.rs` (`SecurityDecisionKind`,
//!   `SecurityDecisionState`, `SecurityEnforcementAction`,
//!   `SecurityEnforcementDecision`, `apply_plugin_decision_to_emission_labelled`)
//! - `crates/capsem-core/src/security_engine/event_type.rs` (`RuntimeSecurityEventType`)
//! - `crates/capsem-config/src/security_rule_profile.rs` (`SecurityRuleAction`,
//!   `SecurityRuleEvaluation::enforcement_rules`)
//! - `crates/capsem-logger/src/events.rs` (`SecurityDecisionStage`, `SecurityAskStatus`)
//!
//! Designed with zero external crates (`no_std`-compatible core types plus
//! `Vec`/`u64` IDs or `Option<u64>` opaque tokens) so `charon` + `aeneas`
//! can extract it cleanly without pulling `tokio`, `regex`, `rusqlite`, or
//! `serde` through MIR extraction.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityRuleAction {
    Allow,
    Ask,
    Block,
    Preprocess,
    Rewrite,
    Postprocess,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoggedSecurityDecisionStage {
    Preprocess,
    Rule,
    Rewrite,
    Postprocess,
    AskResolution,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityDecisionKind {
    Allow,
    Ask,
    Block,
}

impl SecurityDecisionKind {
    pub fn rank(self) -> u8 {
        match self {
            SecurityDecisionKind::Allow => 0,
            SecurityDecisionKind::Ask => 1,
            SecurityDecisionKind::Block => 2,
        }
    }

    pub fn merge(self, requested: Self) -> Self {
        if self.rank() >= requested.rank() {
            self
        } else {
            requested
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SecurityDecisionState {
    pub effective: SecurityDecisionKind,
}

impl SecurityDecisionState {
    pub fn init() -> Self {
        Self {
            effective: SecurityDecisionKind::Allow,
        }
    }

    pub fn request(
        &mut self,
        requested: SecurityDecisionKind,
    ) -> (SecurityDecisionKind, SecurityDecisionKind) {
        let previous = self.effective;
        self.effective = self.effective.merge(requested);
        (previous, self.effective)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityEnforcementAction {
    Allow,
    Ask,
    Block,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityAskStatus {
    Pending,
    Approved,
    Denied,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityActionError {
    NotAnAskDecision,
    AskIdMismatch,
    AskStillPending,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnforcementReason {
    NetworkRequiresExplicitAllow,
    RuleReason(u64),
    PluginApprovalRequired,
    PluginBlocked,
    ResolutionReason(u64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SecurityEnforcementDecision {
    pub action: SecurityEnforcementAction,
    pub rule_id: Option<u64>,
    pub rule_name: Option<u64>,
    pub reason: Option<EnforcementReason>,
    pub ask_id: Option<u64>,
}

impl SecurityEnforcementDecision {
    pub fn allow() -> Self {
        Self {
            action: SecurityEnforcementAction::Allow,
            rule_id: None,
            rule_name: None,
            reason: None,
            ask_id: None,
        }
    }

    pub fn is_allowed(&self) -> bool {
        match self.action {
            SecurityEnforcementAction::Allow => true,
            SecurityEnforcementAction::Ask | SecurityEnforcementAction::Block => false,
        }
    }

    pub fn with_ask_resolution(
        &self,
        ask_id: u64,
        status: SecurityAskStatus,
        reason: Option<EnforcementReason>,
    ) -> Result<Self, SecurityActionError> {
        match self.action {
            SecurityEnforcementAction::Ask => {}
            SecurityEnforcementAction::Allow | SecurityEnforcementAction::Block => {
                return Err(SecurityActionError::NotAnAskDecision);
            }
        }
        match self.ask_id {
            Some(current) => {
                if current != ask_id {
                    return Err(SecurityActionError::AskIdMismatch);
                }
            }
            None => return Err(SecurityActionError::AskIdMismatch),
        }
        let action = match status {
            SecurityAskStatus::Pending => return Err(SecurityActionError::AskStillPending),
            SecurityAskStatus::Approved => SecurityEnforcementAction::Allow,
            SecurityAskStatus::Denied => SecurityEnforcementAction::Block,
        };
        let resolved_reason = match reason {
            Some(r) => Some(r),
            None => self.reason,
        };
        Ok(Self {
            action,
            rule_id: self.rule_id,
            rule_name: self.rule_name,
            reason: resolved_reason,
            ask_id: self.ask_id,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CompiledSecurityRuleView {
    pub rule_id: u64,
    pub name: u64,
    pub action: SecurityRuleAction,
    pub reason: Option<EnforcementReason>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SecurityEventView {
    pub event_type: RuntimeSecurityEventType,
    pub decision: SecurityDecisionState,
}

impl SecurityEventView {
    pub fn request_decision(
        &mut self,
        requested: SecurityDecisionKind,
    ) -> (SecurityDecisionKind, SecurityDecisionKind) {
        self.decision.request(requested)
    }
}

pub fn requested_decision_for_rule(action: SecurityRuleAction) -> SecurityDecisionKind {
    match action {
        SecurityRuleAction::Allow
        | SecurityRuleAction::Preprocess
        | SecurityRuleAction::Rewrite
        | SecurityRuleAction::Postprocess => SecurityDecisionKind::Allow,
        SecurityRuleAction::Ask => SecurityDecisionKind::Ask,
        SecurityRuleAction::Block => SecurityDecisionKind::Block,
    }
}

pub fn decision_stage_for_rule(action: SecurityRuleAction) -> LoggedSecurityDecisionStage {
    match action {
        SecurityRuleAction::Preprocess => LoggedSecurityDecisionStage::Preprocess,
        SecurityRuleAction::Rewrite => LoggedSecurityDecisionStage::Rewrite,
        SecurityRuleAction::Postprocess => LoggedSecurityDecisionStage::Postprocess,
        SecurityRuleAction::Allow | SecurityRuleAction::Ask | SecurityRuleAction::Block => {
            LoggedSecurityDecisionStage::Rule
        }
    }
}

pub fn is_enforcing_action(action: SecurityRuleAction) -> bool {
    match action {
        SecurityRuleAction::Allow | SecurityRuleAction::Ask | SecurityRuleAction::Block => true,
        SecurityRuleAction::Preprocess
        | SecurityRuleAction::Rewrite
        | SecurityRuleAction::Postprocess => false,
    }
}

pub fn selected_enforcement_rule<'a>(
    matched_rules: &'a [CompiledSecurityRuleView],
) -> Option<&'a CompiledSecurityRuleView> {
    let mut i: usize = 0;
    while i < matched_rules.len() {
        let rule = &matched_rules[i];
        if is_enforcing_action(rule.action) {
            return Some(rule);
        }
        i += 1;
    }
    None
}

/// Mirrors `rule_decision.rs` (`escalate_enforcement_for_plugin`):
/// only mutates metadata on an actual escalation (`Allow -> Ask`, `Allow -> Block`,
/// `Ask -> Block`): `Block` escalations clear stale `rule_id`, `rule_name`, and `ask_id`;
/// `Allow -> Ask` clears `ask_id` while retaining `rule_id` and `rule_name` so proxy/MCP
/// approval prompts can still resolve the matched rule. Both transitions set a
/// plugin-attributed `reason`, and non-escalating calls preserve existing metadata untouched.
pub fn escalate_enforcement_for_plugin(
    decision: SecurityDecisionKind,
    enforcement: &mut SecurityEnforcementDecision,
) {
    match decision {
        SecurityDecisionKind::Allow => {}
        SecurityDecisionKind::Ask => match enforcement.action {
            SecurityEnforcementAction::Allow => {
                enforcement.action = SecurityEnforcementAction::Ask;
                enforcement.ask_id = None;
                enforcement.reason = Some(EnforcementReason::PluginApprovalRequired);
            }
            SecurityEnforcementAction::Ask | SecurityEnforcementAction::Block => {}
        },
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
    }
}

/// Mirrors `rule_decision.rs` (`apply_event_decision_to_enforcement`).
pub fn apply_event_decision_to_enforcement(
    event: &SecurityEventView,
    enforcement: &mut SecurityEnforcementDecision,
) {
    escalate_enforcement_for_plugin(event.decision.effective, enforcement);
}

pub fn requested_boundary_decision(
    rule: Option<&CompiledSecurityRuleView>,
    kind: RuntimeSecurityEventType,
) -> SecurityDecisionKind {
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
) -> SecurityEnforcementDecision {
    match rule {
        None => {
            let mut decision = SecurityEnforcementDecision::allow();
            match requested_boundary_decision(None, event.event_type) {
                SecurityDecisionKind::Block => {
                    let _ = event.request_decision(SecurityDecisionKind::Block);
                    decision.action = SecurityEnforcementAction::Block;
                    decision.reason = Some(EnforcementReason::NetworkRequiresExplicitAllow);
                }
                SecurityDecisionKind::Allow | SecurityDecisionKind::Ask => {}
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

pub fn apply_plugin_decision_to_enforcement(
    plugin_decision: SecurityDecisionKind,
    enforcement: &mut SecurityEnforcementDecision,
) {
    escalate_enforcement_for_plugin(plugin_decision, enforcement);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_deny_network_connect_and_probe() {
        for kind in [
            RuntimeSecurityEventType::NetworkConnect,
            RuntimeSecurityEventType::NetworkProbe,
        ] {
            let mut ev = SecurityEventView {
                event_type: kind,
                decision: SecurityDecisionState::init(),
            };
            let decision = security_enforcement_decision(None, &mut ev);
            assert_eq!(decision.action, SecurityEnforcementAction::Block);
            assert!(!decision.is_allowed());
            assert_eq!(decision.ask_id, None);
            assert_eq!(ev.decision.effective, SecurityDecisionKind::Block);
        }
    }

    #[test]
    fn escalated_block_clears_stale_metadata_and_rejects_resolution() {
        let mut enf = SecurityEnforcementDecision {
            action: SecurityEnforcementAction::Ask,
            rule_id: Some(1),
            rule_name: Some(10),
            reason: Some(EnforcementReason::RuleReason(7)),
            ask_id: Some(42),
        };
        let ev = SecurityEventView {
            event_type: RuntimeSecurityEventType::HttpRequest,
            decision: SecurityDecisionState {
                effective: SecurityDecisionKind::Block,
            },
        };
        apply_event_decision_to_enforcement(&ev, &mut enf);
        assert_eq!(enf.action, SecurityEnforcementAction::Block);
        assert_eq!(enf.rule_id, None);
        assert_eq!(enf.rule_name, None);
        assert_eq!(enf.ask_id, None);
        assert_eq!(enf.reason, Some(EnforcementReason::PluginBlocked));
        assert_eq!(
            enf.with_ask_resolution(42, SecurityAskStatus::Approved, None),
            Err(SecurityActionError::NotAnAskDecision)
        );
    }

    #[test]
    fn non_escalating_block_preserves_blocking_rule_metadata() {
        let original = SecurityEnforcementDecision {
            action: SecurityEnforcementAction::Block,
            rule_id: Some(5),
            rule_name: Some(50),
            reason: Some(EnforcementReason::RuleReason(99)),
            ask_id: None,
        };
        let mut enf = original;
        let ev = SecurityEventView {
            event_type: RuntimeSecurityEventType::HttpRequest,
            decision: SecurityDecisionState {
                effective: SecurityDecisionKind::Block,
            },
        };
        apply_event_decision_to_enforcement(&ev, &mut enf);
        assert_eq!(enf, original);
        apply_plugin_decision_to_enforcement(SecurityDecisionKind::Block, &mut enf);
        assert_eq!(enf, original);
    }

    #[test]
    fn allow_to_ask_keeps_rule_identity_with_plugin_reason_while_ask_to_ask_preserves_it() {
        let mut allowed = SecurityEnforcementDecision {
            action: SecurityEnforcementAction::Allow,
            rule_id: Some(2),
            rule_name: Some(20),
            reason: Some(EnforcementReason::RuleReason(11)),
            ask_id: Some(9),
        };
        let ask_ev = SecurityEventView {
            event_type: RuntimeSecurityEventType::NetworkConnect,
            decision: SecurityDecisionState {
                effective: SecurityDecisionKind::Ask,
            },
        };
        apply_event_decision_to_enforcement(&ask_ev, &mut allowed);
        assert_eq!(allowed.action, SecurityEnforcementAction::Ask);
        assert_eq!(allowed.rule_id, Some(2));
        assert_eq!(allowed.rule_name, Some(20));
        assert_eq!(allowed.ask_id, None);
        assert_eq!(allowed.reason, Some(EnforcementReason::PluginApprovalRequired));

        let original_ask = SecurityEnforcementDecision {
            action: SecurityEnforcementAction::Ask,
            rule_id: Some(3),
            rule_name: Some(30),
            reason: Some(EnforcementReason::RuleReason(12)),
            ask_id: Some(77),
        };
        let mut ask_kept = original_ask;
        apply_event_decision_to_enforcement(&ask_ev, &mut ask_kept);
        assert_eq!(ask_kept, original_ask);
    }
}
