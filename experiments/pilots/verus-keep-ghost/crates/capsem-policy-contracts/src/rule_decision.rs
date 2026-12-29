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

//! Escalate-only decision lattice and enforcement boundary contracts matching
//! `crates/capsem-core/src/security_engine/rule_decision.rs` and `mod.rs`.
//!
//! Every function with a `verus_spec` attribute below is proved by Verus + Z3 except
//! `parse_decision_kind_str`, which is explicitly marked `external_body`, allowlisted in
//! `allowlist.toml`, and property-tested in `rust-grounding/tests/contract_grounding.rs`.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityRuleAction {
    Allow,
    Ask,
    Block,
    Preprocess,
    Rewrite,
    Postprocess,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LoggedSecurityDecisionStage {
    Preprocess,
    Rewrite,
    Postprocess,
    Rule,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityDecisionKind {
    Allow,
    Ask,
    Block,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityEnforcementAction {
    Allow,
    Ask,
    Block,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityAskStatus {
    Pending,
    Approved,
    Denied,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityActionError {
    NotAnAskDecision,
    AskIdMismatch,
    AskStillPending,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SecurityDecisionState {
    pub effective: SecurityDecisionKind,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SecurityEnforcementDecision {
    pub action: SecurityEnforcementAction,
    pub has_rule_metadata: bool,
    pub has_reason: bool,
    pub ask_id: Option<u64>,
}

/// Shared runtime + spec rank predicate (`Allow = 0 < Ask = 1 < Block = 2`).
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
#[cfg_attr(verus_keep_ghost, verus_spec(returns decision_rank(kind)))]
pub const fn decision_rank(kind: SecurityDecisionKind) -> u8 {
    match kind {
        SecurityDecisionKind::Allow => 0,
        SecurityDecisionKind::Ask => 1,
        SecurityDecisionKind::Block => 2,
    }
}

/// Shared runtime + spec rank predicate for enforcement actions.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
#[cfg_attr(verus_keep_ghost, verus_spec(returns enforcement_rank(action)))]
pub const fn enforcement_rank(action: SecurityEnforcementAction) -> u8 {
    match action {
        SecurityEnforcementAction::Allow => 0,
        SecurityEnforcementAction::Ask => 1,
        SecurityEnforcementAction::Block => 2,
    }
}

/// Shared runtime + spec predicate identifying default-deny network boundaries.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
#[cfg_attr(verus_keep_ghost, verus_spec(returns is_network_boundary(kind)))]
pub const fn is_network_boundary(kind: RuntimeSecurityEventType) -> bool {
    matches!(
        kind,
        RuntimeSecurityEventType::NetworkConnect | RuntimeSecurityEventType::NetworkProbe
    )
}

/// Shared runtime + spec predicate checking escalate-only enforcement updates.
///
/// Used both in `verus_spec` postconditions and in runtime property tests so
/// the proof specification and runtime checks share a single definition.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
#[cfg_attr(verus_keep_ghost, verus_spec(returns escalation_postcondition(effective, before, after)))]
pub const fn escalation_postcondition(
    effective: SecurityDecisionKind,
    before: SecurityEnforcementAction,
    after: SecurityEnforcementAction,
) -> bool {
    enforcement_rank(after) >= enforcement_rank(before)
        && enforcement_rank(after) >= decision_rank(effective)
        && (enforcement_rank(after) == enforcement_rank(before)
            || enforcement_rank(after) == decision_rank(effective))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SecurityDecisionKind {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == decision_rank(self),
            r <= 2,
    ))]
    pub const fn rank(self) -> u8 {
        decision_rank(self)
    }

    /// Escalate-only join on `Allow < Ask < Block`.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures
            decision_rank(out) >= decision_rank(self),
            decision_rank(out) >= decision_rank(requested),
            decision_rank(out) == decision_rank(self)
                || decision_rank(out) == decision_rank(requested),
            self == SecurityDecisionKind::Block ==> out == SecurityDecisionKind::Block,
            self == SecurityDecisionKind::Ask ==> out != SecurityDecisionKind::Allow,
    ))]
    pub const fn merge(self, requested: Self) -> Self {
        #[cfg(mutant_merge_downgrades)]
        {
            requested
        }
        #[cfg(not(mutant_merge_downgrades))]
        {
            if self.rank() >= requested.rank() {
                self
            } else {
                requested
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SecurityDecisionState {
    #[cfg_attr(verus_keep_ghost, verus_spec(s =>
        ensures s.effective == SecurityDecisionKind::Allow,
    ))]
    pub const fn new_allow() -> Self {
        Self {
            effective: SecurityDecisionKind::Allow,
        }
    }

    /// Record a requested decision; `effective` can only escalate.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures
            out.0 == old(self).effective,
            out.1 == final(self).effective,
            decision_rank(final(self).effective) >= decision_rank(old(self).effective),
            decision_rank(final(self).effective) >= decision_rank(requested),
            old(self).effective == SecurityDecisionKind::Block
                ==> final(self).effective == SecurityDecisionKind::Block,
    ))]
    pub fn request(
        &mut self,
        requested: SecurityDecisionKind,
    ) -> (SecurityDecisionKind, SecurityDecisionKind) {
        let previous = self.effective;
        self.effective = self.effective.merge(requested);
        (previous, self.effective)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SecurityEnforcementDecision {
    #[cfg_attr(verus_keep_ghost, verus_spec(d =>
        ensures
            d.action == SecurityEnforcementAction::Allow,
            !d.has_rule_metadata,
            !d.has_reason,
            d.ask_id.is_none(),
    ))]
    pub const fn allow() -> Self {
        Self {
            action: SecurityEnforcementAction::Allow,
            has_rule_metadata: false,
            has_reason: false,
            ask_id: None,
        }
    }

    /// Resolve a pending `Ask` enforcement decision into `Allow` or `Block`.
    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            match res {
                Ok(next) => {
                    &&& self.action == SecurityEnforcementAction::Ask
                    &&& self.ask_id == Some(ask_id)
                    &&& status != SecurityAskStatus::Pending
                    &&& (status == SecurityAskStatus::Approved
                        ==> next.action == SecurityEnforcementAction::Allow)
                    &&& (status == SecurityAskStatus::Denied
                        ==> next.action == SecurityEnforcementAction::Block)
                    &&& next.ask_id == self.ask_id
                }
                Err(SecurityActionError::NotAnAskDecision) =>
                    self.action != SecurityEnforcementAction::Ask,
                Err(SecurityActionError::AskIdMismatch) =>
                    self.action == SecurityEnforcementAction::Ask && self.ask_id != Some(ask_id),
                Err(SecurityActionError::AskStillPending) =>
                    self.action == SecurityEnforcementAction::Ask
                        && self.ask_id == Some(ask_id)
                        && status == SecurityAskStatus::Pending,
            },
    ))]
    pub fn with_ask_resolution(
        &self,
        ask_id: u64,
        status: SecurityAskStatus,
    ) -> Result<Self, SecurityActionError> {
        if !matches!(self.action, SecurityEnforcementAction::Ask) {
            return Err(SecurityActionError::NotAnAskDecision);
        }
        match self.ask_id {
            Some(existing) if existing == ask_id => {}
            _ => return Err(SecurityActionError::AskIdMismatch),
        }
        let action = match status {
            SecurityAskStatus::Pending => return Err(SecurityActionError::AskStillPending),
            SecurityAskStatus::Approved => SecurityEnforcementAction::Allow,
            SecurityAskStatus::Denied => SecurityEnforcementAction::Block,
        };
        Ok(Self {
            action,
            has_rule_metadata: self.has_rule_metadata,
            has_reason: self.has_reason,
            ask_id: self.ask_id,
        })
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == requested_decision_for_rule(action),
        (action == SecurityRuleAction::Block) <==> (out == SecurityDecisionKind::Block),
        (action == SecurityRuleAction::Ask) <==> (out == SecurityDecisionKind::Ask),
        (action != SecurityRuleAction::Block && action != SecurityRuleAction::Ask)
            <==> (out == SecurityDecisionKind::Allow),
))]
pub const fn requested_decision_for_rule(action: SecurityRuleAction) -> SecurityDecisionKind {
    match action {
        SecurityRuleAction::Allow
        | SecurityRuleAction::Preprocess
        | SecurityRuleAction::Rewrite
        | SecurityRuleAction::Postprocess => SecurityDecisionKind::Allow,
        SecurityRuleAction::Ask => SecurityDecisionKind::Ask,
        SecurityRuleAction::Block => SecurityDecisionKind::Block,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        (action == SecurityRuleAction::Preprocess)
            <==> (out == LoggedSecurityDecisionStage::Preprocess),
        (action == SecurityRuleAction::Rewrite)
            <==> (out == LoggedSecurityDecisionStage::Rewrite),
        (action == SecurityRuleAction::Postprocess)
            <==> (out == LoggedSecurityDecisionStage::Postprocess),
))]
pub const fn decision_stage_for_rule(action: SecurityRuleAction) -> LoggedSecurityDecisionStage {
    match action {
        SecurityRuleAction::Preprocess => LoggedSecurityDecisionStage::Preprocess,
        SecurityRuleAction::Rewrite => LoggedSecurityDecisionStage::Rewrite,
        SecurityRuleAction::Postprocess => LoggedSecurityDecisionStage::Postprocess,
        SecurityRuleAction::Allow | SecurityRuleAction::Ask | SecurityRuleAction::Block => {
            LoggedSecurityDecisionStage::Rule
        }
    }
}

/// Escalate an enforcement decision to match the event's merged decision state.
///
/// Mirrors `capsem_core::security_engine::rule_decision::apply_event_decision_to_enforcement`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        escalation_postcondition(effective, old(enforcement).action, final(enforcement).action),
        old(enforcement).action == SecurityEnforcementAction::Block
            ==> final(enforcement).action == SecurityEnforcementAction::Block,
        effective == SecurityDecisionKind::Block
            ==> final(enforcement).action == SecurityEnforcementAction::Block,
))]
pub fn apply_event_decision_to_enforcement(
    effective: SecurityDecisionKind,
    enforcement: &mut SecurityEnforcementDecision,
) {
    #[cfg(mutant_escalation_downgrades)]
    {
        enforcement.action = match effective {
            SecurityDecisionKind::Allow => SecurityEnforcementAction::Allow,
            SecurityDecisionKind::Ask => SecurityEnforcementAction::Ask,
            SecurityDecisionKind::Block => SecurityEnforcementAction::Block,
        };
    }
    #[cfg(not(mutant_escalation_downgrades))]
    {
        match effective {
            SecurityDecisionKind::Block => enforcement.action = SecurityEnforcementAction::Block,
            SecurityDecisionKind::Ask => {
                if matches!(enforcement.action, SecurityEnforcementAction::Allow) {
                    enforcement.action = SecurityEnforcementAction::Ask;
                }
            }
            SecurityDecisionKind::Allow => {}
        }
    }
}

/// Default-deny network boundaries (`NetworkConnect` / `NetworkProbe`) when no rule matches.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        match rule_action {
            Some(a) => out == requested_decision_for_rule(a),
            None => if is_network_boundary(kind) {
                out == SecurityDecisionKind::Block
            } else {
                out == SecurityDecisionKind::Allow
            },
        },
))]
pub const fn requested_boundary_decision(
    rule_action: Option<SecurityRuleAction>,
    kind: RuntimeSecurityEventType,
) -> SecurityDecisionKind {
    match rule_action {
        Some(action) => requested_decision_for_rule(action),
        #[cfg(mutant_default_allow_network)]
        None => SecurityDecisionKind::Allow,
        #[cfg(not(mutant_default_allow_network))]
        None if is_network_boundary(kind) => SecurityDecisionKind::Block,
        #[cfg(not(mutant_default_allow_network))]
        None => SecurityDecisionKind::Allow,
    }
}

/// Produce the initial enforcement decision for a boundary evaluation and escalate
/// `decision_state` when default-deny triggers on a network event.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        decision_rank(final(decision_state).effective)
            >= decision_rank(old(decision_state).effective),
        (rule_action.is_none() && is_network_boundary(event_type)) ==> (
            out.action == SecurityEnforcementAction::Block
                && out.has_reason
                && final(decision_state).effective == SecurityDecisionKind::Block
        ),
        (rule_action == Some(SecurityRuleAction::Block))
            ==> out.action == SecurityEnforcementAction::Block,
        (rule_action == Some(SecurityRuleAction::Ask))
            ==> out.action == SecurityEnforcementAction::Ask,
        out.ask_id.is_none(),
))]
pub fn security_enforcement_decision(
    rule_action: Option<SecurityRuleAction>,
    event_type: RuntimeSecurityEventType,
    decision_state: &mut SecurityDecisionState,
) -> SecurityEnforcementDecision {
    let Some(action) = rule_action else {
        let mut decision = SecurityEnforcementDecision::allow();
        if matches!(
            requested_boundary_decision(None, event_type),
            SecurityDecisionKind::Block
        ) {
            decision_state.request(SecurityDecisionKind::Block);
            decision.action = SecurityEnforcementAction::Block;
            decision.has_reason = true;
        }
        return decision;
    };
    SecurityEnforcementDecision {
        action: match action {
            SecurityRuleAction::Allow
            | SecurityRuleAction::Preprocess
            | SecurityRuleAction::Rewrite
            | SecurityRuleAction::Postprocess => SecurityEnforcementAction::Allow,
            SecurityRuleAction::Ask => SecurityEnforcementAction::Ask,
            SecurityRuleAction::Block => SecurityEnforcementAction::Block,
        },
        has_rule_metadata: true,
        has_reason: false,
        ask_id: None,
    }
}

/// Parse a serialized decision label (`"allow"`, `"ask"`, `"block"`, case-insensitive,
/// surrounding ASCII whitespace trimmed).
///
/// Verification: trusted (`external_body`) because `str::trim` and `str::eq_ignore_ascii_case`
/// lack `vstd` specifications. Allowlisted in `allowlist.toml` and property-tested by
/// `proptest_parse_decision_kind_contract` in `rust-grounding/tests/contract_grounding.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[cfg_attr(verus_keep_ghost, verus_spec(ret =>
    ensures
        match ret {
            Some(kind) => decision_rank(kind) <= 2 && raw@.len() >= 3,
            None => true, // No guarantee on unrecognized strings.
        },
))]
pub fn parse_decision_kind_str(raw: &str) -> Option<SecurityDecisionKind> {
    let trimmed = raw.trim();
    if trimmed.eq_ignore_ascii_case("allow") {
        Some(SecurityDecisionKind::Allow)
    } else if trimmed.eq_ignore_ascii_case("ask") {
        Some(SecurityDecisionKind::Ask)
    } else if trimmed.eq_ignore_ascii_case("block") {
        Some(SecurityDecisionKind::Block)
    } else {
        None
    }
}

/// Apply a string-parsed external decision signal into `decision_state` and `enforcement`.
///
/// Proved by Verus assuming only `parse_decision_kind_str`'s trusted contract above:
/// malformed/unknown strings never downgrade either `decision_state` or `enforcement`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(applied =>
    ensures
        decision_rank(final(decision_state).effective)
            >= decision_rank(old(decision_state).effective),
        enforcement_rank(final(enforcement).action)
            >= enforcement_rank(old(enforcement).action),
        !applied ==> (
            final(decision_state).effective == old(decision_state).effective
                && final(enforcement).action == old(enforcement).action
        ),
))]
pub fn apply_serialized_decision(
    raw: &str,
    decision_state: &mut SecurityDecisionState,
    enforcement: &mut SecurityEnforcementDecision,
) -> bool {
    let Some(requested) = parse_decision_kind_str(raw) else {
        return false;
    };
    let (_, effective) = decision_state.request(requested);
    apply_event_decision_to_enforcement(effective, enforcement);
    true
}

#[cfg(verus_keep_ghost)]
verus! {

/// Algebraic join-semilattice properties over `decision_rank`.
pub open spec fn spec_merge(a: SecurityDecisionKind, b: SecurityDecisionKind) -> SecurityDecisionKind {
    if decision_rank(a) >= decision_rank(b) { a } else { b }
}

pub proof fn lemma_merge_lattice_laws(
    a: SecurityDecisionKind,
    b: SecurityDecisionKind,
    c: SecurityDecisionKind,
)
    ensures
        spec_merge(a, a) == a,
        spec_merge(a, b) == spec_merge(b, a),
        spec_merge(spec_merge(a, b), c) == spec_merge(a, spec_merge(b, c)),
        spec_merge(SecurityDecisionKind::Allow, a) == a,
        spec_merge(SecurityDecisionKind::Block, a) == SecurityDecisionKind::Block,
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escalate_only_lattice_never_downgrades() {
        let kinds = [
            SecurityDecisionKind::Allow,
            SecurityDecisionKind::Ask,
            SecurityDecisionKind::Block,
        ];
        let actions = [
            SecurityEnforcementAction::Allow,
            SecurityEnforcementAction::Ask,
            SecurityEnforcementAction::Block,
        ];
        for &a in &kinds {
            for &b in &kinds {
                let merged = a.merge(b);
                assert!(merged.rank() >= a.rank());
                assert!(merged.rank() >= b.rank());
            }
            for &act in &actions {
                let mut d = SecurityEnforcementDecision {
                    action: act,
                    has_rule_metadata: true,
                    has_reason: false,
                    ask_id: None,
                };
                apply_event_decision_to_enforcement(a, &mut d);
                assert!(escalation_postcondition(a, act, d.action));
            }
        }
    }

    #[test]
    fn network_boundaries_default_deny_without_rule() {
        let mut state = SecurityDecisionState::new_allow();
        let d = security_enforcement_decision(
            None,
            RuntimeSecurityEventType::NetworkConnect,
            &mut state,
        );
        assert_eq!(d.action, SecurityEnforcementAction::Block);
        assert_eq!(state.effective, SecurityDecisionKind::Block);
        assert!(d.has_reason);
    }

    #[test]
    fn ask_resolution_enforces_matching_id_and_non_pending() {
        let ask = SecurityEnforcementDecision {
            action: SecurityEnforcementAction::Ask,
            has_rule_metadata: true,
            has_reason: true,
            ask_id: Some(42),
        };
        assert_eq!(
            ask.with_ask_resolution(42, SecurityAskStatus::Pending),
            Err(SecurityActionError::AskStillPending)
        );
        assert_eq!(
            ask.with_ask_resolution(99, SecurityAskStatus::Approved),
            Err(SecurityActionError::AskIdMismatch)
        );
        assert_eq!(
            ask.with_ask_resolution(42, SecurityAskStatus::Approved)
                .unwrap()
                .action,
            SecurityEnforcementAction::Allow
        );
        assert_eq!(
            ask.with_ask_resolution(42, SecurityAskStatus::Denied)
                .unwrap()
                .action,
            SecurityEnforcementAction::Block
        );
    }

    #[test]
    fn serialized_decision_parsing_and_application() {
        let mut state = SecurityDecisionState::new_allow();
        let mut enf = SecurityEnforcementDecision::allow();
        assert!(!apply_serialized_decision("bogus", &mut state, &mut enf));
        assert_eq!(enf.action, SecurityEnforcementAction::Allow);
        assert!(apply_serialized_decision("  ASK ", &mut state, &mut enf));
        assert_eq!(enf.action, SecurityEnforcementAction::Ask);
        assert!(apply_serialized_decision("allow", &mut state, &mut enf));
        assert_eq!(enf.action, SecurityEnforcementAction::Ask);
        assert!(apply_serialized_decision("block", &mut state, &mut enf));
        assert_eq!(enf.action, SecurityEnforcementAction::Block);
    }
}
