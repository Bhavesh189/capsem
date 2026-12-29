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

//! Target 1: Sum-type `SecurityEnforcementAction::Ask { ask_id }` vs. detached `ask_id`.
//!
//! Mirrors `crates/capsem-core/src/security_engine/{mod,rule_decision,rule_emission}.rs`.
//! Moving `ask_id: Option<SecurityEventId>` inside `SecurityEnforcementAction::Ask`
//! shrinks the state space from `{Allow, Ask, Block} × Option<Id>` (6 shape classes,
//! 2 of which — `(Allow, Some)` and `(Block, Some)` — are illegal) to the exact
//! 4 legal shapes `{Allow} ⊔ {Ask(None), Ask(Some)} ⊔ {Block}`.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SecurityEventId(String);

impl SecurityEventId {
    pub fn parse(raw: &str) -> Result<Self, &'static str> {
        if raw.is_empty() {
            return Err("empty event id");
        }
        Ok(Self(raw.to_string()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityDecisionKind {
    Allow,
    Ask,
    Block,
}

impl SecurityDecisionKind {
    pub const fn rank(self) -> u8 {
        match self {
            Self::Allow => 0,
            Self::Ask => 1,
            Self::Block => 2,
        }
    }

    pub const fn merge(self, requested: Self) -> Self {
        if requested.rank() > self.rank() {
            requested
        } else {
            self
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecurityAskStatus {
    Pending,
    Approved,
    Denied,
}

/// Hardened sum-type action: `Allow` and `Block` cannot carry an `ask_id` by construction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SecurityEnforcementAction {
    Allow,
    Ask { ask_id: Option<SecurityEventId> },
    Block,
}

impl SecurityEnforcementAction {
    pub const fn pending_ask() -> Self {
        Self::Ask { ask_id: None }
    }

    pub const fn is_ask(&self) -> bool {
        matches!(self, Self::Ask { .. })
    }

    pub const fn ask_id(&self) -> Option<&SecurityEventId> {
        match self {
            Self::Ask { ask_id } => ask_id.as_ref(),
            Self::Allow | Self::Block => None,
        }
    }

    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Allow => "allow",
            Self::Ask { .. } => "ask",
            Self::Block => "block",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SecurityEnforcementDecision {
    pub action: SecurityEnforcementAction,
    pub rule_id: Option<String>,
    pub reason: Option<String>,
    /// Post-resolution audit correlation ID (`ask_ledger.rs:45`), distinct from
    /// an active consumable `Ask { ask_id }` capability token.
    pub resolved_ask_id: Option<SecurityEventId>,
}

impl SecurityEnforcementDecision {
    pub fn allow() -> Self {
        Self {
            action: SecurityEnforcementAction::Allow,
            rule_id: None,
            reason: None,
            resolved_ask_id: None,
        }
    }

    pub fn is_allowed(&self) -> bool {
        matches!(self.action, SecurityEnforcementAction::Allow)
    }

    pub fn pending_ask_id(&self) -> Option<&SecurityEventId> {
        self.action.ask_id()
    }

    pub fn escalate(&mut self, effective: SecurityDecisionKind, block_reason: Option<String>) {
        match effective {
            SecurityDecisionKind::Allow => {}
            SecurityDecisionKind::Ask => {
                if matches!(self.action, SecurityEnforcementAction::Allow) {
                    self.action = SecurityEnforcementAction::Ask { ask_id: None };
                }
            }
            SecurityDecisionKind::Block => {
                // Assigning `Block` drops any `Ask { ask_id: Some(..) }` payload atomically.
                self.action = SecurityEnforcementAction::Block;
                if let Some(reason) = block_reason {
                    self.reason = Some(reason);
                }
            }
        }
    }

    pub fn with_ask_resolution(
        &self,
        resolved_ask_id: &str,
        status: SecurityAskStatus,
        reason: Option<&str>,
    ) -> Result<Self, String> {
        let SecurityEnforcementAction::Ask { ask_id } = &self.action else {
            return Err("only ask enforcement decisions can consume ask resolutions".into());
        };
        if ask_id.as_ref().map(SecurityEventId::as_str) != Some(resolved_ask_id) {
            return Err(format!(
                "ask resolution '{resolved_ask_id}' does not match enforcement ask id"
            ));
        }
        let action = match status {
            SecurityAskStatus::Pending => {
                return Err(format!("ask '{resolved_ask_id}' is still pending"));
            }
            SecurityAskStatus::Approved => SecurityEnforcementAction::Allow,
            SecurityAskStatus::Denied => SecurityEnforcementAction::Block,
        };
        Ok(Self {
            action,
            rule_id: self.rule_id.clone(),
            reason: reason.map(str::to_string).or_else(|| self.reason.clone()),
            resolved_ask_id: ask_id.clone(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escalating_ask_to_block_drops_ask_id_by_type_construction() {
        let mut decision = SecurityEnforcementDecision {
            action: SecurityEnforcementAction::Ask {
                ask_id: Some(SecurityEventId::parse("ask-0001").unwrap()),
            },
            rule_id: Some("profiles.rules.ask_net".into()),
            reason: None,
            resolved_ask_id: None,
        };
        assert_eq!(
            decision.pending_ask_id().map(SecurityEventId::as_str),
            Some("ask-0001")
        );

        decision.escalate(
            SecurityDecisionKind::Block,
            Some("process exec blocked by plugin".into()),
        );
        assert_eq!(decision.action, SecurityEnforcementAction::Block);
        assert_eq!(decision.pending_ask_id(), None);
        assert_eq!(decision.resolved_ask_id, None);
        assert!(decision
            .with_ask_resolution("ask-0001", SecurityAskStatus::Approved, Some("approved"))
            .is_err());
    }

    #[test]
    fn ask_resolution_consumes_pending_token_and_records_audit_provenance() {
        let decision = SecurityEnforcementDecision {
            action: SecurityEnforcementAction::Ask {
                ask_id: Some(SecurityEventId::parse("ask-0002").unwrap()),
            },
            rule_id: Some("profiles.rules.ask_openai".into()),
            reason: None,
            resolved_ask_id: None,
        };
        let pending = decision.with_ask_resolution("ask-0002", SecurityAskStatus::Pending, None);
        assert!(pending.is_err());

        let approved = decision
            .with_ask_resolution("ask-0002", SecurityAskStatus::Approved, Some("human ok"))
            .unwrap();
        assert_eq!(approved.action, SecurityEnforcementAction::Allow);
        assert_eq!(approved.pending_ask_id(), None);
        assert_eq!(
            approved.resolved_ask_id.as_ref().map(SecurityEventId::as_str),
            Some("ask-0002")
        );

        let denied = decision
            .with_ask_resolution("ask-0002", SecurityAskStatus::Denied, Some("human no"))
            .unwrap();
        assert_eq!(denied.action, SecurityEnforcementAction::Block);
        assert_eq!(denied.pending_ask_id(), None);
        assert_eq!(
            denied.resolved_ask_id.as_ref().map(SecurityEventId::as_str),
            Some("ask-0002")
        );
        // Replay protection: `denied` is now `Block`, so a second `Approved` resolution fails!
        assert!(denied
            .with_ask_resolution("ask-0002", SecurityAskStatus::Approved, Some("replay"))
            .is_err());
    }
}
