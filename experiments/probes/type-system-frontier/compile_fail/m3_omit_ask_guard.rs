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

//! Exact Mutant M3 from `starter-rule-decision` (`RuleDecision/Mutants.lean`):
//! omitting the `action == Ask` guard in `with_ask_resolution` and reading `decision.ask_id`
//! directly to downgrade an escalated `Block` to `Allow`.
use type_system_frontier::ask_action::{
    SecurityAskStatus, SecurityEnforcementAction, SecurityEnforcementDecision,
};

pub fn mutated_with_ask_resolution(
    decision: &SecurityEnforcementDecision,
    ask_id: &str,
    status: SecurityAskStatus,
) -> Result<SecurityEnforcementAction, &'static str> {
    // Mutant M3: forgot `let SecurityEnforcementAction::Ask { ask_id } = &decision.action`!
    // Fails at compile time (`E0609`): `ask_id` does not exist on `SecurityEnforcementDecision`!
    if decision.ask_id.as_deref() != Some(ask_id) {
        return Err("mismatch");
    }
    match status {
        SecurityAskStatus::Pending => Err("pending"),
        SecurityAskStatus::Approved => Ok(SecurityEnforcementAction::Allow),
        SecurityAskStatus::Denied => Ok(SecurityEnforcementAction::Block),
    }
}

fn main() {}
