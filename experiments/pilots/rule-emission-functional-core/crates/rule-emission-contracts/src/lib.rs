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

//! Zero-dependency functional-core model of Capsem's `plan_rule_rows`
//! state machine, carrying inline `#[cfg_attr(verus_keep_ghost, ...)]` Verus
//! contracts with a 0-LoC TCB (`0` `external_body`, `0` `assume`, `0` `admit`,
//! `0` `unsafe`).

#![allow(unexpected_cfgs)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DecisionKind {
    Allow,
    Ask,
    Block,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EnforcementAction {
    Allow,
    Ask,
    Block,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RuleAction {
    Allow,
    Preprocess,
    Rewrite,
    Postprocess,
    Ask,
    Block,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RuleRowDecision {
    Enforced,
    AsArrived,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BoundaryKind {
    File,
    ProcessExec,
    NetworkConnect,
    NetworkProbe,
    Other,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BoundaryPlanInput {
    pub boundary: BoundaryKind,
    pub initial_decision: DecisionKind,
    pub preprocess_applied: bool,
    pub preprocess_decision: DecisionKind,
    pub selected_rule: Option<RuleAction>,
    pub matched_rule_count: usize,
    pub recorded: RuleRowDecision,
    pub postprocess_applied: bool,
    pub postprocess_decision: DecisionKind,
    pub logging_applied: bool,
    pub logging_decision: DecisionKind,
    pub primary_admitted: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StageSnapshot {
    pub pre_rule_decision: DecisionKind,
    pub postprocess_sees_rule_decision: DecisionKind,
    pub logging_sees_post_decision: DecisionKind,
    pub rule_row_previous_decision: DecisionKind,
    pub rule_row_requested_decision: DecisionKind,
    pub rule_row_effective_decision: DecisionKind,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PlannedOutcome {
    pub primary_admitted: bool,
    pub final_enforcement: EnforcementAction,
    pub final_event_decision: DecisionKind,
    pub emit_plugin_exec_row: bool,
    pub emit_decision_row: bool,
    pub rule_row_count: usize,
    pub emit_ask_row: bool,
    pub has_ask_id: bool,
    pub supplemental_rows_written: usize,
    pub stages: StageSnapshot,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn decision_rank_spec(kind: DecisionKind) -> nat {
        match kind {
            DecisionKind::Allow => 0,
            DecisionKind::Ask => 1,
            DecisionKind::Block => 2,
        }
    }

    pub open spec fn enforcement_rank_spec(action: EnforcementAction) -> nat {
        match action {
            EnforcementAction::Allow => 0,
            EnforcementAction::Ask => 1,
            EnforcementAction::Block => 2,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == 0u8 <==> kind == DecisionKind::Allow,
        out == 1u8 <==> kind == DecisionKind::Ask,
        out == 2u8 <==> kind == DecisionKind::Block,
        out <= 2u8,
))]
pub const fn decision_rank(kind: DecisionKind) -> u8 {
    match kind {
        DecisionKind::Allow => 0,
        DecisionKind::Ask => 1,
        DecisionKind::Block => 2,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == 0u8 <==> action == EnforcementAction::Allow,
        out == 1u8 <==> action == EnforcementAction::Ask,
        out == 2u8 <==> action == EnforcementAction::Block,
        out <= 2u8,
))]
pub const fn enforcement_rank(action: EnforcementAction) -> u8 {
    match action {
        EnforcementAction::Allow => 0,
        EnforcementAction::Ask => 1,
        EnforcementAction::Block => 2,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        decision_rank_spec(out) >= decision_rank_spec(lhs),
        decision_rank_spec(out) >= decision_rank_spec(rhs),
        (decision_rank_spec(lhs) >= decision_rank_spec(rhs)) ==> (out == lhs),
        (decision_rank_spec(rhs) > decision_rank_spec(lhs)) ==> (out == rhs),
))]
pub const fn decision_merge(lhs: DecisionKind, rhs: DecisionKind) -> DecisionKind {
    if decision_rank(lhs) >= decision_rank(rhs) {
        lhs
    } else {
        rhs
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == requested_decision_for_rule(action),
        (action == RuleAction::Block) <==> (out == DecisionKind::Block),
        (action == RuleAction::Ask) <==> (out == DecisionKind::Ask),
        (action != RuleAction::Block && action != RuleAction::Ask) <==> (out == DecisionKind::Allow),
))]
pub const fn requested_decision_for_rule(action: RuleAction) -> DecisionKind {
    match action {
        RuleAction::Allow | RuleAction::Preprocess | RuleAction::Rewrite | RuleAction::Postprocess => {
            DecisionKind::Allow
        }
        RuleAction::Ask => DecisionKind::Ask,
        RuleAction::Block => DecisionKind::Block,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == requested_boundary_decision(rule, boundary),
        (rule.is_none() && (boundary == BoundaryKind::NetworkConnect || boundary == BoundaryKind::NetworkProbe))
            ==> out == DecisionKind::Block,
))]
pub const fn requested_boundary_decision(rule: Option<RuleAction>, boundary: BoundaryKind) -> DecisionKind {
    match rule {
        Some(action) => requested_decision_for_rule(action),
        None => match boundary {
            BoundaryKind::NetworkConnect | BoundaryKind::NetworkProbe => DecisionKind::Block,
            BoundaryKind::File | BoundaryKind::ProcessExec | BoundaryKind::Other => DecisionKind::Allow,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out == rule_enforcement_action(rule, boundary),
        enforcement_rank_spec(out) == decision_rank_spec(requested_boundary_decision(rule, boundary)),
))]
pub const fn rule_enforcement_action(rule: Option<RuleAction>, boundary: BoundaryKind) -> EnforcementAction {
    match requested_boundary_decision(rule, boundary) {
        DecisionKind::Allow => EnforcementAction::Allow,
        DecisionKind::Ask => EnforcementAction::Ask,
        DecisionKind::Block => EnforcementAction::Block,
    }
}

/// Exact match with Capsem `rule_emission::merge_post_rule_plugin_decision`.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        decision_rank_spec(out) >= decision_rank_spec(pre_decision),
        (before_post != after_post) ==> (out == decision_merge(pre_decision, after_post)),
        (before_post == after_post) ==> (out == pre_decision),
))]
pub const fn merge_post_rule_plugin_decision(
    pre_decision: DecisionKind,
    before_post: DecisionKind,
    after_post: DecisionKind,
) -> DecisionKind {
    #[cfg(mutant_allow_post_downgrade)]
    {
        let _ = (pre_decision, before_post);
        return after_post;
    }
    if !matches!(
        (before_post, after_post),
        (DecisionKind::Allow, DecisionKind::Allow)
            | (DecisionKind::Ask, DecisionKind::Ask)
            | (DecisionKind::Block, DecisionKind::Block)
    ) {
        decision_merge(pre_decision, after_post)
    } else {
        pre_decision
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        enforcement_rank_spec(out) >= enforcement_rank_spec(action),
        enforcement_rank_spec(out) >= decision_rank_spec(plugin_decision),
        action == EnforcementAction::Block ==> out == EnforcementAction::Block,
        plugin_decision == DecisionKind::Block ==> out == EnforcementAction::Block,
))]
pub const fn escalate_enforcement(plugin_decision: DecisionKind, action: EnforcementAction) -> EnforcementAction {
    match plugin_decision {
        DecisionKind::Allow => action,
        DecisionKind::Ask => match action {
            EnforcementAction::Allow => EnforcementAction::Ask,
            EnforcementAction::Ask => EnforcementAction::Ask,
            EnforcementAction::Block => EnforcementAction::Block,
        },
        DecisionKind::Block => EnforcementAction::Block,
    }
}

/// Exact match with Capsem `rule_emission::should_emit_pending_ask`.
#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec))]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out <==> (recorded == RuleRowDecision::Enforced
            && rule_requested_ask
            && final_action == EnforcementAction::Ask),
        (recorded == RuleRowDecision::AsArrived) ==> !out,
        (final_action == EnforcementAction::Block) ==> !out,
))]
pub const fn should_emit_pending_ask(
    recorded: RuleRowDecision,
    rule_requested_ask: bool,
    final_action: EnforcementAction,
) -> bool {
    #[cfg(mutant_emit_ask_on_block_override)]
    {
        let _ = final_action;
        return matches!(recorded, RuleRowDecision::Enforced) && rule_requested_ask;
    }
    #[cfg(mutant_emit_ask_on_as_arrived)]
    {
        let _ = recorded;
        return rule_requested_ask && matches!(final_action, EnforcementAction::Ask);
    }
    matches!(recorded, RuleRowDecision::Enforced)
        && rule_requested_ask
        && matches!(final_action, EnforcementAction::Ask)
}

/// Pure model of Capsem's split-stage functional core (`plan_rule_rows`) +
/// primary-admission shell (`emit_security_boundary_with_plugins`).
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        input.matched_rule_count <= 1_000_000,
    ensures
        // 1. Fail-closed primary admission: zero supplemental rows on refusal.
        !input.primary_admitted ==> out.supplemental_rows_written == 0,
        // 2. Ask-row and ask_id alignment: no orphaned asks on Block override,
        //    no fabricated rule asks on Allow->Ask, no asks on AsArrived.
        out.has_ask_id == out.emit_ask_row,
        out.emit_ask_row ==> (out.final_enforcement == EnforcementAction::Ask
            && input.recorded == RuleRowDecision::Enforced),
        // 3. Stage ordering: rule_decision_events.previous_decision is strictly
        //    pre-rule (never contaminated by Postprocess or Logging).
        out.stages.rule_row_previous_decision == out.stages.pre_rule_decision,
        (input.recorded == RuleRowDecision::Enforced)
            ==> decision_rank_spec(out.stages.postprocess_sees_rule_decision)
                >= decision_rank_spec(out.stages.pre_rule_decision),
        // 4. Escalate-only monotonicity end-to-end.
        enforcement_rank_spec(out.final_enforcement)
            >= decision_rank_spec(out.stages.pre_rule_decision),
        enforcement_rank_spec(out.final_enforcement)
            >= decision_rank_spec(requested_boundary_decision(input.selected_rule, input.boundary)),
        input.postprocess_applied
            ==> enforcement_rank_spec(out.final_enforcement) >= decision_rank_spec(input.postprocess_decision),
        input.logging_applied
            ==> enforcement_rank_spec(out.final_enforcement) >= decision_rank_spec(input.logging_decision),
        // 5. Row-count conservation when primary admission succeeds.
        input.primary_admitted ==> (
            out.supplemental_rows_written
                == (if out.emit_plugin_exec_row { 1usize } else { 0usize })
                    + (if out.emit_decision_row { 1usize } else { 0usize })
                    + out.rule_row_count
                    + (if out.emit_ask_row { 1usize } else { 0usize })
        ),
))]
pub fn plan_boundary_and_rule_rows(input: BoundaryPlanInput) -> PlannedOutcome {
    // Stage 1: Preprocess
    let pre_rule_decision = if input.preprocess_applied {
        decision_merge(input.initial_decision, input.preprocess_decision)
    } else {
        input.initial_decision
    };

    // Stage 2: Rules evaluation & rule enforcement decision
    let mut event_decision = pre_rule_decision;
    let initial_enforcement = rule_enforcement_action(input.selected_rule, input.boundary);
    if input.selected_rule.is_none()
        && matches!(
            input.boundary,
            BoundaryKind::NetworkConnect | BoundaryKind::NetworkProbe
        )
    {
        event_decision = decision_merge(event_decision, DecisionKind::Block);
    }

    let rule_requested = match input.selected_rule {
        Some(action) => requested_decision_for_rule(action),
        None => DecisionKind::Allow,
    };
    let rule_row_effective = if input.selected_rule.is_some() {
        decision_merge(event_decision, rule_requested)
    } else {
        event_decision
    };
    if input.selected_rule.is_some() && matches!(input.recorded, RuleRowDecision::Enforced) {
        event_decision = rule_row_effective;
    }

    let postprocess_sees_rule_decision = event_decision;

    // Stage 3 & 4: Postprocess -> Logging
    let before_post = event_decision;
    if input.postprocess_applied {
        event_decision = decision_merge(event_decision, input.postprocess_decision);
    }
    let logging_sees_post_decision = event_decision;
    if input.logging_applied {
        event_decision = decision_merge(event_decision, input.logging_decision);
    }

    #[cfg(mutant_post_before_rules)]
    let stages = StageSnapshot {
        pre_rule_decision: event_decision,
        postprocess_sees_rule_decision,
        logging_sees_post_decision,
        rule_row_previous_decision: event_decision,
        rule_row_requested_decision: rule_requested,
        rule_row_effective_decision: rule_row_effective,
    };
    #[cfg(not(mutant_post_before_rules))]
    let stages = StageSnapshot {
        pre_rule_decision,
        postprocess_sees_rule_decision,
        logging_sees_post_decision,
        rule_row_previous_decision: pre_rule_decision,
        rule_row_requested_decision: rule_requested,
        rule_row_effective_decision: rule_row_effective,
    };

    // Stage 5: Row planning + Stage 6: Plugin escalation
    let plugin_decision = merge_post_rule_plugin_decision(pre_rule_decision, before_post, event_decision);
    let final_enforcement = escalate_enforcement(plugin_decision, initial_enforcement);

    let rule_requested_ask = matches!(initial_enforcement, EnforcementAction::Ask);
    let emit_ask_row = should_emit_pending_ask(input.recorded, rule_requested_ask, final_enforcement);
    let any_plugin_ran = input.preprocess_applied || input.postprocess_applied || input.logging_applied;
    let emit_plugin_exec_row = input.matched_rule_count == 0 && any_plugin_ran;
    let emit_decision_row = input.selected_rule.is_some();

    let planned_rows = (if emit_plugin_exec_row { 1usize } else { 0usize })
        + (if emit_decision_row { 1usize } else { 0usize })
        + input.matched_rule_count
        + (if emit_ask_row { 1usize } else { 0usize });

    #[cfg(mutant_supplemental_on_primary_fail)]
    let supplemental_rows_written = planned_rows;
    #[cfg(not(mutant_supplemental_on_primary_fail))]
    let supplemental_rows_written = if input.primary_admitted { planned_rows } else { 0 };

    PlannedOutcome {
        primary_admitted: input.primary_admitted,
        final_enforcement,
        final_event_decision: event_decision,
        emit_plugin_exec_row,
        emit_decision_row,
        rule_row_count: input.matched_rule_count,
        emit_ask_row,
        has_ask_id: emit_ask_row,
        supplemental_rows_written,
        stages,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ask_overridden_by_block_plugin_emits_zero_ask_rows() {
        let out = plan_boundary_and_rule_rows(BoundaryPlanInput {
            boundary: BoundaryKind::File,
            initial_decision: DecisionKind::Allow,
            preprocess_applied: false,
            preprocess_decision: DecisionKind::Allow,
            selected_rule: Some(RuleAction::Ask),
            matched_rule_count: 1,
            recorded: RuleRowDecision::Enforced,
            postprocess_applied: true,
            postprocess_decision: DecisionKind::Block,
            logging_applied: true,
            logging_decision: DecisionKind::Allow,
            primary_admitted: true,
        });
        assert_eq!(out.final_enforcement, EnforcementAction::Block);
        assert!(!out.emit_ask_row);
        assert!(!out.has_ask_id);
        assert_eq!(out.supplemental_rows_written, 2);
        assert_eq!(out.stages.rule_row_previous_decision, DecisionKind::Allow);
    }

    #[test]
    fn primary_admission_refusal_emits_zero_supplemental_rows() {
        let out = plan_boundary_and_rule_rows(BoundaryPlanInput {
            boundary: BoundaryKind::ProcessExec,
            initial_decision: DecisionKind::Allow,
            preprocess_applied: true,
            preprocess_decision: DecisionKind::Allow,
            selected_rule: Some(RuleAction::Block),
            matched_rule_count: 2,
            recorded: RuleRowDecision::Enforced,
            postprocess_applied: false,
            postprocess_decision: DecisionKind::Allow,
            logging_applied: false,
            logging_decision: DecisionKind::Allow,
            primary_admitted: false,
        });
        assert_eq!(out.final_enforcement, EnforcementAction::Block);
        assert_eq!(out.supplemental_rows_written, 0);
    }
}
