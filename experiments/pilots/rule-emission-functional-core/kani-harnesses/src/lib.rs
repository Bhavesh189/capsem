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

#![cfg(kani)]

use rule_emission_contracts::*;

fn any_decision() -> DecisionKind {
    match kani::any::<u8>() % 3 {
        0 => DecisionKind::Allow,
        1 => DecisionKind::Ask,
        _ => DecisionKind::Block,
    }
}

fn any_rule_action() -> Option<RuleAction> {
    match kani::any::<u8>() % 7 {
        0 => None,
        1 => Some(RuleAction::Allow),
        2 => Some(RuleAction::Preprocess),
        3 => Some(RuleAction::Rewrite),
        4 => Some(RuleAction::Postprocess),
        5 => Some(RuleAction::Ask),
        _ => Some(RuleAction::Block),
    }
}

fn any_boundary() -> BoundaryKind {
    match kani::any::<u8>() % 5 {
        0 => BoundaryKind::File,
        1 => BoundaryKind::ProcessExec,
        2 => BoundaryKind::NetworkConnect,
        3 => BoundaryKind::NetworkProbe,
        _ => BoundaryKind::Other,
    }
}

fn any_recorded() -> RuleRowDecision {
    if kani::any::<bool>() {
        RuleRowDecision::Enforced
    } else {
        RuleRowDecision::AsArrived
    }
}

#[kani::proof]
fn proof_stage_order_and_monotonicity() {
    let matched_rule_count: usize = kani::any();
    kani::assume(matched_rule_count <= 8);
    let selected_rule = any_rule_action();
    if selected_rule.is_some() {
        kani::assume(matched_rule_count >= 1);
    } else {
        kani::assume(matched_rule_count == 0);
    }

    let input = BoundaryPlanInput {
        boundary: any_boundary(),
        initial_decision: any_decision(),
        preprocess_applied: kani::any(),
        preprocess_decision: any_decision(),
        selected_rule,
        matched_rule_count,
        recorded: any_recorded(),
        postprocess_applied: kani::any(),
        postprocess_decision: any_decision(),
        logging_applied: kani::any(),
        logging_decision: any_decision(),
        primary_admitted: kani::any(),
    };

    let out = plan_boundary_and_rule_rows(input);

    // Stage ordering: previous_decision is strictly pre-rule (preprocess only, never postprocess/logging).
    let expected_pre = if input.preprocess_applied {
        decision_merge(input.initial_decision, input.preprocess_decision)
    } else {
        input.initial_decision
    };
    assert_eq!(out.stages.pre_rule_decision, expected_pre);
    assert_eq!(out.stages.rule_row_previous_decision, expected_pre);
    if input.recorded == RuleRowDecision::Enforced {
        assert!(decision_rank(out.stages.postprocess_sees_rule_decision) >= decision_rank(expected_pre));
    }

    // Escalate-only monotonicity across all stages.
    assert!(enforcement_rank(out.final_enforcement) >= decision_rank(out.stages.pre_rule_decision));
    assert!(
        enforcement_rank(out.final_enforcement)
            >= decision_rank(requested_boundary_decision(input.selected_rule, input.boundary))
    );
    if input.postprocess_applied {
        assert!(enforcement_rank(out.final_enforcement) >= decision_rank(input.postprocess_decision));
    }
    if input.logging_applied {
        assert!(enforcement_rank(out.final_enforcement) >= decision_rank(input.logging_decision));
    }

    // Direct contract check on merge_post_rule_plugin_decision.
    let pre = any_decision();
    let before = any_decision();
    let after = any_decision();
    let merged = merge_post_rule_plugin_decision(pre, before, after);
    assert!(decision_rank(merged) >= decision_rank(pre));
    if before == after {
        assert_eq!(merged, pre);
    }

    // Reachability covers (non-vacuity).
    kani::cover!(out.final_enforcement == EnforcementAction::Allow);
    kani::cover!(out.final_enforcement == EnforcementAction::Ask && out.emit_ask_row);
    kani::cover!(out.final_enforcement == EnforcementAction::Ask && !out.emit_ask_row);
    kani::cover!(
        selected_rule == Some(RuleAction::Ask)
            && out.final_enforcement == EnforcementAction::Block
            && !out.emit_ask_row
    );
}

#[kani::proof]
fn proof_ask_alignment_and_fail_closed_conservation() {
    let matched_rule_count: usize = kani::any();
    kani::assume(matched_rule_count <= 8);

    let input = BoundaryPlanInput {
        boundary: any_boundary(),
        initial_decision: any_decision(),
        preprocess_applied: kani::any(),
        preprocess_decision: any_decision(),
        selected_rule: any_rule_action(),
        matched_rule_count,
        recorded: any_recorded(),
        postprocess_applied: kani::any(),
        postprocess_decision: any_decision(),
        logging_applied: kani::any(),
        logging_decision: any_decision(),
        primary_admitted: kani::any(),
    };

    let out = plan_boundary_and_rule_rows(input);

    // Ask row & ask_id alignment.
    assert_eq!(out.has_ask_id, out.emit_ask_row);
    if out.emit_ask_row {
        assert_eq!(out.final_enforcement, EnforcementAction::Ask);
        assert_eq!(input.recorded, RuleRowDecision::Enforced);
    }
    if input.recorded == RuleRowDecision::AsArrived {
        assert!(!out.emit_ask_row);
    }

    // Fail-closed primary admission + row conservation.
    if !input.primary_admitted {
        assert_eq!(out.supplemental_rows_written, 0);
    } else {
        let expected = usize::from(out.emit_plugin_exec_row)
            + usize::from(out.emit_decision_row)
            + out.rule_row_count
            + usize::from(out.emit_ask_row);
        assert_eq!(out.supplemental_rows_written, expected);
    }

    kani::cover!(!input.primary_admitted && out.supplemental_rows_written == 0);
    kani::cover!(input.primary_admitted && out.emit_plugin_exec_row && !out.emit_decision_row);
    kani::cover!(input.primary_admitted && out.emit_ask_row);
}
