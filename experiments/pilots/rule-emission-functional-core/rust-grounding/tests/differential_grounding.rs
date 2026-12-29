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

use std::collections::BTreeMap;

use capsem_config::{DetectionLevel, SecurityPluginConfig, SecurityPluginMode, SecurityRuleSource};
use capsem_core::net::policy_config::{SecurityRuleProfile, SecurityRuleSet};
use capsem_core::security_engine::{
    evaluate_security_boundary, FileSecurityEvent, RuntimeSecurityEventType, SecurityDecisionKind,
    SecurityEnforcementAction, SecurityEvent, DUMMY_EICAR_TEST_STRING,
};
use proptest::prelude::*;
use rule_emission_contracts::{
    plan_boundary_and_rule_rows, BoundaryKind, BoundaryPlanInput, DecisionKind, EnforcementAction, RuleAction,
    RuleRowDecision,
};

fn map_action_str(s: &str) -> RuleAction {
    match s {
        "allow" => RuleAction::Allow,
        "ask" => RuleAction::Ask,
        "block" => RuleAction::Block,
        "postprocess" => RuleAction::Postprocess,
        _ => unreachable!(),
    }
}

fn map_plugin_mode(mode: SecurityPluginMode) -> (bool, DecisionKind) {
    match mode {
        SecurityPluginMode::Disable => (false, DecisionKind::Allow),
        SecurityPluginMode::Allow | SecurityPluginMode::Rewrite => (true, DecisionKind::Allow),
        SecurityPluginMode::Ask => (true, DecisionKind::Ask),
        SecurityPluginMode::Block => (true, DecisionKind::Block),
    }
}

fn map_enforcement(action: SecurityEnforcementAction) -> EnforcementAction {
    match action {
        SecurityEnforcementAction::Allow => EnforcementAction::Allow,
        SecurityEnforcementAction::Ask => EnforcementAction::Ask,
        SecurityEnforcementAction::Block => EnforcementAction::Block,
    }
}

fn map_decision(kind: SecurityDecisionKind) -> DecisionKind {
    match kind {
        SecurityDecisionKind::Allow => DecisionKind::Allow,
        SecurityDecisionKind::Ask => DecisionKind::Ask,
        SecurityDecisionKind::Block => DecisionKind::Block,
    }
}

fn plugin_mode_strat() -> impl Strategy<Value = SecurityPluginMode> {
    prop_oneof![
        Just(SecurityPluginMode::Disable),
        Just(SecurityPluginMode::Allow),
        Just(SecurityPluginMode::Rewrite),
        Just(SecurityPluginMode::Ask),
        Just(SecurityPluginMode::Block),
    ]
}

fn rule_action_strat() -> impl Strategy<Value = Option<&'static str>> {
    prop_oneof![
        Just(None),
        Just(Some("allow")),
        Just(Some("ask")),
        Just(Some("block")),
        Just(Some("postprocess")),
    ]
}

fn compile_file_rules(action: Option<&str>) -> SecurityRuleSet {
    let Some(action) = action else {
        return SecurityRuleSet::new(Vec::new());
    };
    let toml = format!(
        r#"
[profiles.rules.file_guard]
name = "file_guard"
action = "{action}"
priority = 10
detection_level = "high"
reason = "rule verdict {action}"
match = 'has(file.export.path)'
"#
    );
    let profile = SecurityRuleProfile::parse_toml(&toml).unwrap();
    SecurityRuleSet::compile_profile(&profile, SecurityRuleSource::User).unwrap()
}

fn build_plugin_policy(
    pre_mode: SecurityPluginMode,
    post_mode: SecurityPluginMode,
    log_mode: SecurityPluginMode,
) -> BTreeMap<String, SecurityPluginConfig> {
    let mut map = BTreeMap::new();
    for (id, mode) in [
        ("dummy_pre_eicar", pre_mode),
        ("dummy_post_allow", post_mode),
        ("log_sanitizer", log_mode),
    ] {
        map.insert(
            id.to_string(),
            SecurityPluginConfig {
                mode,
                detection_level: DetectionLevel::High,
                content: Default::default(),
            },
        );
    }
    map
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn proptest_evaluate_security_boundary_matches_functional_core_contract(
        rule_action in rule_action_strat(),
        pre_mode in plugin_mode_strat(),
        pre_has_eicar in any::<bool>(),
        post_mode in plugin_mode_strat(),
    ) {
        let rules = compile_file_rules(rule_action);
        let policy = build_plugin_policy(pre_mode, post_mode, SecurityPluginMode::Disable);
        let content = if pre_has_eicar {
            DUMMY_EICAR_TEST_STRING.to_string()
        } else {
            "clean payload".to_string()
        };
        let event = SecurityEvent::new(RuntimeSecurityEventType::FileExport).with_file(FileSecurityEvent {
            export_path: Some("/workspace/out.txt".into()),
            export_content: Some(content),
            ..Default::default()
        });
        let evaluated = evaluate_security_boundary(&rules, policy, event).expect("boundary evaluates");

        let (pre_applied, pre_decision) = if pre_has_eicar {
            map_plugin_mode(pre_mode)
        } else {
            (false, DecisionKind::Allow)
        };
        let (post_applied, post_decision) = map_plugin_mode(post_mode);
        let model = plan_boundary_and_rule_rows(BoundaryPlanInput {
            boundary: BoundaryKind::File,
            initial_decision: DecisionKind::Allow,
            preprocess_applied: pre_applied,
            preprocess_decision: pre_decision,
            selected_rule: rule_action.map(map_action_str),
            matched_rule_count: usize::from(rule_action.is_some()),
            recorded: RuleRowDecision::Enforced,
            postprocess_applied: post_applied,
            postprocess_decision: post_decision,
            logging_applied: false,
            logging_decision: DecisionKind::Allow,
            primary_admitted: true,
        });

        prop_assert_eq!(map_enforcement(evaluated.enforcement.action), model.final_enforcement);
        prop_assert_eq!(map_decision(evaluated.event.decision.effective), model.final_event_decision);
    }
}
