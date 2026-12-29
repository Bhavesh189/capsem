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

#![cfg(feature = "patched-capsem")]

use std::collections::BTreeMap;
use std::time::SystemTime;

use capsem_config::{DetectionLevel, SecurityPluginConfig, SecurityPluginMode, SecurityRuleSource};
use capsem_core::net::policy_config::{SecurityRuleProfile, SecurityRuleSet};
use capsem_core::security_engine::{
    emit_explicit_file_security_write_and_rules_with_plugins, emit_matching_security_rules_with_plugins,
    emit_matching_security_rules_with_plugins_blocking, emit_process_exec_security_boundary,
    ExplicitFileSecurityEvent, HttpRequestSecurityEvent, HttpSecurityEvent, RuntimeSecurityEventType,
    SecurityEnforcementAction, SecurityEvent, SecurityEventId,
};
use capsem_logger::{DbWriter, ExecEvent, FileAction};
use rule_emission_contracts::{
    plan_boundary_and_rule_rows, BoundaryKind, BoundaryPlanInput, DecisionKind, EnforcementAction, RuleAction,
    RuleRowDecision,
};

fn map_action_str(s: &str) -> RuleAction {
    match s {
        "allow" => RuleAction::Allow,
        "ask" => RuleAction::Ask,
        "block" => RuleAction::Block,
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

fn compile_exec_rules(action: Option<&str>) -> SecurityRuleSet {
    let Some(action) = action else {
        return SecurityRuleSet::new(Vec::new());
    };
    let toml = format!(
        r#"
[profiles.rules.exec_guard]
name = "exec_guard"
action = "{action}"
priority = 10
detection_level = "high"
reason = "rule verdict {action}"
match = 'process.command.contains("curl")'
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

#[tokio::test]
async fn functional_core_boundaries_and_http_parity_match_model() {
    let cases = [
        (None, SecurityPluginMode::Disable, SecurityPluginMode::Disable, true),
        (Some("allow"), SecurityPluginMode::Disable, SecurityPluginMode::Ask, true),
        (Some("allow"), SecurityPluginMode::Disable, SecurityPluginMode::Block, true),
        (Some("ask"), SecurityPluginMode::Disable, SecurityPluginMode::Allow, true),
        (Some("ask"), SecurityPluginMode::Disable, SecurityPluginMode::Block, true),
        (Some("block"), SecurityPluginMode::Disable, SecurityPluginMode::Allow, true),
        (Some("block"), SecurityPluginMode::Allow, SecurityPluginMode::Block, false),
    ];

    for (rule_action, pre_mode, post_mode, primary_admitted) in cases {
        let tmp = tempfile::tempdir().unwrap();
        let db_path = tmp.path().join("session.db");
        let writer = DbWriter::open(&db_path, 32).unwrap();
        if !primary_admitted {
            writer.shutdown_blocking();
        }

        let rules = compile_exec_rules(rule_action);
        let policy = build_plugin_policy(pre_mode, post_mode, SecurityPluginMode::Rewrite);
        let exec_res = emit_process_exec_security_boundary(
            &writer,
            &rules,
            policy,
            ExecEvent {
                event_id: None,
                timestamp: SystemTime::now(),
                exec_id: 1,
                command: "curl https://example.test".into(),
                source: "api".into(),
                target: capsem_proto::ipc::ExecTarget::Vm,
                trace_id: None,
                process_name: None,
                credential_ref: None,
            },
        )
        .await
        .expect("exec boundary returns Ok");

        let (post_applied, post_decision) = map_plugin_mode(post_mode);
        let model = plan_boundary_and_rule_rows(BoundaryPlanInput {
            boundary: BoundaryKind::ProcessExec,
            initial_decision: DecisionKind::Allow,
            preprocess_applied: false,
            preprocess_decision: DecisionKind::Allow,
            selected_rule: rule_action.map(map_action_str),
            matched_rule_count: usize::from(rule_action.is_some()),
            recorded: RuleRowDecision::Enforced,
            postprocess_applied: post_applied,
            postprocess_decision: post_decision,
            logging_applied: true,
            logging_decision: DecisionKind::Allow,
            primary_admitted,
        });

        if !primary_admitted {
            assert!(exec_res.is_none());
        } else {
            let emission = exec_res.expect("primary admitted");
            assert_eq!(map_enforcement(emission.enforcement.action), model.final_enforcement);
            assert_eq!(emission.enforcement.ask_id.is_some(), model.has_ask_id);
            writer.flush().await;
            writer.shutdown_blocking();
            let conn = rusqlite::Connection::open(&db_path).unwrap();
            let ask_rows: i64 = conn
                .query_row("SELECT count(*) FROM security_ask_events", [], |r| r.get(0))
                .unwrap();
            assert_eq!(ask_rows, i64::from(model.emit_ask_row));
        }
    }

    let http_toml = r#"
[profiles.rules.query_block]
name = "query_block"
action = "block"
priority = 10
reason = "query blocked"
match = 'http.query.contains("secret=1")'
"#;
    let http_rules =
        SecurityRuleSet::compile_profile(&SecurityRuleProfile::parse_toml(http_toml).unwrap(), SecurityRuleSource::User)
            .unwrap();
    let http_policy = build_plugin_policy(
        SecurityPluginMode::Disable,
        SecurityPluginMode::Disable,
        SecurityPluginMode::Rewrite,
    );
    let http_event = SecurityEvent::new(RuntimeSecurityEventType::HttpRequest)
        .with_http(HttpSecurityEvent {
            host: Some("api.example".into()),
            query: Some("secret=1".into()),
            ..Default::default()
        })
        .with_http_request(HttpRequestSecurityEvent::new(
            "api.example",
            None,
            http::HeaderMap::new(),
            Some("secret=1".into()),
        ));
    let ta = tempfile::tempdir().unwrap();
    let wa = DbWriter::open(&ta.path().join("a.db"), 32).unwrap();
    let res_a = emit_matching_security_rules_with_plugins(
        &wa,
        SecurityEventId::new_uuid4(),
        RuntimeSecurityEventType::HttpRequest,
        &http_rules,
        http_policy.clone(),
        http_event.clone(),
        100,
    )
    .await
    .unwrap();
    wa.shutdown_blocking();

    let tb = tempfile::tempdir().unwrap();
    let wb = DbWriter::open(&tb.path().join("b.db"), 32).unwrap();
    let res_b = emit_matching_security_rules_with_plugins_blocking(
        &wb,
        SecurityEventId::new_uuid4(),
        RuntimeSecurityEventType::HttpRequest,
        &http_rules,
        http_policy,
        http_event,
        100,
    )
    .unwrap();
    wb.shutdown_blocking();

    assert_eq!(res_a.emitted, 1);
    assert_eq!(res_a.emitted, res_b.emitted);
    assert_eq!(res_a.enforcement.action, res_b.enforcement.action);

    let tf = tempfile::tempdir().unwrap();
    let wf = DbWriter::open(&tf.path().join("f.db"), 32).unwrap();
    let file_res = emit_explicit_file_security_write_and_rules_with_plugins(
        &wf,
        &compile_file_rules(Some("ask")),
        build_plugin_policy(
            SecurityPluginMode::Disable,
            SecurityPluginMode::Block,
            SecurityPluginMode::Disable,
        ),
        ExplicitFileSecurityEvent {
            action: FileAction::Exported,
            path: "/workspace/x.txt".into(),
            size: Some(4),
            content: Some("body".into()),
            mime_type: Some("text/plain".into()),
            trace_id: None,
            credential_ref: None,
        },
    )
    .await
    .unwrap()
    .unwrap();
    wf.shutdown_blocking();
    assert_eq!(file_res.enforcement.action, SecurityEnforcementAction::Block);
    assert!(file_res.enforcement.ask_id.is_none());
}
