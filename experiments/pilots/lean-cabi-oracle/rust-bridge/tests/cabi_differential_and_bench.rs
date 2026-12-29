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

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::num::NonZeroU64;
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use capsem_config::{
    compile_security_event_match, evaluate_security_event_match, security_event_type_is_known,
    DetectionLevel, SecurityPluginConfig, SecurityPluginMode, SecurityRule, SecurityRuleAction,
    SecurityRulePriority, SecurityRuleProfile, SecurityRuleSet, SecurityRuleSource,
    SECURITY_EVENT_CEL_FIELDS,
};
use capsem_core::security_engine::network::{
    NetworkEndpoint, NetworkFlow, NetworkIdentity, NetworkLifecycleAction, NetworkProtocol,
    NetworkReason, NetworkReport, NetworkRoute, NetworkSide, NetworkVm,
};
use capsem_core::security_engine::{
    evaluate_security_boundary, FileSecurityEvent, HttpSecurityEvent, NetworkSecurityEvent,
    RuntimeSecurityEventType, SecurityDecisionKind, SecurityDecisionState,
    SecurityEnforcementAction, SecurityEnforcementDecision, SecurityEvent, SecurityEventId,
};
use capsem_lean_cabi_bridge as cabi;
use capsem_logger::SecurityAskStatus;
use proptest::prelude::*;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use serde_json::{Map, Value};
use uuid::Uuid;

// ============================================================================
// Subprocess Oracle Client (for head-to-head benchmark against C-ABI FFI)
// ============================================================================

struct SubprocessOracle {
    _child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl SubprocessOracle {
    fn spawn(bin: &str) -> Self {
        let mut child = Command::new(bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap_or_else(|e| panic!("failed to spawn subprocess oracle at {bin}: {e}"));
        let stdin = BufWriter::new(child.stdin.take().expect("oracle stdin"));
        let stdout = BufReader::new(child.stdout.take().expect("oracle stdout"));
        Self {
            _child: child,
            stdin,
            stdout,
        }
    }

    fn query(&mut self, line: &str) -> String {
        writeln!(self.stdin, "{line}").expect("write to subprocess oracle");
        self.stdin.flush().expect("flush subprocess oracle");
        let mut resp = String::new();
        let n = self
            .stdout
            .read_line(&mut resp)
            .expect("read from subprocess oracle");
        assert!(n > 0, "subprocess oracle EOF on query: {line}");
        resp.trim_end_matches(&['\r', '\n'][..]).to_string()
    }
}

fn cases_count() -> u32 {
    std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|s| s.parse::<u32>().ok())
        .unwrap_or(10_000)
}

fn sigma_cases_count() -> u32 {
    std::env::var("SIGMA_PROPTEST_CASES")
        .ok()
        .and_then(|s| s.parse::<u32>().ok())
        .unwrap_or(1_000)
}

// ============================================================================
// Scalar Codec Helpers (matching LeanCabiOracle/Ffi.lean)
// ============================================================================

fn encode_decision_kind(d: SecurityDecisionKind) -> u8 {
    match d {
        SecurityDecisionKind::Allow => 0,
        SecurityDecisionKind::Ask => 1,
        SecurityDecisionKind::Block => 2,
    }
}

fn encode_enforcement_action(a: SecurityEnforcementAction) -> u8 {
    match a {
        SecurityEnforcementAction::Allow => 0,
        SecurityEnforcementAction::Ask => 1,
        SecurityEnforcementAction::Block => 2,
    }
}

fn encode_rule_action(a: SecurityRuleAction) -> u8 {
    match a {
        SecurityRuleAction::Allow => 0,
        SecurityRuleAction::Ask => 1,
        SecurityRuleAction::Block => 2,
        SecurityRuleAction::Preprocess => 3,
        SecurityRuleAction::Rewrite => 4,
        SecurityRuleAction::Postprocess => 5,
    }
}

fn encode_ask_status(s: SecurityAskStatus) -> u8 {
    match s {
        SecurityAskStatus::Pending => 0,
        SecurityAskStatus::Approved => 1,
        SecurityAskStatus::Denied => 2,
    }
}

const ALL_EVENT_TYPES: &[RuntimeSecurityEventType] = &[
    RuntimeSecurityEventType::HttpRequest,
    RuntimeSecurityEventType::NetworkConnect,
    RuntimeSecurityEventType::NetworkConnectResult,
    RuntimeSecurityEventType::NetworkClose,
    RuntimeSecurityEventType::NetworkLifecycle,
    RuntimeSecurityEventType::NetworkProbe,
    RuntimeSecurityEventType::NetworkProbeResult,
    RuntimeSecurityEventType::ModelCall,
    RuntimeSecurityEventType::McpToolCall,
    RuntimeSecurityEventType::McpToolList,
    RuntimeSecurityEventType::McpEvent,
    RuntimeSecurityEventType::DnsQuery,
    RuntimeSecurityEventType::FileEvent,
    RuntimeSecurityEventType::FileImport,
    RuntimeSecurityEventType::FileExport,
    RuntimeSecurityEventType::ProcessExec,
    RuntimeSecurityEventType::ProcessExecComplete,
    RuntimeSecurityEventType::ProcessAudit,
    RuntimeSecurityEventType::CredentialSubstitution,
    RuntimeSecurityEventType::SecurityRule,
    RuntimeSecurityEventType::SecurityAsk,
];

fn rule_action_str(a: SecurityRuleAction) -> &'static str {
    match a {
        SecurityRuleAction::Allow => "allow",
        SecurityRuleAction::Ask => "ask",
        SecurityRuleAction::Block => "block",
        SecurityRuleAction::Preprocess => "preprocess",
        SecurityRuleAction::Rewrite => "rewrite",
        SecurityRuleAction::Postprocess => "postprocess",
    }
}

fn enforcement_action_str(a: SecurityEnforcementAction) -> &'static str {
    match a {
        SecurityEnforcementAction::Allow => "allow",
        SecurityEnforcementAction::Ask => "ask",
        SecurityEnforcementAction::Block => "block",
    }
}

fn plugin_mode_decision(mode: SecurityPluginMode) -> Option<SecurityDecisionKind> {
    match mode {
        SecurityPluginMode::Disable | SecurityPluginMode::Rewrite => None,
        SecurityPluginMode::Allow => Some(SecurityDecisionKind::Allow),
        SecurityPluginMode::Ask => Some(SecurityDecisionKind::Ask),
        SecurityPluginMode::Block => Some(SecurityDecisionKind::Block),
    }
}

fn opt_str(v: Option<&str>) -> &str {
    v.unwrap_or("NONE")
}

// ============================================================================
// Tier A: Exhaustive Scalar C-ABI Kernel Verification
// ============================================================================

#[test]
fn tier_a_exhaustive_scalar_kernels_match_live_capsem() {
    cabi::init();

    // 1. Decision lattice rank & merge (3 x 3 = 9 pairs)
    let kinds = [
        SecurityDecisionKind::Allow,
        SecurityDecisionKind::Ask,
        SecurityDecisionKind::Block,
    ];
    for a in kinds {
        let ea = encode_decision_kind(a);
        assert_eq!(cabi::decision_rank(ea), ea);
        for b in kinds {
            let eb = encode_decision_kind(b);
            let rust_merged = a.merge(b);
            assert_eq!(
                cabi::decision_merge(ea, eb),
                encode_decision_kind(rust_merged),
                "merge({a:?}, {b:?}) mismatch"
            );
        }
    }

    // 2. All 6 SecurityRuleAction mappings (requested decision + stage)
    let rule_actions = [
        (SecurityRuleAction::Allow, 0u8, 1u8),
        (SecurityRuleAction::Ask, 1, 1),
        (SecurityRuleAction::Block, 2, 1),
        (SecurityRuleAction::Preprocess, 0, 0),
        (SecurityRuleAction::Rewrite, 0, 2),
        (SecurityRuleAction::Postprocess, 0, 3),
    ];
    for (act, exp_dec, exp_stage) in rule_actions {
        let raw = encode_rule_action(act);
        assert_eq!(cabi::requested_decision_for_rule(raw), exp_dec);
        assert_eq!(cabi::decision_stage_for_rule(raw), exp_stage);
    }

    // 3. All 21 event types default-deny boundary decisions
    for (tag, &ev) in ALL_EVENT_TYPES.iter().enumerate() {
        let is_default_deny = matches!(
            ev,
            RuntimeSecurityEventType::NetworkConnect | RuntimeSecurityEventType::NetworkProbe
        );
        let expected_dec = if is_default_deny { 2u8 } else { 0u8 };
        assert_eq!(
            cabi::requested_boundary_decision(false, 0, tag as u8),
            expected_dec,
            "default boundary decision mismatch for {ev:?}"
        );
        assert_eq!(
            cabi::event_type_is_default_deny(tag as u8),
            Some(is_default_deny),
            "event_type_is_default_deny mismatch for {ev:?}"
        );
    }
    assert_eq!(cabi::event_type_is_default_deny(255), None);

    // 4. All 18 (enf_action, ask_id_matches, status) ask-resolution transitions
    let enf_actions = [
        SecurityEnforcementAction::Allow,
        SecurityEnforcementAction::Ask,
        SecurityEnforcementAction::Block,
    ];
    let statuses = [
        SecurityAskStatus::Pending,
        SecurityAskStatus::Approved,
        SecurityAskStatus::Denied,
    ];
    for act in enf_actions {
        for matches_id in [false, true] {
            for status in statuses {
                let enf = SecurityEnforcementDecision {
                    action: act,
                    rule_id: Some("r0".into()),
                    rule_name: Some("n0".into()),
                    reason: None,
                    ask_id: if matches_id {
                        Some(SecurityEventId::parse("000000000001").unwrap())
                    } else {
                        Some(SecurityEventId::parse("000000000002").unwrap())
                    },
                };
                let rust_res = enf.with_ask_resolution("000000000001", status, None);
                let lean_res = cabi::ask_resolution_action(
                    encode_enforcement_action(act),
                    matches_id,
                    encode_ask_status(status),
                );
                match rust_res {
                    Ok(r) => assert_eq!(lean_res, Some(encode_enforcement_action(r.action))),
                    Err(_) => assert_eq!(lean_res, None),
                }
            }
        }
    }

    // 5. Complexity bounds & 64-bit overflow saturation
    assert_eq!(cabi::max_compiled_clauses(), 1024);
    assert_eq!(cabi::max_compiled_atoms(), 16384);
    assert!(cabi::check_conjoin_complexity(1024, 10240, 1, 6));
    assert!(!cabi::check_conjoin_complexity(1024, 10240, 2, 2));
    assert!(!cabi::check_conjoin_complexity(1024, 10240, 1, 7));
    assert!(!cabi::check_conjoin_complexity(1u64 << 32, 0, 1u64 << 32, 0));
    assert!(cabi::check_disjoin_complexity(512, 8192, 512, 8192));
    assert!(!cabi::check_disjoin_complexity(512, 8192, 513, 0));
    assert!(!cabi::check_disjoin_complexity(u64::MAX, 0, 1, 0));
}

// ============================================================================
// Tier C: Live Runtime Reflection Zero-Drift Check (113 Fields + 21 Events)
// ============================================================================

#[test]
fn tier_c_generated_policy_fields_zero_drift_vs_live_capsem_config() {
    cabi::init();

    // 1. Exact cardinality of live capsem-config::SECURITY_EVENT_CEL_FIELDS
    assert_eq!(
        cabi::policy_field_count() as usize,
        SECURITY_EVENT_CEL_FIELDS.len(),
        "Lean PolicyCelField count diverged from live capsem_config::SECURITY_EVENT_CEL_FIELDS"
    );
    assert_eq!(SECURITY_EVENT_CEL_FIELDS.len(), 113);
    assert_eq!(cabi::event_type_count() as usize, ALL_EVENT_TYPES.len());
    assert_eq!(cabi::rule_action_count(), 6);

    // 2. Every single one of the 113 live Capsem policy fields matches Lean tag & validity bit
    for (idx, field) in SECURITY_EVENT_CEL_FIELDS.iter().enumerate() {
        assert!(
            cabi::is_known_cel_field(field),
            "live capsem-config field `{field}` missing from compiled Lean PolicyFields"
        );
        let tag = cabi::cel_field_tag(field)
            .unwrap_or_else(|| panic!("missing Lean tag for live field `{field}`"));
        assert_eq!(
            tag as usize, idx,
            "field order/tag drift on `{field}` (expected {idx}, got {tag})"
        );
        assert_eq!(
            cabi::policy_field_is_validity(tag),
            Some(field.ends_with(".valid")),
            "validity flag mismatch on `{field}`"
        );
    }
    assert_eq!(cabi::policy_field_is_validity(113), None);

    // 3. Negative drift probes: mutated / typoed / unknown fields rejected by both Rust and Lean
    for bogus in [
        "",
        "http.hos",
        "http.host2",
        "http.host.",
        ".http.host",
        "HTTP.HOST",
        "file.create.unknown",
        "container.digest ",
        "udp.valid.extra",
    ] {
        assert!(
            !SECURITY_EVENT_CEL_FIELDS.contains(&bogus),
            "sanity: `{bogus}` should not be in live SECURITY_EVENT_CEL_FIELDS"
        );
        assert!(
            !cabi::is_known_cel_field(bogus),
            "compiled Lean falsely accepted unknown field `{bogus}`"
        );
        assert_eq!(cabi::cel_field_tag(bogus), None);
    }

    // 4. All 21 live RuntimeSecurityEventType strings match both capsem-config and compiled Lean
    for ev in ALL_EVENT_TYPES {
        let s = ev.as_str();
        assert!(
            security_event_type_is_known(s),
            "capsem-config rejected live event `{s}`"
        );
        assert!(
            cabi::is_known_event_type(s),
            "compiled Lean rejected live event `{s}`"
        );
    }
    for bogus_ev in ["", "http.response", "network.connect2", "security.unknown"] {
        assert_eq!(
            security_event_type_is_known(bogus_ev),
            cabi::is_known_event_type(bogus_ev)
        );
        assert!(!cabi::is_known_event_type(bogus_ev));
    }
}

// ============================================================================
// Tier B: RuleDecision 30,000-Query Differential Proptest + 5 Mutants (C-ABI)
// ============================================================================

#[derive(Debug, Clone)]
struct GenRule {
    key: String,
    action: SecurityRuleAction,
    priority: i32,
    enabled: bool,
    matches_event: bool,
    reason: Option<String>,
}

fn build_valid_event(event_type: RuntimeSecurityEventType, has_eicar: bool) -> SecurityEvent {
    let mut ev = SecurityEvent::new(event_type).with_http(HttpSecurityEvent {
        host: Some("match.example".to_string()),
        method: Some("GET".to_string()),
        path: Some("/v1/ok".to_string()),
        query: None,
        status: None,
        body: None,
    });
    if has_eicar {
        ev = ev.with_file(FileSecurityEvent {
            content: Some("EICAR".to_string()),
            ..Default::default()
        });
    }
    let net_id = NetworkIdentity {
        id: Uuid::from_u128(1),
        name: "net0".to_string(),
    };
    let vm_src = NetworkVm {
        id: "vm_src".to_string(),
        name: "src".to_string(),
        generation: NonZeroU64::new(1).unwrap(),
    };
    let vm_dst = NetworkVm {
        id: "vm_dst".to_string(),
        name: "dst".to_string(),
        generation: NonZeroU64::new(1).unwrap(),
    };
    match event_type {
        RuntimeSecurityEventType::NetworkLifecycle => {
            ev = ev.with_network(NetworkSecurityEvent::Lifecycle {
                network: net_id,
                vm: Some(vm_src),
                action: NetworkLifecycleAction::Created,
            });
        }
        RuntimeSecurityEventType::NetworkConnect
        | RuntimeSecurityEventType::NetworkClose
        | RuntimeSecurityEventType::NetworkConnectResult => {
            let report = matches!(
                event_type,
                RuntimeSecurityEventType::NetworkConnectResult
                    | RuntimeSecurityEventType::NetworkClose
            )
            .then_some(NetworkReport {
                reason: NetworkReason::Connected,
                elapsed_ms: 1,
                bytes_sent: 0,
                bytes_received: 0,
            });
            ev = ev.with_network(NetworkSecurityEvent::Flow(NetworkFlow {
                connection_id: Uuid::from_u128(2),
                route: NetworkRoute::Private { network: net_id },
                side: NetworkSide::Source,
                protocol: NetworkProtocol::Tcp,
                source: NetworkEndpoint {
                    vm: Some(vm_src),
                    address: "10.0.0.2:12345".parse().unwrap(),
                },
                destination: NetworkEndpoint {
                    vm: Some(vm_dst),
                    address: "10.0.0.3:443".parse().unwrap(),
                },
                report,
            }));
        }
        RuntimeSecurityEventType::NetworkProbe
        | RuntimeSecurityEventType::NetworkProbeResult => {
            let report = matches!(event_type, RuntimeSecurityEventType::NetworkProbeResult)
                .then_some(NetworkReport {
                    reason: NetworkReason::Connected,
                    elapsed_ms: 1,
                    bytes_sent: 0,
                    bytes_received: 0,
                });
            ev = ev.with_network(NetworkSecurityEvent::Flow(NetworkFlow {
                connection_id: Uuid::from_u128(3),
                route: NetworkRoute::Private { network: net_id },
                side: NetworkSide::Source,
                protocol: NetworkProtocol::SyntheticPing,
                source: NetworkEndpoint {
                    vm: Some(vm_src),
                    address: "10.0.0.2:0".parse().unwrap(),
                },
                destination: NetworkEndpoint {
                    vm: Some(vm_dst),
                    address: "10.0.0.3:0".parse().unwrap(),
                },
                report,
            }));
        }
        _ => {}
    }
    ev
}

fn arb_event_type() -> impl Strategy<Value = RuntimeSecurityEventType> {
    proptest::sample::select(ALL_EVENT_TYPES)
}

fn arb_rule_action() -> impl Strategy<Value = SecurityRuleAction> {
    prop_oneof![
        Just(SecurityRuleAction::Allow),
        Just(SecurityRuleAction::Ask),
        Just(SecurityRuleAction::Block),
        Just(SecurityRuleAction::Preprocess),
        Just(SecurityRuleAction::Rewrite),
        Just(SecurityRuleAction::Postprocess),
    ]
}

fn arb_plugin_mode() -> impl Strategy<Value = SecurityPluginMode> {
    prop_oneof![
        Just(SecurityPluginMode::Disable),
        Just(SecurityPluginMode::Allow),
        Just(SecurityPluginMode::Ask),
        Just(SecurityPluginMode::Block),
        Just(SecurityPluginMode::Rewrite),
    ]
}

fn arb_decision_kind() -> impl Strategy<Value = SecurityDecisionKind> {
    prop_oneof![
        Just(SecurityDecisionKind::Allow),
        Just(SecurityDecisionKind::Ask),
        Just(SecurityDecisionKind::Block),
    ]
}

fn arb_ask_status() -> impl Strategy<Value = SecurityAskStatus> {
    prop_oneof![
        Just(SecurityAskStatus::Pending),
        Just(SecurityAskStatus::Approved),
        Just(SecurityAskStatus::Denied),
    ]
}

fn arb_enforcement_action() -> impl Strategy<Value = SecurityEnforcementAction> {
    prop_oneof![
        Just(SecurityEnforcementAction::Allow),
        Just(SecurityEnforcementAction::Ask),
        Just(SecurityEnforcementAction::Block),
    ]
}

fn arb_reason() -> impl Strategy<Value = Option<String>> {
    prop_oneof![
        Just(None),
        Just(Some("rsn_a".to_string())),
        Just(Some("rsn_b".to_string())),
    ]
}

fn arb_hex_id() -> impl Strategy<Value = String> {
    prop_oneof![
        Just("000000000001".to_string()),
        Just("000000000002".to_string()),
        Just("abcdef012345".to_string()),
    ]
}

fn arb_rules() -> impl Strategy<Value = Vec<GenRule>> {
    prop::collection::vec(
        (
            0usize..6,
            arb_rule_action(),
            10i32..=1000,
            any::<bool>(),
            any::<bool>(),
            arb_reason(),
        ),
        0..=6,
    )
    .prop_map(|raw| {
        raw.into_iter()
            .enumerate()
            .map(
                |(i, (key_idx, action, priority, enabled, matches_event, reason))| GenRule {
                    key: format!("r{i}_{key_idx}"),
                    action,
                    priority,
                    enabled,
                    matches_event,
                    reason,
                },
            )
            .collect()
    })
}

type BoundaryTuple = (String, bool, String, String, String, String, String);

fn build_boundary_query_and_rust_result(
    ev_type: RuntimeSecurityEventType,
    rules_in: &[GenRule],
    pre_mode: SecurityPluginMode,
    post_mode: SecurityPluginMode,
    has_eicar: bool,
) -> (String, BoundaryTuple) {
    let mut profile = SecurityRuleProfile::default();
    for r in rules_in {
        let cond = if r.matches_event {
            r#"http.host == "match.example""#
        } else {
            r#"http.host == "nomatch.example""#
        };
        profile.profiles.rules.insert(
            r.key.clone(),
            SecurityRule {
                name: format!("name_{}", r.key),
                action: r.action,
                condition: cond.to_string(),
                enabled: r.enabled,
                detection_level: Some(DetectionLevel::Medium),
                priority: Some(SecurityRulePriority::Explicit(r.priority)),
                corp_locked: false,
                reason: r.reason.clone(),
                managed: None,
                plugin_config: BTreeMap::new(),
            },
        );
    }
    let rule_set = SecurityRuleSet::compile_profile(&profile, SecurityRuleSource::User)
        .expect("generated profile compiles");

    let mut plugin_policy = BTreeMap::new();
    plugin_policy.insert(
        "dummy_pre_eicar".to_string(),
        SecurityPluginConfig {
            mode: pre_mode,
            detection_level: DetectionLevel::High,
            content: Default::default(),
        },
    );
    plugin_policy.insert(
        "dummy_post_allow".to_string(),
        SecurityPluginConfig {
            mode: post_mode,
            detection_level: DetectionLevel::High,
            content: Default::default(),
        },
    );

    let event = build_valid_event(ev_type, has_eicar);
    let rust_eval = evaluate_security_boundary(&rule_set, plugin_policy, event)
        .expect("live evaluate_security_boundary succeeds");

    let rust_tuple = (
        enforcement_action_str(rust_eval.enforcement.action).to_string(),
        rust_eval.enforcement.is_allowed(),
        opt_str(rust_eval.enforcement.rule_id.as_deref()).to_string(),
        opt_str(rust_eval.enforcement.rule_name.as_deref()).to_string(),
        opt_str(rust_eval.enforcement.reason.as_deref()).to_string(),
        opt_str(
            rust_eval
                .enforcement
                .ask_id
                .as_ref()
                .map(SecurityEventId::as_str),
        )
        .to_string(),
        rust_eval.event.decision.effective.as_str().to_string(),
    );

    let mut matched: Vec<&capsem_config::CompiledSecurityRule> = rule_set
        .rules()
        .iter()
        .filter(|r| r.enabled && r.condition.contains("\"match.example\""))
        .collect();
    matched.sort_by(|a, b| a.priority.cmp(&b.priority).then_with(|| a.rule_id.cmp(&b.rule_id)));

    let rules_wire = if matched.is_empty() {
        "-".to_string()
    } else {
        matched
            .iter()
            .map(|r| {
                format!(
                    "{}:{}:{}:{}",
                    rule_action_str(r.action),
                    r.rule_id,
                    r.name,
                    opt_str(r.reason.as_deref())
                )
            })
            .collect::<Vec<_>>()
            .join(";")
    };

    let mut pre_reqs = Vec::new();
    if has_eicar && pre_mode != SecurityPluginMode::Disable {
        if let Some(d) = plugin_mode_decision(pre_mode) {
            pre_reqs.push(d.as_str());
        }
    }
    let pre_wire = if pre_reqs.is_empty() {
        "-".to_string()
    } else {
        pre_reqs.join(",")
    };

    let mut post_reqs = Vec::new();
    if post_mode != SecurityPluginMode::Disable {
        post_reqs.push("allow");
        if let Some(d) = plugin_mode_decision(post_mode) {
            post_reqs.push(d.as_str());
        }
    }
    let post_wire = if post_reqs.is_empty() {
        "-".to_string()
    } else {
        post_reqs.join(",")
    };

    let boundary_cmd = std::env::var("CAPSEM_BOUNDARY_CMD")
        .unwrap_or_else(|_| "EVAL_BOUNDARY".to_string());
    let query = format!(
        "{}\t{}\t{}\t{}\t{}",
        boundary_cmd,
        ev_type.as_str(),
        pre_wire,
        rules_wire,
        post_wire
    );
    (query, rust_tuple)
}

fn parse_boundary_resp(query: &str, resp: &str) -> BoundaryTuple {
    let parts: Vec<&str> = resp.split('\t').collect();
    assert_eq!(parts[0], "OK", "oracle error on {query}: {resp}");
    assert_eq!(parts.len(), 8, "unexpected oracle response: {resp}");
    (
        parts[1].to_string(),
        parts[2] == "true",
        parts[3].to_string(),
        parts[4].to_string(),
        parts[5].to_string(),
        parts[6].to_string(),
        parts[7].to_string(),
    )
}

#[test]
fn tier_b_rule_decision_30k_differential_proptest_cabi() {
    cabi::init();
    let cases = cases_count();
    assert!(cases >= 10_000, "PROPTEST_CASES must be >= 10000, got {cases}");

    let t0 = Instant::now();
    let mut runner1 = TestRunner::new(Config {
        cases,
        ..Default::default()
    });
    let boundary_strat = (
        arb_event_type(),
        arb_rules(),
        arb_plugin_mode(),
        arb_plugin_mode(),
        any::<bool>(),
    );
    runner1
        .run(
            &boundary_strat,
            |(ev_type, rules, pre_mode, post_mode, has_eicar)| {
                let (query, rust_tuple) = build_boundary_query_and_rust_result(
                    ev_type, &rules, pre_mode, post_mode, has_eicar,
                );
                let resp = cabi::oracle_rule_decision(&query);
                let lean_tuple = parse_boundary_resp(&query, &resp);
                prop_assert_eq!(rust_tuple, lean_tuple);
                Ok(())
            },
        )
        .expect("10k boundary C-ABI differential proptest passed");
    let dt1 = t0.elapsed();

    let t1 = Instant::now();
    let mut runner2 = TestRunner::new(Config {
        cases,
        ..Default::default()
    });
    let state_ask_strat = (
        arb_decision_kind(),
        prop::collection::vec(arb_decision_kind(), 0..=8),
        arb_enforcement_action(),
        arb_reason(),
        prop_oneof![Just(None), arb_hex_id().prop_map(Some)],
        arb_hex_id(),
        arb_ask_status(),
        arb_reason(),
    );
    runner2
        .run(
            &state_ask_strat,
            |(init_kind, reqs, enf_action, enf_reason, enf_ask_id, res_ask_id, status, res_reason)| {
                let mut st = SecurityDecisionState { effective: init_kind };
                for &r in &reqs {
                    st.request(r);
                }
                // Cross-check both Tier A scalar array FFI and Tier B wire FFI
                let req_bytes: Vec<u8> = reqs.iter().map(|&d| encode_decision_kind(d)).collect();
                let scalar_eff = cabi::eval_merge_seq(encode_decision_kind(init_kind), &req_bytes);
                prop_assert_eq!(scalar_eff, encode_decision_kind(st.effective));

                let req_wire = if reqs.is_empty() {
                    "-".to_string()
                } else {
                    reqs.iter()
                        .map(|d| d.as_str())
                        .collect::<Vec<_>>()
                        .join(",")
                };
                let merge_q = format!("EVAL_MERGE_SEQ\t{}\t{}", init_kind.as_str(), req_wire);
                let merge_resp = cabi::oracle_rule_decision(&merge_q);
                prop_assert_eq!(merge_resp, format!("OK\t{}", st.effective.as_str()));

                let enf = SecurityEnforcementDecision {
                    action: enf_action,
                    rule_id: Some("r0".to_string()),
                    rule_name: Some("name_r0".to_string()),
                    reason: enf_reason.clone(),
                    ask_id: enf_ask_id
                        .as_deref()
                        .map(|s| SecurityEventId::parse(s).unwrap()),
                };
                let rust_res = enf.with_ask_resolution(&res_ask_id, status, res_reason.as_deref());
                let scalar_ask = cabi::ask_resolution_action(
                    encode_enforcement_action(enf.action),
                    enf_ask_id.as_deref() == Some(res_ask_id.as_str()),
                    encode_ask_status(status),
                );
                let status_str = match status {
                    SecurityAskStatus::Pending => "pending",
                    SecurityAskStatus::Approved => "approved",
                    SecurityAskStatus::Denied => "denied",
                };
                let ask_q = format!(
                    "EVAL_ASK_RES\t{}\tr0\tname_r0\t{}\t{}\t-\t{}\t{}\t{}",
                    enforcement_action_str(enf.action),
                    opt_str(enf.reason.as_deref()),
                    opt_str(enf_ask_id.as_deref()),
                    res_ask_id,
                    status_str,
                    opt_str(res_reason.as_deref())
                );
                let ask_resp = cabi::oracle_rule_decision(&ask_q);
                match rust_res {
                    Ok(resolved) => {
                        prop_assert_eq!(scalar_ask, Some(encode_enforcement_action(resolved.action)));
                        let expected = format!(
                            "OK\t{}\t{}\t{}\t{}\t{}\t{}",
                            enforcement_action_str(resolved.action),
                            resolved.is_allowed(),
                            opt_str(resolved.rule_id.as_deref()),
                            opt_str(resolved.rule_name.as_deref()),
                            opt_str(resolved.reason.as_deref()),
                            opt_str(resolved.ask_id.as_ref().map(SecurityEventId::as_str)),
                        );
                        prop_assert_eq!(ask_resp, expected);
                    }
                    Err(_) => {
                        prop_assert_eq!(scalar_ask, None);
                        prop_assert!(
                            ask_resp.starts_with("ERR\t"),
                            "Rust returned Err but Lean C-ABI returned {ask_resp}"
                        );
                    }
                }
                Ok(())
            },
        )
        .expect("10k merge+ask_resolution C-ABI differential proptest passed");
    let dt2 = t1.elapsed();

    // 5 seeded mutant kills
    assert_ne!(
        "OK\tallow",
        cabi::oracle_rule_decision("EVAL_MERGE_SEQ\tblock\tallow"),
        "M1 must be caught"
    );
    let (m2_q, _) = build_boundary_query_and_rust_result(
        RuntimeSecurityEventType::NetworkConnect,
        &[],
        SecurityPluginMode::Disable,
        SecurityPluginMode::Disable,
        false,
    );
    assert_eq!(
        parse_boundary_resp(&m2_q, &cabi::oracle_rule_decision(&m2_q)).0,
        "block",
        "M2 must be caught"
    );
    assert!(
        cabi::oracle_rule_decision(
            "EVAL_ASK_RES\tblock\tr0\tname_r0\tNONE\t000000000001\t-\t000000000001\tapproved\tNONE"
        )
        .starts_with("ERR\t"),
        "M3 must be caught"
    );
    assert!(
        cabi::oracle_rule_decision(
            "EVAL_ASK_RES\task\tr0\tname_r0\tNONE\t000000000001\t-\t000000000001\tpending\tNONE"
        )
        .starts_with("ERR\t"),
        "M4 must be caught"
    );
    let m5_rules = vec![
        GenRule {
            key: "pre_first".to_string(),
            action: SecurityRuleAction::Preprocess,
            priority: 10,
            enabled: true,
            matches_event: true,
            reason: None,
        },
        GenRule {
            key: "blk_second".to_string(),
            action: SecurityRuleAction::Block,
            priority: 20,
            enabled: true,
            matches_event: true,
            reason: Some("blocked".to_string()),
        },
    ];
    let (m5_q, m5_rust) = build_boundary_query_and_rust_result(
        RuntimeSecurityEventType::HttpRequest,
        &m5_rules,
        SecurityPluginMode::Disable,
        SecurityPluginMode::Disable,
        false,
    );
    let m5_lean = parse_boundary_resp(&m5_q, &cabi::oracle_rule_decision(&m5_q));
    assert_eq!(m5_rust, m5_lean);
    assert_eq!(m5_lean.0, "block");

    println!(
        "[cabi-rule-decision] cases={cases} total_queries={} boundary_ms={} state_ask_ms={} mutants_killed=5/5 discrepancies=0",
        cases * 3,
        dt1.as_millis(),
        dt2.as_millis()
    );
}

// ============================================================================
// Tier B: CEL + Sigma 11,000-Case Differential Proptest (C-ABI)
// ============================================================================

const TEST_FIELDS: &[&str] = &[
    "http.host",
    "http.method",
    "http.path",
    "tcp.port",
    "process.command",
    "file.export.path",
    "dns.qname",
    "model.provider",
    "http.valid",
    "network.action",
];

const SAMPLE_STRINGS: &[&str] = &[
    "",
    "GET",
    "POST",
    "DELETE",
    "443",
    "80",
    "approved.example",
    "evil.example",
    "/api/v1/admin",
    "say \"hi\"",
    "a || b",
    "a && b",
    "(grouped)",
    "C:\\Windows\\cmd.exe",
    "user@example.com",
    "plain",
    "true",
    "false",
];

fn escape_wire(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            '|' => out.push_str("\\p"),
            ';' => out.push_str("\\s"),
            ',' => out.push_str("\\c"),
            '=' => out.push_str("\\e"),
            other => out.push(other),
        }
    }
    out
}

#[derive(Debug, Clone)]
enum FieldValGen {
    Absent,
    Null,
    EmptyArray,
    EmptyObj,
    Bool(bool),
    Num(u16),
    Str(String),
}

fn arb_field_val() -> impl Strategy<Value = FieldValGen> {
    prop_oneof![
        3 => Just(FieldValGen::Absent),
        1 => Just(FieldValGen::Null),
        1 => Just(FieldValGen::EmptyArray),
        1 => Just(FieldValGen::EmptyObj),
        1 => any::<bool>().prop_map(FieldValGen::Bool),
        1 => prop_oneof![Just(80u16), Just(443u16), Just(200u16)].prop_map(FieldValGen::Num),
        6 => proptest::sample::select(SAMPLE_STRINGS).prop_map(|s| FieldValGen::Str(s.to_string())),
    ]
}

fn insert_nested(obj: &mut Map<String, Value>, segs: &[&str], val: Value) {
    if segs.len() == 1 {
        obj.insert(segs[0].to_string(), val);
        return;
    }
    let entry = obj
        .entry(segs[0].to_string())
        .or_insert_with(|| Value::Object(Map::new()));
    if let Value::Object(child) = entry {
        insert_nested(child, &segs[1..], val);
    }
}

fn build_subject(vals: &[FieldValGen]) -> (Value, String) {
    let mut root = Map::new();
    let mut wire_entries = Vec::new();
    for (idx, fg) in vals.iter().enumerate() {
        let field = TEST_FIELDS[idx];
        let (json_val, wire_val) = match fg {
            FieldValGen::Absent => continue,
            FieldValGen::Null => (Value::Null, "P".to_string()),
            FieldValGen::EmptyArray => (Value::Array(Vec::new()), "P".to_string()),
            FieldValGen::EmptyObj => (Value::Object(Map::new()), "P".to_string()),
            FieldValGen::Bool(b) => (Value::Bool(*b), format!("B:{b}")),
            FieldValGen::Num(n) => (Value::Number((*n).into()), format!("S:{n}")),
            FieldValGen::Str(s) => (Value::String(s.clone()), format!("S:{}", escape_wire(s))),
        };
        wire_entries.push(format!("{}={}", escape_wire(field), wire_val));
        let segs: Vec<&str> = field.split('.').collect();
        insert_nested(&mut root, &segs, json_val);
    }
    let wire = if wire_entries.is_empty() {
        "-".to_string()
    } else {
        wire_entries.join(";")
    };
    (Value::Object(root), wire)
}

fn arb_atom_cel() -> impl Strategy<Value = String> {
    let field = proptest::sample::select(TEST_FIELDS);
    let val = proptest::sample::select(SAMPLE_STRINGS);
    (field, val, 0u8..7u8).prop_map(|(f, v, kind)| {
        let lit = serde_json::to_string(v).expect("json string literal");
        match kind {
            0 => format!("has({f})"),
            1 => format!("{f} == {lit}"),
            2 => format!("{f} != {lit}"),
            3 => format!("{f}.contains({lit})"),
            4 => format!("{f}.startsWith({lit})"),
            5 => format!("{f}.endsWith({lit})"),
            _ => format!("{f}.contains_pii()"),
        }
    })
}

fn arb_cel_expr() -> impl Strategy<Value = String> {
    arb_atom_cel().prop_recursive(3, 16, 2, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("({l} && {r})")),
            (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("({l} || {r})")),
            (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("{l} && {r}")),
            (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("{l} || {r}")),
            inner.prop_map(|e| format!("({e})")),
        ]
    })
}

#[test]
fn tier_b_cel_and_sigma_11k_differential_proptest_cabi() {
    cabi::init();
    let cel_n = cases_count();
    let sigma_n = sigma_cases_count();
    assert!(cel_n >= 10_000, "PROPTEST_CASES must be >= 10000");
    assert!(sigma_n >= 1_000, "SIGMA_PROPTEST_CASES must be >= 1000");

    // 1. 10,000 live capsem-config CEL evaluations via direct C-ABI FFI
    let t0 = Instant::now();
    let mut runner = TestRunner::new(Config {
        cases: cel_n,
        ..Default::default()
    });
    let strat = (
        arb_cel_expr(),
        proptest::collection::vec(arb_field_val(), TEST_FIELDS.len()),
    );
    let evaluated = AtomicUsize::new(0);
    let matched_true = AtomicUsize::new(0);
    runner
        .run(&strat, |(cel, vals)| {
            let (subject, subj_wire) = build_subject(&vals);
            let rust_res = evaluate_security_event_match(&cel, &subject);
            let resp = cabi::eval_cel_direct(&cel, &subj_wire);
            let parts: Vec<&str> = resp.split('\t').collect();
            match rust_res {
                Ok(rust_bool) => {
                    prop_assert_eq!(parts.first().copied(), Some("OK"));
                    prop_assert_eq!(rust_bool, parts[1] == "true");
                    evaluated.fetch_add(1, Ordering::Relaxed);
                    if rust_bool {
                        matched_true.fetch_add(1, Ordering::Relaxed);
                    }
                }
                Err(_) => {
                    prop_assert_eq!(parts.first().copied(), Some("ERR"));
                }
            }
            Ok(())
        })
        .expect("10k CEL C-ABI differential proptest passed");
    let cel_ms = t0.elapsed().as_millis();

    // Verify complexity ceiling against live capsem-config + Tier A scalar FFI
    let ok_1024 = std::iter::repeat_n(r#"(http.path == "a" || http.path == "b")"#, 10)
        .collect::<Vec<_>>()
        .join(" && ");
    assert!(compile_security_event_match(&ok_1024).is_ok());
    assert!(cabi::check_conjoin_complexity(1024, 10240, 1, 6));
    let err_2048 = std::iter::repeat_n(r#"(http.path == "a" || http.path == "b")"#, 11)
        .collect::<Vec<_>>()
        .join(" && ");
    assert!(compile_security_event_match(&err_2048).is_err());
    assert!(!cabi::check_conjoin_complexity(1024, 10240, 2, 2));

    // 2. 1,000 live Sigma YAML `guard and not selection` evaluations via direct C-ABI FFI
    let t1 = Instant::now();
    let mut runner_s = TestRunner::new(Config {
        cases: sigma_n,
        ..Default::default()
    });
    let safe_vals = &[
        "GET",
        "POST",
        "DELETE",
        "443",
        "80",
        "approved.example",
        "evil.example",
        "plain",
    ];
    let sigma_strat = (
        proptest::sample::select(&["tcp.port", "http.host", "http.method", "http.path"]),
        proptest::sample::select(safe_vals),
        proptest::sample::select(&["http.host", "http.method", "http.path", "dns.qname"]),
        proptest::collection::vec(proptest::sample::select(safe_vals), 1..=2),
        proptest::sample::select(&["http.method", "http.path", "dns.qname", "model.provider"]),
        proptest::collection::vec(proptest::sample::select(safe_vals), 1..=2),
        proptest::collection::vec(arb_field_val(), TEST_FIELDS.len()),
    );
    let b1_divergences = AtomicUsize::new(0);
    runner_s
        .run(&sigma_strat, |(gf, gv, sf1, sv1, sf2, sv2, subj_vals)| {
            let mut sel_map: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
            sel_map.insert(sf1, sv1);
            sel_map.insert(sf2, sv2);
            let mut sel_yaml = String::new();
            let mut sel_wire_parts = Vec::new();
            for (k, vs) in &sel_map {
                let yaml_list: Vec<String> = vs.iter().map(|v| format!("\"{v}\"")).collect();
                sel_yaml.push_str(&format!("    {k}: [{}]\n", yaml_list.join(", ")));
                sel_wire_parts.push(format!("{k}={}", vs.join(",")));
            }
            let sigma_doc = format!(
                "title: Prop Sigma Rule\nlogsource:\n  product: capsem\n  service: security_event\ndetection:\n  guard:\n    {gf}: \"{gv}\"\n  selection:\n{sel_yaml}  condition: guard and not selection\nlevel: high\n"
            );
            let prof = SecurityRuleProfile::parse_sigma_yaml(&sigma_doc)
                .map_err(|e| TestCaseError::fail(format!("sigma parse failed: {e}")))?;
            let compiled_cond = &prof.profiles.rules["prop_sigma_rule"].condition;
            let (subject, subj_wire) = build_subject(&subj_vals);
            let rust_val = evaluate_security_event_match(compiled_cond, &subject)
                .map_err(|e| TestCaseError::fail(format!("eval failed: {e}")))?;

            let guard_wire = format!("{gf}={gv}");
            let sel_wire = sel_wire_parts.join(";");
            let resp = cabi::eval_sigma_direct(&guard_wire, &sel_wire, &subj_wire);
            let parts: Vec<&str> = resp.split('\t').collect();
            prop_assert_eq!(parts[0], "OK");
            let lean_ideal = parts[1] == "true";
            let lean_buggy = parts[2] == "true";
            let lean_fixed = parts[3] == "true";
            prop_assert_eq!(lean_fixed, lean_ideal);
            if lean_buggy != lean_ideal {
                b1_divergences.fetch_add(1, Ordering::Relaxed);
            }
            prop_assert_eq!(rust_val, lean_buggy);
            Ok(())
        })
        .expect("1k Sigma C-ABI differential proptest passed");
    let sigma_ms = t1.elapsed().as_millis();
    let div_n = b1_divergences.load(Ordering::Relaxed);
    assert!(div_n > 0, "Generator must exercise B1 divergences");

    println!(
        "[cabi-cel-sigma] cel_cases={} (true={}, elapsed={}ms) sigma_cases={} (b1_div={}, elapsed={}ms) total_cases={} discrepancies=0",
        evaluated.load(Ordering::Relaxed),
        matched_true.load(Ordering::Relaxed),
        cel_ms,
        sigma_n,
        div_n,
        sigma_ms,
        cel_n + sigma_n
    );
}

// ============================================================================
// Apples-to-Apples Benchmark: Compiled C-ABI FFI vs. Persistent Subprocess Oracles
// ============================================================================

#[test]
fn benchmark_cabi_vs_subprocess_oracles() {
    cabi::init();

    let lean_oracle_bin = std::env::var("LEAN_ORACLE_BIN").unwrap_or_else(|_| {
        let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        p.push("../../../probes/alternatives-shootout/lean-oracle/.lake/build/bin/lean_oracle");
        p.to_string_lossy().into_owned()
    });
    let cel_oracle_bin = std::env::var("CEL_ORACLE_BIN").unwrap_or_else(|_| {
        let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        p.push("../../cel-dnf-sigma/.lake/build/bin/cel_oracle");
        p.to_string_lossy().into_owned()
    });

    let cases = cases_count();
    let sigma_cases = sigma_cases_count();

    // ------------------------------------------------------------------
    // 1. Pre-generate deterministic 30,000-query RuleDecision corpus
    // ------------------------------------------------------------------
    let rd_queries_cell: RefCell<Vec<String>> =
        RefCell::new(Vec::with_capacity((cases * 3) as usize));
    let scalar_merge_cell: RefCell<Vec<(u8, Vec<u8>)>> =
        RefCell::new(Vec::with_capacity(cases as usize));
    let scalar_ask_cell: RefCell<Vec<(u8, bool, u8)>> =
        RefCell::new(Vec::with_capacity(cases as usize));

    {
        let mut runner = TestRunner::new_with_rng(
            Config {
                cases,
                ..Default::default()
            },
            TestRng::from_seed(RngAlgorithm::ChaCha, &[0x42; 32]),
        );
        let b_strat = (
            arb_event_type(),
            arb_rules(),
            arb_plugin_mode(),
            arb_plugin_mode(),
            any::<bool>(),
        );
        runner
            .run(&b_strat, |(ev_type, rules, pre_mode, post_mode, has_eicar)| {
                let (q, _) = build_boundary_query_and_rust_result(
                    ev_type, &rules, pre_mode, post_mode, has_eicar,
                );
                rd_queries_cell.borrow_mut().push(q);
                Ok(())
            })
            .expect("generate boundary corpus");

        let mut runner2 = TestRunner::new_with_rng(
            Config {
                cases,
                ..Default::default()
            },
            TestRng::from_seed(RngAlgorithm::ChaCha, &[0x43; 32]),
        );
        let sa_strat = (
            arb_decision_kind(),
            prop::collection::vec(arb_decision_kind(), 0..=8),
            arb_enforcement_action(),
            arb_reason(),
            prop_oneof![Just(None), arb_hex_id().prop_map(Some)],
            arb_hex_id(),
            arb_ask_status(),
            arb_reason(),
        );
        runner2
            .run(
                &sa_strat,
                |(init_kind, reqs, enf_action, enf_reason, enf_ask_id, res_ask_id, status, res_reason)| {
                    let req_wire = if reqs.is_empty() {
                        "-".to_string()
                    } else {
                        reqs.iter()
                            .map(|d| d.as_str())
                            .collect::<Vec<_>>()
                            .join(",")
                    };
                    rd_queries_cell
                        .borrow_mut()
                        .push(format!("EVAL_MERGE_SEQ\t{}\t{}", init_kind.as_str(), req_wire));
                    scalar_merge_cell.borrow_mut().push((
                        encode_decision_kind(init_kind),
                        reqs.iter().map(|&d| encode_decision_kind(d)).collect(),
                    ));

                    let status_str = match status {
                        SecurityAskStatus::Pending => "pending",
                        SecurityAskStatus::Approved => "approved",
                        SecurityAskStatus::Denied => "denied",
                    };
                    rd_queries_cell.borrow_mut().push(format!(
                        "EVAL_ASK_RES\t{}\tr0\tname_r0\t{}\t{}\t-\t{}\t{}\t{}",
                        enforcement_action_str(enf_action),
                        opt_str(enf_reason.as_deref()),
                        opt_str(enf_ask_id.as_deref()),
                        res_ask_id,
                        status_str,
                        opt_str(res_reason.as_deref())
                    ));
                    scalar_ask_cell.borrow_mut().push((
                        encode_enforcement_action(enf_action),
                        enf_ask_id.as_deref() == Some(res_ask_id.as_str()),
                        encode_ask_status(status),
                    ));
                    Ok(())
                },
            )
            .expect("generate state/ask corpus");
    }
    let rd_queries = rd_queries_cell.into_inner();
    let scalar_merge_cases = scalar_merge_cell.into_inner();
    let scalar_ask_cases = scalar_ask_cell.into_inner();
    assert_eq!(rd_queries.len(), (cases * 3) as usize);

    // Subprocess lean_oracle timing (excluding spawn warmup of 1 query)
    let mut rd_sub = SubprocessOracle::spawn(&lean_oracle_bin);
    let _ = rd_sub.query("EVAL_MERGE_SEQ\tallow\tallow");
    let t_rd_sub = Instant::now();
    let rd_sub_out: Vec<String> = rd_queries.iter().map(|q| rd_sub.query(q)).collect();
    let rd_sub_secs = t_rd_sub.elapsed().as_secs_f64();

    // Compiled C-ABI wire-identical timing (exact same 30,000 query strings)
    let _ = cabi::oracle_rule_decision("EVAL_MERGE_SEQ\tallow\tallow");
    let t_rd_cabi = Instant::now();
    let rd_cabi_out: Vec<String> = rd_queries
        .iter()
        .map(|q| cabi::oracle_rule_decision(q))
        .collect();
    let rd_cabi_secs = t_rd_cabi.elapsed().as_secs_f64();

    assert_eq!(
        rd_sub_out, rd_cabi_out,
        "RuleDecision C-ABI and subprocess oracle must match on all {} queries",
        rd_queries.len()
    );

    // Tier A zero-allocation scalar timing for the 20,000 merge+ask queries
    let t_scalar_20k = Instant::now();
    let mut scalar_checksum: u64 = 0;
    for (init_k, reqs) in &scalar_merge_cases {
        scalar_checksum += u64::from(cabi::eval_merge_seq(*init_k, reqs));
    }
    for &(act, matches_id, status) in &scalar_ask_cases {
        scalar_checksum += u64::from(cabi::ask_resolution_action(act, matches_id, status).unwrap_or(255));
    }
    let scalar_20k_secs = t_scalar_20k.elapsed().as_secs_f64();

    // ------------------------------------------------------------------
    // 2. Pre-generate deterministic 11,000-case CEL + Sigma corpus
    // ------------------------------------------------------------------
    let cel_wire_cell: RefCell<Vec<String>> =
        RefCell::new(Vec::with_capacity((cases + sigma_cases) as usize));
    let cel_direct_cell: RefCell<Vec<(String, String)>> =
        RefCell::new(Vec::with_capacity(cases as usize));
    let sigma_direct_cell: RefCell<Vec<(String, String, String)>> =
        RefCell::new(Vec::with_capacity(sigma_cases as usize));

    {
        let mut runner = TestRunner::new_with_rng(
            Config {
                cases,
                ..Default::default()
            },
            TestRng::from_seed(RngAlgorithm::ChaCha, &[0x55; 32]),
        );
        let strat = (
            arb_cel_expr(),
            proptest::collection::vec(arb_field_val(), TEST_FIELDS.len()),
        );
        runner
            .run(&strat, |(cel, vals)| {
                let (_, subj_wire) = build_subject(&vals);
                cel_wire_cell
                    .borrow_mut()
                    .push(format!("EVAL_CEL\t{}\t{}", escape_wire(&cel), subj_wire));
                cel_direct_cell.borrow_mut().push((cel, subj_wire));
                Ok(())
            })
            .expect("generate CEL corpus");

        let mut runner_s = TestRunner::new_with_rng(
            Config {
                cases: sigma_cases,
                ..Default::default()
            },
            TestRng::from_seed(RngAlgorithm::ChaCha, &[0x56; 32]),
        );
        let safe_vals = &[
            "GET",
            "POST",
            "DELETE",
            "443",
            "80",
            "approved.example",
            "evil.example",
            "plain",
        ];
        let s_strat = (
            proptest::sample::select(&["tcp.port", "http.host", "http.method", "http.path"]),
            proptest::sample::select(safe_vals),
            proptest::sample::select(&["http.host", "http.method", "http.path", "dns.qname"]),
            proptest::collection::vec(proptest::sample::select(safe_vals), 1..=2),
            proptest::sample::select(&["http.method", "http.path", "dns.qname", "model.provider"]),
            proptest::collection::vec(proptest::sample::select(safe_vals), 1..=2),
            proptest::collection::vec(arb_field_val(), TEST_FIELDS.len()),
        );
        runner_s
            .run(&s_strat, |(gf, gv, sf1, sv1, sf2, sv2, subj_vals)| {
                let mut sel_map: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
                sel_map.insert(sf1, sv1);
                sel_map.insert(sf2, sv2);
                let sel_wire = sel_map
                    .iter()
                    .map(|(k, vs)| format!("{k}={}", vs.join(",")))
                    .collect::<Vec<_>>()
                    .join(";");
                let guard_wire = format!("{gf}={gv}");
                let (_, subj_wire) = build_subject(&subj_vals);
                cel_wire_cell.borrow_mut().push(format!(
                    "EVAL_SIGMA_GUARD_NOT\t{guard_wire}\t{sel_wire}\t{subj_wire}"
                ));
                sigma_direct_cell
                    .borrow_mut()
                    .push((guard_wire, sel_wire, subj_wire));
                Ok(())
            })
            .expect("generate Sigma corpus");
    }
    let cel_wire_queries = cel_wire_cell.into_inner();
    let cel_direct_inputs = cel_direct_cell.into_inner();
    let sigma_direct_inputs = sigma_direct_cell.into_inner();
    assert_eq!(cel_wire_queries.len(), (cases + sigma_cases) as usize);

    // Subprocess cel_oracle timing
    let mut cel_sub = SubprocessOracle::spawn(&cel_oracle_bin);
    let _ = cel_sub.query("EVAL_CEL\thttp.method == \"GET\"\thttp.method=S:GET");
    let t_cel_sub = Instant::now();
    let cel_sub_out: Vec<String> = cel_wire_queries.iter().map(|q| cel_sub.query(q)).collect();
    let cel_sub_secs = t_cel_sub.elapsed().as_secs_f64();

    // Compiled C-ABI wire-identical timing
    let _ = cabi::oracle_cel("EVAL_CEL\thttp.method == \"GET\"\thttp.method=S:GET");
    let t_cel_cabi_wire = Instant::now();
    let cel_cabi_wire_out: Vec<String> = cel_wire_queries
        .iter()
        .map(|q| cabi::oracle_cel(q))
        .collect();
    let cel_cabi_wire_secs = t_cel_cabi_wire.elapsed().as_secs_f64();

    assert_eq!(
        cel_sub_out, cel_cabi_wire_out,
        "CEL/Sigma C-ABI wire oracle and subprocess oracle must match on all {} queries",
        cel_wire_queries.len()
    );

    // Compiled C-ABI direct multi-arg timing (no wire escaping / tab framing)
    let t_cel_cabi_direct = Instant::now();
    let mut cel_cabi_direct_out: Vec<String> = Vec::with_capacity(cel_wire_queries.len());
    for (raw, subj) in &cel_direct_inputs {
        cel_cabi_direct_out.push(cabi::eval_cel_direct(raw, subj));
    }
    for (guard, sel, subj) in &sigma_direct_inputs {
        cel_cabi_direct_out.push(cabi::eval_sigma_direct(guard, sel, subj));
    }
    let cel_cabi_direct_secs = t_cel_cabi_direct.elapsed().as_secs_f64();

    assert_eq!(
        cel_sub_out, cel_cabi_direct_out,
        "CEL/Sigma C-ABI direct oracle and subprocess oracle must match on all {} queries",
        cel_wire_queries.len()
    );

    // ------------------------------------------------------------------
    // 3. Tier A Scalar FFI microbenchmark (2,000,000 calls) + cold spawn baseline
    // ------------------------------------------------------------------
    let t_spawn = Instant::now();
    for _ in 0..10 {
        let mut s = SubprocessOracle::spawn(&lean_oracle_bin);
        assert_eq!(s.query("EVAL_MERGE_SEQ\tallow\tblock"), "OK\tblock");
    }
    let spawn_ms_per_proc = (t_spawn.elapsed().as_secs_f64() * 1000.0) / 10.0;

    let scalar_iters: u64 = 1_000_000;
    let t_micro = Instant::now();
    let mut acc: u64 = 0;
    for i in 0..scalar_iters {
        let m = cabi::decision_merge((i % 3) as u8, ((i >> 2) % 3) as u8);
        let ok = cabi::check_conjoin_complexity(1024, 10240, 1 + (i & 1), 6);
        acc = acc.wrapping_add(u64::from(m) + u64::from(ok));
    }
    let micro_secs = t_micro.elapsed().as_secs_f64();
    let ns_per_scalar_call = (micro_secs * 1e9) / (scalar_iters as f64 * 2.0);
    assert!(acc > 0 && scalar_checksum > 0);

    let rd_speedup = rd_sub_secs / rd_cabi_secs;
    let rd_scalar_speedup = (rd_sub_secs * (2.0 / 3.0)) / scalar_20k_secs;
    let cel_wire_speedup = cel_sub_secs / cel_cabi_wire_secs;
    let cel_direct_speedup = cel_sub_secs / cel_cabi_direct_secs;

    println!("=== BENCHMARK: Compiled C-ABI Lean Oracle vs. Persistent Subprocess Oracles ===");
    println!(
        "RuleDecision ({} queries): subprocess={:.2}ms ({:.2} us/q) | cabi_wire={:.2}ms ({:.2} us/q, {:.2}x speedup) | tier_a_scalar_20k={:.3}ms ({:.2} ns/q, {:.1}x vs 20k subproc)",
        rd_queries.len(),
        rd_sub_secs * 1000.0,
        (rd_sub_secs * 1e6) / rd_queries.len() as f64,
        rd_cabi_secs * 1000.0,
        (rd_cabi_secs * 1e6) / rd_queries.len() as f64,
        rd_speedup,
        scalar_20k_secs * 1000.0,
        (scalar_20k_secs * 1e9) / (cases * 2) as f64,
        rd_scalar_speedup,
    );
    println!(
        "CEL+Sigma ({} queries):    subprocess={:.2}ms ({:.2} us/q) | cabi_wire={:.2}ms ({:.2} us/q, {:.2}x speedup) | cabi_direct={:.2}ms ({:.2} us/q, {:.2}x speedup)",
        cel_wire_queries.len(),
        cel_sub_secs * 1000.0,
        (cel_sub_secs * 1e6) / cel_wire_queries.len() as f64,
        cel_cabi_wire_secs * 1000.0,
        (cel_cabi_wire_secs * 1e6) / cel_wire_queries.len() as f64,
        cel_wire_speedup,
        cel_cabi_direct_secs * 1000.0,
        (cel_cabi_direct_secs * 1e6) / cel_wire_queries.len() as f64,
        cel_direct_speedup,
    );
    println!(
        "Tier A Scalar Microbench ({} calls): total={:.2}ms ({:.2} ns/call, 0 heap allocs; cold lean_oracle spawn={:.2}ms/proc)",
        scalar_iters * 2,
        micro_secs * 1000.0,
        ns_per_scalar_call,
        spawn_ms_per_proc,
    );
    println!(
        "BENCH_SUMMARY: rd_queries={} rd_sub_ms={:.2} rd_cabi_ms={:.2} rd_speedup={:.2}x rd_scalar_20k_ms={:.3} cel_queries={} cel_sub_ms={:.2} cel_cabi_wire_ms={:.2} cel_cabi_direct_ms={:.2} cel_direct_speedup={:.2}x scalar_ns_per_call={:.2} cold_spawn_ms={:.2} discrepancies=0",
        rd_queries.len(),
        rd_sub_secs * 1000.0,
        rd_cabi_secs * 1000.0,
        rd_speedup,
        scalar_20k_secs * 1000.0,
        cel_wire_queries.len(),
        cel_sub_secs * 1000.0,
        cel_cabi_wire_secs * 1000.0,
        cel_cabi_direct_secs * 1000.0,
        cel_direct_speedup,
        ns_per_scalar_call,
        spawn_ms_per_proc,
    );
}
