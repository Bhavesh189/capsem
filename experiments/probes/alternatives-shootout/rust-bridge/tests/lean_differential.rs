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
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::num::NonZeroU64;
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

use capsem_config::{
    DetectionLevel, SecurityPluginConfig, SecurityPluginMode, SecurityRule, SecurityRuleAction,
    SecurityRulePriority, SecurityRuleProfile, SecurityRuleSet, SecurityRuleSource,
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
use capsem_logger::SecurityAskStatus;
use proptest::prelude::*;
use uuid::Uuid;

struct OracleClient {
    _child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl OracleClient {
    fn spawn() -> Self {
        let bin = std::env::var("LEAN_ORACLE_BIN").unwrap_or_else(|_| {
            let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
            p.push("../lean-oracle/.lake/build/bin/lean_oracle");
            p.to_string_lossy().into_owned()
        });
        let mut child = Command::new(&bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap_or_else(|e| panic!("failed to spawn Lean oracle at {bin}: {e}"));
        let stdin = BufWriter::new(child.stdin.take().expect("oracle stdin"));
        let stdout = BufReader::new(child.stdout.take().expect("oracle stdout"));
        Self {
            _child: child,
            stdin,
            stdout,
        }
    }

    fn query(&mut self, line: &str) -> String {
        writeln!(self.stdin, "{line}").expect("write to lean oracle");
        self.stdin.flush().expect("flush lean oracle");
        let mut resp = String::new();
        let n = self
            .stdout
            .read_line(&mut resp)
            .expect("read from lean oracle");
        assert!(n > 0, "lean oracle EOF on query: {line}");
        resp.trim_end_matches(&['\r', '\n'][..]).to_string()
    }
}

fn oracle() -> &'static Mutex<OracleClient> {
    static ORACLE: OnceLock<Mutex<OracleClient>> = OnceLock::new();
    ORACLE.get_or_init(|| Mutex::new(OracleClient::spawn()))
}

fn cases_count() -> u32 {
    std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|s| s.parse::<u32>().ok())
        .unwrap_or(10_000)
}

#[derive(Debug, Clone)]
struct GenRule {
    key: String,
    action: SecurityRuleAction,
    priority: i32,
    enabled: bool,
    matches_event: bool,
    reason: Option<String>,
}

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

fn decision_kind_str(d: SecurityDecisionKind) -> &'static str {
    d.as_str()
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
            let report = matches!(
                event_type,
                RuntimeSecurityEventType::NetworkProbeResult
            )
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
            .map(|(i, (key_idx, action, priority, enabled, matches_event, reason))| GenRule {
                key: format!("r{i}_{key_idx}"),
                action,
                priority,
                enabled,
                matches_event,
                reason,
            })
            .collect()
    })
}

fn eval_boundary_in_rust_and_oracle(
    ev_type: RuntimeSecurityEventType,
    rules_in: &[GenRule],
    pre_mode: SecurityPluginMode,
    post_mode: SecurityPluginMode,
    has_eicar: bool,
) -> (
    (String, bool, String, String, String, String, String),
    (String, bool, String, String, String, String, String),
) {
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
        decision_kind_str(rust_eval.event.decision.effective).to_string(),
    );

    // Build exact matched rule list in SecurityRuleSet priority order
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
            pre_reqs.push(decision_kind_str(d));
        }
    }
    let pre_wire = if pre_reqs.is_empty() {
        "-".to_string()
    } else {
        pre_reqs.join(",")
    };

    let mut post_reqs = Vec::new();
    if post_mode != SecurityPluginMode::Disable {
        // DummyPostAllowPlugin always emits Allow, followed by plugin_mode_decision(mode)
        post_reqs.push("allow");
        if let Some(d) = plugin_mode_decision(post_mode) {
            post_reqs.push(decision_kind_str(d));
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
    let resp = oracle().lock().unwrap().query(&query);
    let parts: Vec<&str> = resp.split('\t').collect();
    assert_eq!(parts[0], "OK", "oracle error on {query}: {resp}");
    assert_eq!(parts.len(), 8, "unexpected oracle response: {resp}");
    let lean_tuple = (
        parts[1].to_string(),
        parts[2] == "true",
        parts[3].to_string(),
        parts[4].to_string(),
        parts[5].to_string(),
        parts[6].to_string(),
        parts[7].to_string(),
    );
    (rust_tuple, lean_tuple)
}

#[test]
fn differential_bridge_10k_boundary_and_ask_traces() {
    let cases = cases_count();
    assert!(
        cases >= 10_000,
        "PROPTEST_CASES must be >= 10000, got {cases}"
    );

    // Warm up Lean oracle before timing
    let ping = oracle().lock().unwrap().query("EVAL_MERGE_SEQ\tallow\t-");
    assert_eq!(ping, "OK\tallow");

    let t0 = Instant::now();
    let mut runner1 = proptest::test_runner::TestRunner::new(ProptestConfig {
        cases,
        max_shrink_iters: 256,
        ..ProptestConfig::default()
    });
    let strat1 = (
        0usize..RuntimeSecurityEventType::ALL.len(),
        arb_rules(),
        arb_plugin_mode(),
        arb_plugin_mode(),
        any::<bool>(),
    );
    runner1
        .run(&strat1, |(ev_idx, rules, pre_mode, post_mode, has_eicar)| {
            let ev_type = RuntimeSecurityEventType::ALL[ev_idx];
            let (rust_out, lean_out) =
                eval_boundary_in_rust_and_oracle(ev_type, &rules, pre_mode, post_mode, has_eicar);
            prop_assert_eq!(rust_out, lean_out);
            Ok(())
        })
        .expect("10k evaluate_security_boundary differential proptest passed");
    let dt1 = t0.elapsed();

    let t1 = Instant::now();
    let mut runner2 = proptest::test_runner::TestRunner::new(ProptestConfig {
        cases,
        max_shrink_iters: 256,
        ..ProptestConfig::default()
    });
    let strat2 = (
        arb_decision_kind(),
        prop::collection::vec(arb_decision_kind(), 0..=8),
        arb_enforcement_action(),
        arb_reason(),
        prop::option::of(arb_hex_id()),
        arb_hex_id(),
        arb_ask_status(),
        arb_reason(),
    );
    runner2
        .run(
            &strat2,
            |(init_kind, reqs, enf_action, enf_reason, enf_ask_id, res_ask_id, status, res_reason)| {
                // 1. Live SecurityDecisionState::request & SecurityDecisionKind::merge
                let mut st = SecurityDecisionState { effective: init_kind };
                let mut folded = init_kind;
                for &r in &reqs {
                    let prev_expected = st.effective;
                    let (prev, eff) = st.request(r);
                    folded = folded.merge(r);
                    prop_assert_eq!(prev, prev_expected);
                    prop_assert_eq!(eff, folded);
                    prop_assert_eq!(st.effective, folded);
                }
                let req_wire = if reqs.is_empty() {
                    "-".to_string()
                } else {
                    reqs.iter()
                        .map(|d| decision_kind_str(*d))
                        .collect::<Vec<_>>()
                        .join(",")
                };
                let merge_q = format!(
                    "EVAL_MERGE_SEQ\t{}\t{}",
                    decision_kind_str(init_kind),
                    req_wire
                );
                let merge_resp = oracle().lock().unwrap().query(&merge_q);
                prop_assert_eq!(
                    merge_resp,
                    format!("OK\t{}", decision_kind_str(st.effective))
                );

                // 2. Live SecurityEnforcementDecision::with_ask_resolution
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
                let ask_resp = oracle().lock().unwrap().query(&ask_q);
                match rust_res {
                    Ok(resolved) => {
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
                        prop_assert!(
                            ask_resp.starts_with("ERR\t"),
                            "Rust returned Err but Lean returned {ask_resp}"
                        );
                    }
                }
                Ok(())
            },
        )
        .expect("10k merge+ask_resolution differential proptest passed");
    let dt2 = t1.elapsed();

    eprintln!(
        "DIFF_BRIDGE_OK: cases={cases} boundary_ms={} state_ask_ms={} total_oracle_queries={}",
        dt1.as_millis(),
        dt2.as_millis(),
        cases * 3
    );
}

#[test]
fn differential_bridge_catches_all_5_seeded_mutants() {
    // M1: merge(Block, Allow) mutantly returns Allow
    let m1_lean = oracle().lock().unwrap().query("EVAL_MERGE_SEQ\tblock\tallow");
    let m1_mutant = "OK\tallow";
    assert_ne!(m1_mutant, m1_lean, "M1 must be caught by Lean oracle");

    // M2: NetworkConnect with no rules mutantly returns Allow instead of Block
    let (_, m2_lean) = eval_boundary_in_rust_and_oracle(
        RuntimeSecurityEventType::NetworkConnect,
        &[],
        SecurityPluginMode::Disable,
        SecurityPluginMode::Disable,
        false,
    );
    assert_eq!(m2_lean.0, "block");
    let m2_mutant_action = "allow";
    assert_ne!(m2_mutant_action, m2_lean.0, "M2 must be caught by Lean oracle");

    // M3: Stale ask_id on escalated Block decision mutantly resolves to Allow
    let m3_lean = oracle().lock().unwrap().query(
        "EVAL_ASK_RES\tblock\tr0\tname_r0\tNONE\t000000000001\t-\t000000000001\tapproved\tNONE",
    );
    assert!(m3_lean.starts_with("ERR\t"), "Lean must reject M3: {m3_lean}");
    let m3_mutant = "OK\tallow\ttrue\tr0\tname_r0\tNONE\t000000000001";
    assert_ne!(m3_mutant, m3_lean, "M3 must be caught by Lean oracle");

    // M4: Pending ask mutantly resolves to Allow
    let m4_lean = oracle().lock().unwrap().query(
        "EVAL_ASK_RES\task\tr0\tname_r0\tNONE\t000000000001\t-\t000000000001\tpending\tNONE",
    );
    assert!(m4_lean.starts_with("ERR\t"), "Lean must reject M4: {m4_lean}");
    let m4_mutant = "OK\tallow\ttrue\tr0\tname_r0\tNONE\t000000000001";
    assert_ne!(m4_mutant, m4_lean, "M4 must be caught by Lean oracle");

    // M5: Preprocess rule mutantly treated as selected enforcement rule over Block rule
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
    let (rust_m5, lean_m5) = eval_boundary_in_rust_and_oracle(
        RuntimeSecurityEventType::HttpRequest,
        &m5_rules,
        SecurityPluginMode::Disable,
        SecurityPluginMode::Disable,
        false,
    );
    assert_eq!(rust_m5, lean_m5);
    assert_eq!(lean_m5.0, "block");
    assert_eq!(lean_m5.2, "profiles.rules.blk_second");
    assert_ne!("allow", lean_m5.0, "M5 must be caught by Lean oracle");
}
