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
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

use capsem_config::{
    compile_security_event_match, evaluate_security_event_match, SecurityRuleProfile,
    SECURITY_EVENT_CEL_FIELDS,
};
use proptest::prelude::*;
use serde_json::{Map, Value};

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

struct OracleClient {
    _child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl OracleClient {
    fn spawn() -> Self {
        let bin = std::env::var("LEAN_ORACLE_BIN").unwrap_or_else(|_| {
            let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
            p.push("../.lake/build/bin/cel_oracle");
            p.to_string_lossy().into_owned()
        });
        let mut child = Command::new(&bin)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .unwrap_or_else(|e| panic!("failed to spawn Lean cel_oracle at {bin}: {e}"));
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
        assert!(n > 0, "lean cel_oracle EOF on query: {line}");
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
    arb_atom_cel().prop_recursive(
        3,  // depth
        16, // max nodes
        2,  // items per collection
        |inner| {
            prop_oneof![
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("({l} && {r})")),
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("({l} || {r})")),
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("{l} && {r}")),
                (inner.clone(), inner.clone()).prop_map(|(l, r)| format!("{l} || {r}")),
                inner.prop_map(|e| format!("({e})")),
            ]
        },
    )
}

#[test]
fn test_fields_are_valid_security_event_cel_fields() {
    for f in TEST_FIELDS {
        assert!(
            SECURITY_EVENT_CEL_FIELDS.contains(f),
            "field {f} must belong to SECURITY_EVENT_CEL_FIELDS"
        );
    }
}

#[test]
fn cel_ast_vs_live_capsem_config_10000_cases() {
    let n = cases_count();
    let started = Instant::now();
    let mut runner = proptest::test_runner::TestRunner::new(proptest::test_runner::Config {
        cases: n,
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
            let query = format!("EVAL_CEL\t{}\t{}", escape_wire(&cel), subj_wire);
            let resp = oracle().lock().unwrap().query(&query);
            let parts: Vec<&str> = resp.split('\t').collect();

            match rust_res {
                Ok(rust_bool) => {
                    prop_assert_eq!(
                        parts.first().copied(),
                        Some("OK"),
                        "Rust succeeded ({}) on `{}` but Lean oracle returned: {}",
                        rust_bool,
                        cel,
                        resp
                    );
                    let lean_bool = parts[1] == "true";
                    prop_assert_eq!(
                        rust_bool,
                        lean_bool,
                        "Semantic mismatch on `{}` with subject `{}` (Lean resp: {})",
                        cel,
                        subject,
                        resp
                    );
                    evaluated.fetch_add(1, Ordering::Relaxed);
                    if rust_bool {
                        matched_true.fetch_add(1, Ordering::Relaxed);
                    }
                }
                Err(rust_err) => {
                    prop_assert_eq!(
                        parts.first().copied(),
                        Some("ERR"),
                        "Rust rejected `{}` ({}) but Lean oracle accepted: {}",
                        cel,
                        rust_err,
                        resp
                    );
                }
            }
            Ok(())
        })
        .expect("10,000-case CEL differential proptest must pass with 0 discrepancies");

    let eval_n = evaluated.load(Ordering::Relaxed);
    let true_n = matched_true.load(Ordering::Relaxed);
    println!(
        "[cel-bridge] {eval_n}/{n} live capsem-config CEL evaluations matched Lean 4 cel_oracle with 0 discrepancies (true={true_n}, elapsed={} ms)",
        started.elapsed().as_millis()
    );
    assert!(eval_n >= n as usize);
}

#[test]
fn complexity_ceiling_matches_live_capsem_config() {
    // 2^10 = 1024 clauses, 10 * 1024 = 10240 atoms -> ACCEPTED
    let ok_1024 = std::iter::repeat_n(r#"(http.path == "a" || http.path == "b")"#, 10)
        .collect::<Vec<_>>()
        .join(" && ");
    assert!(
        compile_security_event_match(&ok_1024).is_ok(),
        "2^10 = 1024 clauses (10,240 atoms) must compile"
    );

    // 2^11 = 2048 > 1024 clauses -> REJECTED
    let err_2048 = std::iter::repeat_n(r#"(http.path == "a" || http.path == "b")"#, 11)
        .collect::<Vec<_>>()
        .join(" && ");
    let err = compile_security_event_match(&err_2048).expect_err("2^11 clauses must fail");
    assert!(err.contains("too complex"), "unexpected error: {err}");

    // 1024 clauses * 16 atoms = 16384 atoms -> ACCEPTED
    let ok_atoms = format!(
        "{ok_1024} && {}",
        std::iter::repeat_n(r#"tcp.port == "443""#, 6)
            .collect::<Vec<_>>()
            .join(" && ")
    );
    assert!(
        compile_security_event_match(&ok_atoms).is_ok(),
        "1024 clauses * 16 atoms = 16384 atoms must compile"
    );

    // 1024 clauses * 17 atoms = 17408 > 16384 atoms -> REJECTED
    let err_atoms = format!(
        "{ok_1024} && {}",
        std::iter::repeat_n(r#"tcp.port == "443""#, 7)
            .collect::<Vec<_>>()
            .join(" && ")
    );
    let err2 = compile_security_event_match(&err_atoms).expect_err("17408 atoms must fail");
    assert!(err2.contains("too complex"), "unexpected error: {err2}");

    // Cross-check exact same boundary on Lean oracle
    let resp_ok = oracle()
        .lock()
        .unwrap()
        .query("CHECK_CONJOIN\t1024\t10240\t1\t6");
    assert_eq!(resp_ok, "OK\taccept");
    let resp_err_c = oracle()
        .lock()
        .unwrap()
        .query("CHECK_CONJOIN\t1024\t10240\t2\t2");
    assert!(resp_err_c.starts_with("OK\treject"));
    let resp_err_a = oracle()
        .lock()
        .unwrap()
        .query("CHECK_CONJOIN\t1024\t10240\t1\t7");
    assert!(resp_err_a.starts_with("OK\treject"));
    // 64-bit overflow check: 2^32 * 2^32 saturates instead of wrapping to 0
    let resp_ovf = oracle()
        .lock()
        .unwrap()
        .query("CHECK_CONJOIN\t4294967296\t0\t4294967296\t0");
    assert!(resp_ovf.starts_with("OK\treject"));
}

#[test]
fn sigma_yaml_differential_and_b1a_b1b_verification() {
    let patched = std::env::var("CAPSEM_B1_PATCHED").as_deref() == Ok("1");

    // 1. Concrete Live Bug B1a (missing field) and B1b (JSON null -> PolicySubjectValue::Present)
    let yaml = "\
title: Guarded TLS Non HTTP
logsource:
  product: capsem
  service: security_event
detection:
  guard:
    tcp.port: 443
  selection:
    http.host: approved.example
    http.method: [GET, POST]
  condition: guard and not selection
level: high
";
    let profile = SecurityRuleProfile::parse_sigma_yaml(yaml).expect("sigma parses");
    let rule = &profile.profiles.rules["guarded_tls_non_http"];

    // B1a: missing http.host and http.method (raw TLS on port 443)
    let subj_b1a = serde_json::json!({"tcp": {"port": "443"}});
    let res_b1a = evaluate_security_event_match(&rule.condition, &subj_b1a).unwrap();

    // B1b: http.host approved, http.method is JSON null (PolicySubjectValue::Present!)
    let subj_b1b = serde_json::json!({"tcp": {"port": "443"}, "http": {"host": "approved.example", "method": null}});
    let res_b1b = evaluate_security_event_match(&rule.condition, &subj_b1b).unwrap();

    if patched {
        assert!(res_b1a, "Patched capsem-config must fire on B1a missing-field event (cond={})", rule.condition);
        assert!(res_b1b, "Patched capsem-config must fire on B1b null-field event (cond={})", rule.condition);
    } else {
        assert!(!res_b1a, "Unmodified capsem-config exhibits Live Bug B1a (fail-open on None)");
        assert!(!res_b1b, "Unmodified capsem-config exhibits Live Bug B1b (fail-open on null/Present)");
    }

    // 2. Differential proptest across 1,000 random Sigma YAML rules + 3-state subjects
    let sigma_cases: u32 = std::env::var("SIGMA_PROPTEST_CASES")
        .ok()
        .and_then(|s| s.parse::<u32>().ok())
        .unwrap_or(1_000);
    let started = Instant::now();
    let mut runner = proptest::test_runner::TestRunner::new(proptest::test_runner::Config {
        cases: sigma_cases,
        ..Default::default()
    });

    let safe_vals = &["GET", "POST", "DELETE", "443", "80", "approved.example", "evil.example", "plain"];
    let strat = (
        proptest::sample::select(&["tcp.port", "http.host", "http.method", "http.path"]),
        proptest::sample::select(safe_vals),
        proptest::sample::select(&["http.host", "http.method", "http.path", "dns.qname"]),
        proptest::collection::vec(proptest::sample::select(safe_vals), 1..=2),
        proptest::sample::select(&["http.method", "http.path", "dns.qname", "model.provider"]),
        proptest::collection::vec(proptest::sample::select(safe_vals), 1..=2),
        proptest::collection::vec(arb_field_val(), TEST_FIELDS.len()),
    );

    let b1_divergences_observed = AtomicUsize::new(0);
    runner
        .run(&strat, |(gf, gv, sf1, sv1, sf2, sv2, subj_vals)| {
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
                .map_err(|e| TestCaseError::fail(format!("sigma parse failed: {e}\n{sigma_doc}")))?;
            let compiled_cond = &prof.profiles.rules["prop_sigma_rule"].condition;
            let (subject, subj_wire) = build_subject(&subj_vals);
            let rust_val = evaluate_security_event_match(compiled_cond, &subject)
                .map_err(|e| TestCaseError::fail(format!("eval failed: {e}")))?;

            let guard_wire = format!("{gf}={gv}");
            let sel_wire = sel_wire_parts.join(";");
            let q = format!("EVAL_SIGMA_GUARD_NOT\t{guard_wire}\t{sel_wire}\t{subj_wire}");
            let resp = oracle().lock().unwrap().query(&q);
            let parts: Vec<&str> = resp.split('\t').collect();
            prop_assert_eq!(parts[0], "OK");
            let lean_ideal = parts[1] == "true";
            let lean_buggy = parts[2] == "true";
            let lean_fixed = parts[3] == "true";
            // Sanity: Lean theorem3d guarantees lean_fixed == lean_ideal universally
            prop_assert_eq!(lean_fixed, lean_ideal);
            if lean_buggy != lean_ideal {
                b1_divergences_observed.fetch_add(1, Ordering::Relaxed);
            }
            if patched {
                prop_assert_eq!(
                    rust_val,
                    lean_fixed,
                    "Patched Sigma mismatch: cond=`{}` subj=`{}`",
                    compiled_cond,
                    subject
                );
            } else {
                prop_assert_eq!(
                    rust_val,
                    lean_buggy,
                    "Unmodified Sigma mismatch vs Lean buggy model: cond=`{}` subj=`{}`",
                    compiled_cond,
                    subject
                );
            }
            Ok(())
        })
        .expect("Sigma YAML differential proptest must pass with 0 discrepancies");

    let div_n = b1_divergences_observed.load(Ordering::Relaxed);
    println!(
        "[sigma-bridge] {sigma_cases} live Sigma YAML cases matched Lean 4 ({} mode, B1 divergences in buggy model={div_n}, elapsed={} ms)",
        if patched { "PATCHED-FIXED" } else { "UNMODIFIED-BUGGY" },
        started.elapsed().as_millis()
    );
    assert!(
        div_n > 0,
        "Generator must exercise B1 missing/null-field cases"
    );
}
