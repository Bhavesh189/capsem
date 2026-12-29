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

use std::fs;
use std::path::PathBuf;

use capsem_config::{
    compile_security_event_match, evaluate_security_event_match, is_setting_corp_locked, resolve_settings,
    validate_security_event_match, PolicySource, ProviderRuleProfile, SecurityRuleAction, SecurityRuleProfile,
    SecurityRuleSet, SecurityRuleSource, SettingsFile,
};
use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct WitnessBundle {
    rule_witnesses: Vec<RuleWitness>,
    enforcement_shadow_witness: ShadowWitness,
    sigma_fail_open_witness: serde_json::Value,
    parse_parity_cases: Vec<ParseCase>,
}

#[derive(Debug, Deserialize)]
struct RuleWitness {
    rule_id: String,
    condition: String,
    event: serde_json::Value,
}

#[derive(Debug, Deserialize)]
struct ShadowWitness {
    fixture_toml: String,
    event: serde_json::Value,
    expected_winning_rule_id: String,
    shadowed_rule_id: String,
}

#[derive(Debug, Deserialize)]
struct ParseCase {
    condition: String,
    should_compile: bool,
}

fn capsem_src() -> PathBuf {
    PathBuf::from(std::env::var("CAPSEM_SRC").expect("CAPSEM_SRC must be set"))
}

#[test]
fn z3_witnesses_agree_with_unmodified_capsem_config() {
    let witness_path = std::env::var("Z3_WITNESSES_JSON").expect("Z3_WITNESSES_JSON must be set");
    let raw = fs::read_to_string(&witness_path).expect("read Z3 witness bundle");
    let bundle: WitnessBundle = serde_json::from_str(&raw).expect("parse Z3 witness bundle");

    // 1. Every Z3-synthesized rule witness must match in live condition.rs.
    assert!(!bundle.rule_witnesses.is_empty(), "expected non-empty rule witnesses");
    for rw in &bundle.rule_witnesses {
        assert!(
            validate_security_event_match(&rw.condition).is_ok(),
            "rule {} failed Rust validate_security_event_match",
            rw.rule_id
        );
        let matched = evaluate_security_event_match(&rw.condition, &rw.event)
            .unwrap_or_else(|e| panic!("rule {} eval error: {e}", rw.rule_id));
        assert!(
            matched,
            "Z3 witness for {} did not match in live capsem-config! event={}",
            rw.rule_id, rw.event
        );
    }

    // 2. Verify built-in defaults rule count matches Z3 linter model (41 rules).
    let builtin = ProviderRuleProfile::builtin_security_defaults();
    let builtin_set = SecurityRuleSet::compile_profile(builtin, SecurityRuleSource::BuiltinDefault)
        .expect("builtin defaults compile");
    assert_eq!(builtin_set.rules().len(), 41);

    // 3. Verify live fixture shadowing finding: ai_openai_model_api (Allow) beats
    //    ai_openai_rogue_endpoint (Block) in enforcement_rules()[0]!
    let enf_profile = SecurityRuleProfile::parse_toml(&bundle.enforcement_shadow_witness.fixture_toml)
        .expect("fixture enforcement.toml parses");
    let enf_set = SecurityRuleSet::compile_profile(&enf_profile, SecurityRuleSource::User)
        .expect("fixture enforcement.toml compiles");
    let eval = enf_set
        .evaluate(&bundle.enforcement_shadow_witness.event)
        .expect("fixture evaluates");
    let enforced = eval.enforcement_rules();
    assert!(!enforced.is_empty(), "expected at least one matched enforcement rule");
    assert_eq!(
        enforced[0].rule_id,
        bundle.enforcement_shadow_witness.expected_winning_rule_id
    );
    assert_eq!(enforced[0].action, SecurityRuleAction::Allow);
    assert!(
        enforced
            .iter()
            .any(|r| r.rule_id == bundle.enforcement_shadow_witness.shadowed_rule_id
                && r.action == SecurityRuleAction::Block),
        "expected shadowed block rule to appear after winning allow rule"
    );

    // 4. Verify Sigma negation fail-open witness on tests/fixtures/config/security-rule-profile/detection.yaml.
    let det_yaml = fs::read_to_string(
        capsem_src().join("tests/fixtures/config/security-rule-profile/detection.yaml"),
    )
    .expect("read detection.yaml");
    let det_profile = SecurityRuleProfile::parse_sigma_yaml(&det_yaml).expect("detection.yaml parses");
    let det_set = SecurityRuleSet::compile_profile(&det_profile, SecurityRuleSource::User)
        .expect("detection.yaml compiles");
    let det_eval = det_set
        .evaluate(&bundle.sigma_fail_open_witness)
        .expect("detection.yaml evaluates");
    assert!(
        det_eval.matched_rules().is_empty(),
        "expected Sigma negation Z3 witness to fail open in unmodified capsem-config"
    );

    // 5. Verify condition parse parity cases (both accepted and rejected).
    for case in &bundle.parse_parity_cases {
        let ok = compile_security_event_match(&case.condition).is_ok();
        assert_eq!(
            ok, case.should_compile,
            "parse parity mismatch for {:?}",
            case.condition
        );
    }

    // 6. Verify resolver.rs corp_locked precedence & user corp_locked rejection parity.
    let mut user_sf = SettingsFile::default();
    let mut corp_sf = SettingsFile::default();
    user_sf.settings.insert(
        "repository.providers.github.allow".to_string(),
        capsem_config::SettingEntry {
            value: capsem_config::SettingValue::Bool(true),
            modified: "2026-06-11T00:00:00Z".to_string(),
        },
    );
    corp_sf.settings.insert(
        "repository.providers.github.allow".to_string(),
        capsem_config::SettingEntry {
            value: capsem_config::SettingValue::Bool(false),
            modified: "2026-06-11T00:00:00Z".to_string(),
        },
    );
    assert!(is_setting_corp_locked("repository.providers.github.allow", &corp_sf));
    let resolved = resolve_settings(&user_sf, &corp_sf);
    let gh = resolved
        .iter()
        .find(|s| s.id == "repository.providers.github.allow")
        .unwrap();
    assert!(gh.corp_locked);
    assert_eq!(gh.source, PolicySource::Corp);
    assert_eq!(gh.effective_value, capsem_config::SettingValue::Bool(false));

    let forged_lock = SecurityRuleProfile::parse_toml(
        r#"
[profiles.rules.user_forged_lock]
name = "user_forged_lock"
action = "allow"
corp_locked = true
match = 'http.host == "locked.example"'
"#,
    )
    .expect("TOML syntax parses");
    assert!(
        forged_lock.compile(SecurityRuleSource::User).is_err(),
        "Rust compiler must reject user corp_locked = true"
    );
}
