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

//! Property-based contract checks for every allowlisted `external_body` seam in
//! `capsem-policy-contracts`, deliberate buggy-variant negative controls, and live
//! differential grounding against unmodified `capsem-core` and `capsem-config`.

use capsem_config::{compile_security_event_match, PolicySubject, PolicySubjectValue};
use capsem_core::security_engine::{
    SecurityDecisionKind as CoreDecisionKind, SecurityDecisionState as CoreDecisionState,
};
use capsem_policy_contracts::condition_kernel::{
    eval_clause_flags, eval_comparison, eval_contains_pii, eval_dnf_flags, eval_has,
    looks_like_pii_seam, ComparisonOperator, FieldValue,
};
use capsem_policy_contracts::rule_decision::{
    apply_serialized_decision, decision_rank, escalation_postcondition, parse_decision_kind_str,
    SecurityDecisionKind, SecurityDecisionState, SecurityEnforcementAction,
    SecurityEnforcementDecision,
};
use proptest::prelude::*;
use std::borrow::Cow;

fn meets_parse_decision_kind_contract(raw: &str, ret: Option<SecurityDecisionKind>) -> bool {
    let verus_ensures = match ret {
        Some(kind) => decision_rank(kind) <= 2 && raw.len() >= 3,
        None => true,
    };
    let trimmed = raw.trim();
    let expected = if trimmed.eq_ignore_ascii_case("allow") {
        Some(SecurityDecisionKind::Allow)
    } else if trimmed.eq_ignore_ascii_case("ask") {
        Some(SecurityDecisionKind::Ask)
    } else if trimmed.eq_ignore_ascii_case("block") {
        Some(SecurityDecisionKind::Block)
    } else {
        None
    };
    verus_ensures && ret == expected
}

fn meets_looks_like_pii_contract(value: &str, ret: bool) -> bool {
    let verus_ensures = !value.is_empty() || !ret;
    verus_ensures
}

fn decision_str_strategy() -> impl Strategy<Value = String> {
    prop_oneof![
        any::<String>(),
        (
            "[ \t\r\n]{0,4}",
            prop_oneof![
                Just("allow"),
                Just("ALLOW"),
                Just("Allow"),
                Just("ask"),
                Just("ASK"),
                Just("Ask"),
                Just("block"),
                Just("BLOCK"),
                Just("Block"),
                Just("deny"),
                Just(""),
                Just("al"),
            ],
            "[ \t\r\n]{0,4}",
        )
            .prop_map(|(pre, mid, post)| format!("{pre}{mid}{post}")),
    ]
}

fn pii_string_strategy() -> impl Strategy<Value = String> {
    prop_oneof![
        Just(String::new()),
        "[A-Za-z0-9_ .:-]{0,32}",
        ("[A-Za-z0-9._-]{1,10}", "[A-Za-z0-9.-]{1,10}")
            .prop_map(|(user, host)| format!("{user}@{host}")),
        (
            "[A-Za-z_ ]{0,4}",
            0u16..1000,
            0u8..100,
            0u16..10000,
            "[A-Za-z_0-9 ]{0,4}",
        )
            .prop_map(|(pre, a, b, c, post)| format!("{pre}{a:03}-{b:02}-{c:04}{post}")),
    ]
}

#[derive(Clone, Debug)]
enum TriVal {
    Absent,
    PresentNonString,
    Str(String),
}

struct MiniSubject {
    host: TriVal,
    path: TriVal,
    body: TriVal,
}

impl PolicySubject for MiniSubject {
    fn get_policy_field(&self, field: &str) -> Option<PolicySubjectValue<'_>> {
        let slot = match field {
            "http.host" => &self.host,
            "http.path" => &self.path,
            "http.body" => &self.body,
            _ => return None,
        };
        match slot {
            TriVal::Absent => None,
            TriVal::PresentNonString => Some(PolicySubjectValue::Present),
            TriVal::Str(s) => Some(PolicySubjectValue::String(Cow::Borrowed(s.as_str()))),
        }
    }
}

fn tri_val_strategy() -> impl Strategy<Value = TriVal> {
    prop_oneof![
        Just(TriVal::Absent),
        Just(TriVal::PresentNonString),
        prop_oneof![Just("api.example.com"), Just("evil.test"), Just("/v1/pay"), Just("")]
            .prop_map(|s| TriVal::Str(s.to_string())),
    ]
}

fn to_model_field(v: &TriVal) -> FieldValue {
    match v {
        TriVal::Absent => FieldValue::Absent,
        TriVal::PresentNonString => FieldValue::Present,
        TriVal::Str(s) => match s.as_str() {
            "api.example.com" => FieldValue::StrTag(1),
            "evil.test" => FieldValue::StrTag(2),
            "/v1/pay" => FieldValue::StrTag(3),
            "" => FieldValue::StrTag(4),
            _ => FieldValue::StrTag(99),
        },
    }
}

fn to_core_kind(k: SecurityDecisionKind) -> CoreDecisionKind {
    match k {
        SecurityDecisionKind::Allow => CoreDecisionKind::Allow,
        SecurityDecisionKind::Ask => CoreDecisionKind::Ask,
        SecurityDecisionKind::Block => CoreDecisionKind::Block,
    }
}

fn from_core_kind(k: CoreDecisionKind) -> SecurityDecisionKind {
    match k {
        CoreDecisionKind::Allow => SecurityDecisionKind::Allow,
        CoreDecisionKind::Ask => SecurityDecisionKind::Ask,
        CoreDecisionKind::Block => SecurityDecisionKind::Block,
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(320))]

    /// Contract test bound in `allowlist.toml` for `external_body` seam `parse_decision_kind_str`.
    #[test]
    fn proptest_parse_decision_kind_contract(
        raw in decision_str_strategy(),
        initial_idx in 0usize..3,
        enf_idx in 0usize..3,
    ) {
        let ret = parse_decision_kind_str(&raw);
        prop_assert!(meets_parse_decision_kind_contract(&raw, ret));

        let kinds = [
            SecurityDecisionKind::Allow,
            SecurityDecisionKind::Ask,
            SecurityDecisionKind::Block,
        ];
        let actions = [
            SecurityEnforcementAction::Allow,
            SecurityEnforcementAction::Ask,
            SecurityEnforcementAction::Block,
        ];
        let mut state = SecurityDecisionState { effective: kinds[initial_idx] };
        let mut enf = SecurityEnforcementDecision {
            action: actions[enf_idx],
            has_rule_metadata: true,
            has_reason: false,
            ask_id: None,
        };
        let prev_effective = state.effective;
        let prev_action = enf.action;
        let applied = apply_serialized_decision(&raw, &mut state, &mut enf);
        prop_assert_eq!(applied, ret.is_some());
        if applied {
            // Reuses the exact `dual_spec` predicate proved in Verus.
            prop_assert!(escalation_postcondition(state.effective, prev_action, enf.action));
            prop_assert!(decision_rank(state.effective) >= decision_rank(prev_effective));
        } else {
            prop_assert_eq!(state.effective, prev_effective);
            prop_assert_eq!(enf.action, prev_action);
        }
    }

    /// Contract test bound in `allowlist.toml` for `external_body` seam `looks_like_pii_seam`,
    /// also checking differential agreement with live `capsem_config::condition::looks_like_pii`.
    #[test]
    fn proptest_looks_like_pii_contract(value in pii_string_strategy()) {
        let seam_out = looks_like_pii_seam(&value);
        prop_assert!(meets_looks_like_pii_contract(&value, seam_out));
        prop_assert_eq!(eval_contains_pii(Some(&value)), seam_out);
        prop_assert!(!eval_contains_pii(None));

        let live_cond = compile_security_event_match("http.body.contains_pii()")
            .expect("contains_pii condition compiles");
        let subject = serde_json::json!({ "http": { "body": value } });
        let live_out = live_cond.evaluate(&subject).expect("evaluation succeeds");
        prop_assert_eq!(
            seam_out,
            live_out,
            "looks_like_pii_seam diverged from live capsem_config on {:?}",
            value
        );
    }

    /// Live differential grounding against unmodified `capsem_core::security_engine` lattice.
    #[test]
    fn proptest_live_capsem_core_decision_lattice(
        seq in prop::collection::vec(0usize..3, 0..16),
    ) {
        let kinds = [
            SecurityDecisionKind::Allow,
            SecurityDecisionKind::Ask,
            SecurityDecisionKind::Block,
        ];
        let mut model_state = SecurityDecisionState::new_allow();
        let mut core_state = CoreDecisionState::default();

        for idx in seq {
            let req = kinds[idx];
            let (m_prev, m_eff) = model_state.request(req);
            let (c_prev, c_eff) = core_state.request(to_core_kind(req));
            prop_assert_eq!(m_prev, from_core_kind(c_prev));
            prop_assert_eq!(m_eff, from_core_kind(c_eff));
            prop_assert_eq!(model_state.effective, from_core_kind(core_state.effective));
        }
    }

    /// Live differential grounding against unmodified `capsem_config::CompiledCondition`
    /// across all 3 PolicySubjectValue states (`Absent`, `Present`, `String`).
    #[test]
    fn proptest_live_capsem_config_two_valued_condition(
        host in tri_val_strategy(),
        path in tri_val_strategy(),
        body in tri_val_strategy(),
    ) {
        let cond = compile_security_event_match(
            r#"(http.host == "api.example.com" && http.path != "/v1/pay") || has(http.body)"#,
        )
        .expect("DNF condition compiles");
        let subject = MiniSubject {
            host: host.clone(),
            path: path.clone(),
            body: body.clone(),
        };
        let live = cond.evaluate(&subject).expect("live evaluate succeeds");

        let c1 = eval_clause_flags(&[
            eval_comparison(to_model_field(&host), ComparisonOperator::Eq, 1),
            eval_comparison(to_model_field(&path), ComparisonOperator::NotEq, 3),
        ]);
        let c2 = eval_clause_flags(&[eval_has(to_model_field(&body))]);
        let model = eval_dnf_flags(&[c1, c2]);

        prop_assert_eq!(model, live);
    }
}

#[test]
fn buggy_parse_decision_kind_fails_contract_check() {
    // Deliberate buggy seam: returns Some(Allow) for empty string, violating `raw@.len() >= 3`.
    fn buggy_parse(_raw: &str) -> Option<SecurityDecisionKind> {
        Some(SecurityDecisionKind::Allow)
    }
    assert!(!meets_parse_decision_kind_contract("", buggy_parse("")));
}

#[test]
fn buggy_looks_like_pii_fails_contract_check() {
    // Deliberate buggy seam: returns true for empty string, violating `value@.len() == 0 ==> !ret`.
    fn buggy_pii(_value: &str) -> bool {
        true
    }
    assert!(!meets_looks_like_pii_contract("", buggy_pii("")));
}
