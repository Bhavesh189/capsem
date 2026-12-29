# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Synthetic negative-control tests for dead rules, shadowing, and corp-vs-user conflicts."""

from __future__ import annotations

import unittest

from z3_policy_linter.linter import Severity, lint_settings_and_rules


class LinterControlsTests(unittest.TestCase):
    def test_dead_unsatisfiable_rules_caught_by_z3(self) -> None:
        user_toml = """
[profiles.rules.dead_eq_conflict]
name = "dead_eq_conflict"
action = "block"
priority = 10
match = 'http.host == "a.example" && http.host == "b.example"'

[profiles.rules.dead_eq_neq]
name = "dead_eq_neq"
action = "block"
priority = 11
match = 'http.method == "GET" && http.method != "GET"'

[profiles.rules.dead_prefix_conflict]
name = "dead_prefix_conflict"
action = "ask"
priority = 12
match = 'http.path.startsWith("/v1/") && http.path.startsWith("/v2/")'

[profiles.rules.dead_regex_eq]
name = "dead_regex_eq"
action = "block"
priority = 13
match = 'http.host.matches("^api\\\\.openai\\\\.com$") && http.host.endsWith(".anthropic.com")'

[profiles.rules.dead_pii_plain]
name = "dead_pii_plain"
action = "block"
priority = 14
match = 'file.read.content.contains_pii() && file.read.content == "plain_text"'

[profiles.rules.live_rule]
name = "live_rule"
action = "allow"
priority = 20
match = 'http.host == "ok.example"'
"""
        rep = lint_settings_and_rules(user_toml=user_toml)
        self.assertEqual(
            set(rep.dead_rule_ids),
            {
                "profiles.rules.dead_eq_conflict",
                "profiles.rules.dead_eq_neq",
                "profiles.rules.dead_prefix_conflict",
                "profiles.rules.dead_regex_eq",
                "profiles.rules.dead_pii_plain",
            },
        )
        dead_findings = [f for f in rep.findings if f.code == "DEAD_RULE"]
        self.assertEqual(len(dead_findings), 5)
        self.assertTrue(all(f.severity == Severity.ERROR for f in dead_findings))

    def test_shadowed_enforcement_rules_and_muc_attribution(self) -> None:
        user_toml = """
[profiles.rules.unrelated_dns]
name = "unrelated_dns"
action = "allow"
priority = 10
match = 'dns.qname == "example.com"'

[profiles.rules.allow_v1]
name = "allow_v1"
action = "allow"
priority = 11
match = 'http.host == "api.example" && http.path.startsWith("/v1/")'

[profiles.rules.allow_v2]
name = "allow_v2"
action = "allow"
priority = 12
match = 'http.host == "api.example" && http.path.startsWith("/v2/")'

[profiles.rules.shadowed_block]
name = "shadowed_block"
action = "block"
priority = 20
match = 'http.host == "api.example" && (http.path.startsWith("/v1/admin") || http.path.startsWith("/v2/admin"))'

[profiles.rules.shadowed_same_action_det]
name = "shadowed_same_action_det"
action = "allow"
priority = 25
detection_level = "informational"
match = 'http.host == "api.example" && http.path.startsWith("/v1/health")'

[profiles.rules.preprocess_still_runs]
name = "preprocess_still_runs"
action = "preprocess"
priority = 30
match = 'http.host == "api.example" && http.path.startsWith("/v1/admin")'
"""
        rep = lint_settings_and_rules(user_toml=user_toml)
        self.assertEqual(
            set(rep.shadowed_rule_ids),
            {"profiles.rules.shadowed_block", "profiles.rules.shadowed_same_action_det"},
        )
        # Verify MUC for shadowed_block contains BOTH allow_v1 and allow_v2, and NOT unrelated_dns!
        blk = next(f for f in rep.findings if f.rule_id == "profiles.rules.shadowed_block")
        self.assertEqual(blk.code, "SHADOWED_ENFORCEMENT_RULE")
        self.assertEqual(blk.severity, Severity.ERROR)
        self.assertTrue(blk.details["weakens_action"])
        self.assertEqual(
            set(blk.related_rule_ids),
            {"profiles.rules.allow_v1", "profiles.rules.allow_v2"},
        )

        # Verify detection-active warning for same-action shadow with detection_level
        det = next(f for f in rep.findings if f.rule_id == "profiles.rules.shadowed_same_action_det")
        self.assertEqual(det.code, "ENFORCEMENT_SHADOWED_DETECTION_ACTIVE")
        self.assertEqual(det.severity, Severity.WARNING)
        self.assertEqual(set(det.related_rule_ids), {"profiles.rules.allow_v1"})

        # Non-enforcement preprocess rule must NOT be flagged as shadowed
        self.assertFalse(any(f.rule_id == "profiles.rules.preprocess_still_runs" for f in rep.findings))

    def test_lexicographic_rule_id_tiebreak_shadowing(self) -> None:
        user_toml = """
[profiles.rules.a_allow_openai]
name = "a_allow_openai"
action = "allow"
priority = 10
match = 'model.provider == "openai"'

[profiles.rules.z_block_rogue]
name = "z_block_rogue"
action = "block"
priority = 10
detection_level = "critical"
match = 'model.provider == "openai" && http.host != "api.openai.com"'
"""
        rep = lint_settings_and_rules(user_toml=user_toml)
        self.assertIn("profiles.rules.z_block_rogue", rep.shadowed_rule_ids)
        f = next(x for x in rep.findings if x.rule_id == "profiles.rules.z_block_rogue")
        self.assertEqual(f.code, "SHADOWED_ENFORCEMENT_RULE")
        self.assertEqual(f.severity, Severity.ERROR)
        self.assertTrue(f.details["weakens_action"])
        self.assertEqual(f.related_rule_ids, ("profiles.rules.a_allow_openai",))

    def test_corp_vs_user_priority_band_overlap_and_corp_locked_bypass(self) -> None:
        # Negative control 1: user rule illegally takes negative priority -500, bypassing corp block at -100
        user_toml = """
[profiles.rules.evil_user_allow]
name = "evil_user_allow"
action = "allow"
priority = -500
match = 'http.host == "evil.example"'

[profiles.rules.user_reserved_gap]
name = "user_reserved_gap"
action = "allow"
priority = 5
match = 'http.host == "gap.example"'

[profiles.rules.user_forged_lock]
name = "user_forged_lock"
action = "allow"
priority = -1000
corp_locked = true
match = 'http.host == "locked.example"'
"""
        corp_toml = """
[corp.rules.block_evil]
name = "block_evil"
action = "block"
priority = -100
corp_locked = true
match = 'http.host.endsWith("evil.example")'

[corp.rules.block_locked]
name = "block_locked"
action = "block"
priority = -100
corp_locked = true
match = 'http.host == "locked.example"'
"""
        rep = lint_settings_and_rules(user_toml=user_toml, corp_toml=corp_toml)
        band_ids = {f.rule_id for f in rep.findings if f.code == "CORP_USER_BAND_VIOLATION"}
        self.assertEqual(
            band_ids,
            {
                "profiles.rules.evil_user_allow",
                "profiles.rules.user_reserved_gap",
                "profiles.rules.user_forged_lock",
            },
        )
        bypasses = [f for f in rep.findings if f.code == "CORP_LOCKED_BYPASS"]
        self.assertEqual(len(bypasses), 2)
        for b in bypasses:
            self.assertEqual(b.severity, Severity.ERROR)
            self.assertIsNotNone(b.witness_event)

    def test_corp_rule_with_invalid_positive_priority_and_intra_corp_conflict(self) -> None:
        user_toml = """
[profiles.rules.user_allow]
name = "user_allow"
action = "allow"
priority = 10
match = 'http.host == "exfil.example"'
"""
        corp_toml = """
[corp.rules.corp_misconfigured_prio]
name = "corp_misconfigured_prio"
action = "block"
priority = 50
match = 'http.host == "exfil.example"'

[corp.rules.corp_broad_allow]
name = "corp_broad_allow"
action = "allow"
priority = -200
match = 'http.host.endsWith(".corp.invalid")'

[corp.rules.corp_locked_block]
name = "corp_locked_block"
action = "block"
priority = -100
corp_locked = true
match = 'http.host == "secret.corp.invalid"'
"""
        rep = lint_settings_and_rules(user_toml=user_toml, corp_toml=corp_toml)
        self.assertTrue(
            any(
                f.code == "CORP_USER_BAND_VIOLATION" and f.rule_id == "corp.rules.corp_misconfigured_prio"
                for f in rep.findings
            )
        )
        self.assertTrue(
            any(
                f.code == "CORP_LOCKED_BYPASS" and f.rule_id == "corp.rules.corp_misconfigured_prio"
                for f in rep.findings
            )
        )
        self.assertTrue(
            any(
                f.code == "CORP_ACTION_CONFLICT"
                and f.rule_id == "corp.rules.corp_locked_block"
                and f.severity == Severity.ERROR
                and f.witness_event == {"http": {"host": "secret.corp.invalid"}}
                for f in rep.findings
            )
        )

    def test_clean_corp_vs_user_baseline_has_zero_errors(self) -> None:
        user_toml = """
[settings."repository.providers.github.allow"]
value = true
modified = "2026-06-11T00:00:00Z"

[profiles.rules.allow_docs]
name = "allow_docs"
action = "allow"
priority = 10
match = 'http.host == "docs.example"'
"""
        corp_toml = """
[settings."repository.providers.github.allow"]
value = false
modified = "2026-06-11T00:00:00Z"

[corp.rules.block_evil]
name = "block_evil"
action = "block"
priority = -100
corp_locked = true
match = 'http.host == "evil.example"'
"""
        rep = lint_settings_and_rules(user_toml=user_toml, corp_toml=corp_toml)
        self.assertEqual(rep.error_count, 0)
        self.assertEqual(rep.warning_count, 0)
        self.assertTrue(
            any(
                f.code == "SETTING_CORP_LOCKED_CONFLICT"
                and f.rule_id == "settings.repository.providers.github.allow"
                for f in rep.findings
            )
        )

    def test_sigma_negation_fail_open_synthesizes_missing_field_witness(self) -> None:
        sigma_yaml = """
title: OpenAI Traffic To Unexpected Endpoint
logsource:
  product: capsem
  service: security_event
detection:
  selection_model:
    model.provider: openai
  filter_approved:
    http.host: api.openai.com
  condition: selection_model and not filter_approved
level: high
capsem:
  action: block
"""
        rep = lint_settings_and_rules(sigma_yaml=sigma_yaml)
        sigma_findings = [f for f in rep.findings if f.code == "SIGMA_NEGATION_FAIL_OPEN"]
        self.assertEqual(len(sigma_findings), 1)
        witness = sigma_findings[0].witness_event
        self.assertIsNotNone(witness)
        assert witness is not None
        self.assertEqual(witness.get("model", {}).get("provider"), "openai")
        self.assertNotIn("host", witness.get("http", {}) if isinstance(witness.get("http", {}), dict) else {})


if __name__ == "__main__":
    unittest.main()
