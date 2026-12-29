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

"""Integration tests against real Capsem upstream-main security rule profiles."""

from __future__ import annotations

import os
import pathlib
import subprocess
import unittest

from z3_policy_linter.cli import scan_capsem_repo
from z3_policy_linter.linter import Severity


def _find_capsem_root() -> str:
    env = os.environ.get("CAPSEM_ROOT")
    if env and pathlib.Path(env, "crates/capsem-config").is_dir():
        return str(pathlib.Path(env).resolve())
    here = pathlib.Path(__file__).resolve()
    candidates = [
        here.parents[4] / "capsem",
        here.parents[3] / "capsem",
        here.parents[2] / "capsem",
        pathlib.Path.home() / ".cache/fv-tools/capsem-unmodified-head",
        pathlib.Path.home() / "capsem",
    ]
    for cand in candidates:
        if (cand / "crates/capsem-config").is_dir():
            return str(cand.resolve())
    raise FileNotFoundError("Could not locate Capsem checkout; set CAPSEM_ROOT")


def _resolve_ref(capsem_root: str) -> str:
    for ref in (os.environ.get("CAPSEM_REF") or "upstream-main", "HEAD"):
        proc = subprocess.run(
            ["git", "-C", capsem_root, "rev-parse", "--verify", ref],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if proc.returncode == 0:
            return ref
    raise RuntimeError(f"Neither upstream-main nor HEAD resolves in {capsem_root}")


class CapsemProfilesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.capsem_root = _find_capsem_root()
        cls.capsem_ref = _resolve_ref(cls.capsem_root)
        cls.reports = scan_capsem_repo(cls.capsem_root, ref=cls.capsem_ref, include_partial=False)

    def test_builtin_defaults_zero_dead_and_zero_errors(self) -> None:
        rep = self.reports["builtin_defaults"]
        self.assertEqual(rep.total_rules, 41)
        self.assertEqual(rep.enabled_rules, 41)
        self.assertEqual(rep.dead_rule_ids, ())
        self.assertEqual(rep.error_count, 0)
        # Real empirical observation: 4 builtin rules have enforcement shadowed by earlier
        # same-action rules while keeping detection_level active!
        self.assertEqual(
            set(rep.shadowed_rule_ids),
            {
                "profiles.rules.default_unknown_mcp_server",
                "profiles.rules.default_unknown_model_provider",
                "profiles.rules.ai_ollama_http_native_api",
                "profiles.rules.ai_ollama_http_openai_compatible",
            },
        )
        for f in rep.findings:
            if f.code == "ENFORCEMENT_SHADOWED_DETECTION_ACTIVE":
                self.assertEqual(f.severity, Severity.WARNING)

    def test_shipped_corp_examples_merge_cleanly(self) -> None:
        rep = self.reports["shipped_defaults_plus_corp_examples"]
        self.assertEqual(rep.dead_rule_ids, ())
        self.assertEqual(rep.error_count, 0)
        self.assertFalse(any(f.code == "CORP_LOCKED_BYPASS" for f in rep.findings))
        self.assertFalse(any(f.code == "CORP_USER_BAND_VIOLATION" for f in rep.findings))

    def test_fixture_enforcement_catches_real_shadowed_block_rule(self) -> None:
        rep = self.reports["fixture_enforcement_only"]
        self.assertEqual(rep.dead_rule_ids, ())
        # In tests/fixtures/config/security-rule-profile/enforcement.toml:
        # profiles.rules.ai_openai_model_api (allow, prio=10) lexicographically precedes
        # profiles.rules.ai_openai_rogue_endpoint (block, prio=10), completely shadowing it!
        self.assertIn("profiles.rules.ai_openai_rogue_endpoint", rep.shadowed_rule_ids)
        finding = next(
            f for f in rep.findings if f.rule_id == "profiles.rules.ai_openai_rogue_endpoint"
        )
        self.assertEqual(finding.code, "SHADOWED_ENFORCEMENT_RULE")
        self.assertEqual(finding.severity, Severity.ERROR)
        self.assertTrue(finding.details["weakens_action"])
        self.assertIn("profiles.rules.ai_openai_model_api", finding.related_rule_ids)

    def test_fixture_detection_yaml_catches_sigma_negation_fail_open(self) -> None:
        rep = self.reports["fixture_detection_yaml"]
        self.assertTrue(any(f.code == "SIGMA_NEGATION_FAIL_OPEN" for f in rep.findings))

    def test_fixture_integration_merged_zero_errors(self) -> None:
        rep = self.reports["fixture_integration_merged"]
        self.assertEqual(rep.dead_rule_ids, ())
        self.assertEqual(rep.error_count, 0)


if __name__ == "__main__":
    unittest.main()
