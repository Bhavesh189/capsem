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

"""CLI entrypoint for the Capsem Z3 static policy linter."""

from __future__ import annotations

import argparse
import json
import pathlib
import subprocess
import sys

from .linter import LintReport, Severity, lint_policy
from .model import SecurityRuleProfile, SettingsFile


def _git_show(capsem_root: str, ref: str, rel_path: str) -> str:
    proc = subprocess.run(
        ["git", "-C", capsem_root, "show", f"{ref}:{rel_path}"],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    return proc.stdout


def scan_capsem_repo(capsem_root: str, ref: str = "upstream-main", include_partial: bool = False) -> dict[str, LintReport]:
    """Scan Capsem's shipped/default profiles and fixture suites read-only via `git show`."""
    builtin_toml = _git_show(capsem_root, ref, "crates/capsem-config/src/default_provider_rules.toml")
    corp_enf_toml = _git_show(capsem_root, ref, "config/corp/enforcement.toml")
    corp_det_yaml = _git_show(capsem_root, ref, "config/corp/detection.yaml")
    settings_toml = _git_show(capsem_root, ref, "config/settings/settings.toml")

    fix_enf_toml = _git_show(capsem_root, ref, "tests/fixtures/config/security-rule-profile/enforcement.toml")
    fix_det_yaml = _git_show(capsem_root, ref, "tests/fixtures/config/security-rule-profile/detection.yaml")
    fix_native_toml = _git_show(capsem_root, ref, "tests/fixtures/config/security-rule-profile/native-approval.toml")
    fix_int_corp = _git_show(capsem_root, ref, "tests/fixtures/config/integration/corp.toml")
    fix_int_settings = _git_show(capsem_root, ref, "tests/fixtures/config/integration/settings.toml")

    builtin_prof = SecurityRuleProfile.from_toml_str(builtin_toml)
    reports: dict[str, LintReport] = {}

    reports["builtin_defaults"] = lint_policy(
        builtin_profile=builtin_prof,
        include_partial=include_partial,
    )

    corp_prof = SecurityRuleProfile.from_toml_str(corp_enf_toml)
    corp_det = SecurityRuleProfile.from_sigma_yaml_str(corp_det_yaml)
    corp_prof.profiles_rules.update(corp_det.profiles_rules)
    corp_prof.sigma_meta_by_key.update(corp_det.sigma_meta_by_key)
    user_settings = SettingsFile.from_toml_str(settings_toml)
    reports["shipped_defaults_plus_corp_examples"] = lint_policy(
        builtin_profile=builtin_prof,
        user_profile=user_settings.as_security_rule_profile(include_corp=False),
        corp_profile=corp_prof,
        user_settings=user_settings,
        include_partial=include_partial,
    )

    fix_enf_prof = SecurityRuleProfile.from_toml_str(fix_enf_toml)
    reports["fixture_enforcement_only"] = lint_policy(
        user_profile=fix_enf_prof,
        include_partial=include_partial,
    )
    reports["fixture_enforcement_with_defaults"] = lint_policy(
        builtin_profile=builtin_prof,
        user_profile=fix_enf_prof,
        include_partial=include_partial,
    )
    reports["fixture_detection_yaml"] = lint_policy(
        user_profile=SecurityRuleProfile.from_sigma_yaml_str(fix_det_yaml),
        include_partial=include_partial,
    )
    reports["fixture_native_approval_with_defaults"] = lint_policy(
        builtin_profile=builtin_prof,
        user_profile=SecurityRuleProfile.from_toml_str(fix_native_toml),
        include_partial=include_partial,
    )
    int_corp_settings = SettingsFile.from_toml_str(fix_int_corp)
    int_user_settings = SettingsFile.from_toml_str(fix_int_settings)
    reports["fixture_integration_merged"] = lint_policy(
        builtin_profile=builtin_prof,
        user_profile=int_user_settings.as_security_rule_profile(include_corp=False),
        corp_profile=int_corp_settings.as_security_rule_profile(include_corp=True),
        user_settings=int_user_settings,
        corp_settings=int_corp_settings,
        include_partial=include_partial,
    )
    return reports


def _format_human(name: str, rep: LintReport) -> str:
    lines = [
        f"=== Profile: {name} ===",
        (
            f"Rules: {rep.total_rules} total ({rep.enabled_rules} enabled, "
            f"{rep.enforcement_rules} enforcement) | Dead: {len(rep.dead_rule_ids)} | "
            f"Shadowed: {len(rep.shadowed_rule_ids)}"
        ),
        (
            f"Findings: {rep.error_count} error(s), {rep.warning_count} warning(s), "
            f"{rep.info_count} info | Z3 queries={rep.timing.z3_queries} "
            f"total={rep.timing.total_ms:.2f}ms (parse={rep.timing.parse_ms:.2f}ms, "
            f"sat={rep.timing.z3_sat_ms:.2f}ms, shadow={rep.timing.z3_shadow_ms:.2f}ms, "
            f"muc={rep.timing.z3_muc_ms:.2f}ms, conflict={rep.timing.z3_conflict_ms:.2f}ms)"
        ),
    ]
    for f in rep.findings:
        lines.append(f"  [{f.severity.value.upper()}] {f.code} ({f.rule_id}): {f.message}")
        if f.witness_event is not None:
            lines.append(f"    witness: {json.dumps(f.witness_event)}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Z3 static policy linter for Capsem security rules")
    parser.add_argument("--capsem-root", help="Path to read-only Capsem git checkout")
    parser.add_argument("--capsem-ref", default="upstream-main", help="Git ref in Capsem checkout")
    parser.add_argument("--builtin-toml", help="Path to built-in default_provider_rules.toml")
    parser.add_argument("--user-toml", help="Path to user settings/rules TOML")
    parser.add_argument("--corp-toml", help="Path to corp settings/rules TOML")
    parser.add_argument("--sigma-yaml", help="Path to Sigma YAML detections file")
    parser.add_argument("--include-partial", action="store_true", help="Also report partial cross-rule action overlaps")
    parser.add_argument("--fail-on-error", action="store_true", help="Exit 1 if any ERROR finding is reported")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    args = parser.parse_args(argv)

    if args.capsem_root:
        reports = scan_capsem_repo(args.capsem_root, ref=args.capsem_ref, include_partial=args.include_partial)
        if args.json:
            print(json.dumps({k: v.to_dict() for k, v in reports.items()}, indent=2))
        else:
            for name, rep in reports.items():
                print(_format_human(name, rep))
                print()
        if args.fail_on_error and any(r.error_count > 0 for r in reports.values()):
            return 1
        return 0

    if not any([args.builtin_toml, args.user_toml, args.corp_toml, args.sigma_yaml]):
        parser.error("provide --capsem-root or at least one of --builtin-toml/--user-toml/--corp-toml/--sigma-yaml")

    builtin_prof = (
        SecurityRuleProfile.from_toml_str(pathlib.Path(args.builtin_toml).read_text(encoding="utf-8"))
        if args.builtin_toml
        else None
    )
    user_settings = (
        SettingsFile.from_toml_str(pathlib.Path(args.user_toml).read_text(encoding="utf-8"))
        if args.user_toml
        else None
    )
    corp_settings = (
        SettingsFile.from_toml_str(pathlib.Path(args.corp_toml).read_text(encoding="utf-8"))
        if args.corp_toml
        else None
    )
    user_prof = user_settings.as_security_rule_profile(include_corp=True) if user_settings else None
    corp_prof = corp_settings.as_security_rule_profile(include_corp=True) if corp_settings else None
    if args.sigma_yaml:
        sigma_prof = SecurityRuleProfile.from_sigma_yaml_str(pathlib.Path(args.sigma_yaml).read_text(encoding="utf-8"))
        if user_prof is None:
            user_prof = sigma_prof
        else:
            user_prof.profiles_rules.update(sigma_prof.profiles_rules)
            user_prof.sigma_meta_by_key.update(sigma_prof.sigma_meta_by_key)

    rep = lint_policy(
        builtin_profile=builtin_prof,
        user_profile=user_prof,
        corp_profile=corp_prof,
        user_settings=user_settings,
        corp_settings=corp_settings,
        include_partial=args.include_partial,
    )
    if args.json:
        print(json.dumps(rep.to_dict(), indent=2))
    else:
        print(_format_human("custom", rep))
    if args.fail_on_error and rep.error_count > 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
