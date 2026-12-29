#!/usr/bin/env python3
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

"""Exhaustive function-by-function Charon + Aeneas extraction census across all 89 functions
in unmodified condition.rs (26), sigma.rs (10), and security_rule_profile.rs (53).

Supports:
  - Live extraction (default): runs Charon + Aeneas on module passes and every function,
    recording exact Rust source spans (start..end, LoC), untruncated error logs, fatal
    exceptions, direct vs. transitive roles, and deduplicated feature-LoC rankings.
  - Offline analysis (`--analyze <census.json> [--capsem-root <dir>]`): recomputes all
    LoC, direct/transitive, primary/inclusive feature rankings from a saved census.json.
  - Offline self-test (`--self-test`): validates span parsing, error classification, and
    deduplication invariants without requiring Charon, Aeneas, or a sibling Capsem tree.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
import os
import pathlib
import re
import shutil
import subprocess
import time

HOME = pathlib.Path.home()
AENEAS_DIR = pathlib.Path(os.environ.get("AENEAS_DIR", str(HOME / ".cache/fv-tools/aeneas")))
CHARON = str(AENEAS_DIR / "charon")
AENEAS = str(AENEAS_DIR / "aeneas")
WORK = pathlib.Path(
    os.environ.get("CAPSEM_STRESS_WORK", str(HOME / ".cache/fv-tools/aeneas-stress-capsem-work"))
)
OUT = pathlib.Path(
    os.environ.get("AENEAS_CENSUS_OUT", str(HOME / ".cache/fv-tools/aeneas-stress-fn-census"))
)
TARGET = pathlib.Path(
    os.environ.get("AENEAS_STRESS_TARGET", str(HOME / ".cache/fv-tools/aeneas-stress-config-target"))
)

ANSI_RE = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]|\r")

TARGET_REL_PATHS: dict[str, str] = {
    "condition.rs": "crates/capsem-config/src/condition.rs",
    "sigma.rs": "crates/capsem-config/src/security_rule_profile/sigma.rs",
    "security_rule_profile.rs": "crates/capsem-config/src/security_rule_profile.rs",
}

CATEGORY_LABELS: dict[str, str] = {
    "loop_early_return": "Early `return` / `?` inside loops with `Drop` locals",
    "outer_loop_break_continue": "Nested loops with outer `break` / `continue` / `?`",
    "str_pattern_and_slicing": "`str::Pattern` trait & `&str[a..b]` range slicing",
    "iterator_adapter_chain": "Iterator adapter chains (`.iter().filter().collect()`)",
    "byte_to_char_switch": "Byte-to-`char` cast `match` scrutinees (`bytes[i] as char`)",
    "loop_borrow_fixpoint_join": "Loop borrow fixed-point & mutable `mem::take` join",
    "fnmut_closure_capture": "`FnMut` closures capturing borrowed slices / chains",
    "serde_json_value_projection": "Borrowed `&serde_json::Value` enum projection",
    "lazylock_arrow_type": "`LazyLock<Regex, fn() -> Regex>` arrow types",
    "f64_range_constant": "`f64` `RangeInclusive` constant (`0.0..=1.0`)",
    "hrtb_fn_item_coercion": "Higher-ranked `for<'a> FnOnce(&'a str)` fn-item coercions",
}


def clean(s: str) -> str:
    return ANSI_RE.sub("", s)


OPAQUE_EXT_ONLY = [
    "--opaque", "core::fmt",
    "--opaque", "alloc::fmt",
    "--opaque", "serde",
    "--opaque", "serde_json",
    "--opaque", "serde_saphyr",
    "--opaque", "toml",
    "--opaque", "regex",
    "--opaque", "std::sync::lazy_lock",
    "--opaque", "alloc::collections::btree",
    "--opaque", "capsem_proto",
]

OPAQUE_STD_AND_DEPS = OPAQUE_EXT_ONLY + [
    "--opaque", "core::str",
    "--opaque", "alloc::str",
    "--opaque", "alloc::string",
    "--opaque", "core::iter",
    "--opaque", "alloc::vec",
    "--opaque", "alloc::slice",
]

ALL_FUNCTIONS: list[tuple[str, str]] = [
    # condition.rs (26 functions/methods)
    ("condition.rs", "capsem_config::condition::check_complexity"),
    ("condition.rs", "capsem_config::condition::CompiledCondition::parse_with"),
    ("condition.rs", "capsem_config::condition::CompiledCondition::evaluate"),
    ("condition.rs", "capsem_config::condition::CompiledCondition::references_field_matching"),
    ("condition.rs", "capsem_config::condition::CompiledCondition::references_any_field"),
    ("condition.rs", "capsem_config::condition::parse_clauses"),
    ("condition.rs", "capsem_config::condition::ConditionAtom::field"),
    ("condition.rs", "capsem_config::condition::ConditionAtom::parse_with"),
    ("condition.rs", "capsem_config::condition::ConditionAtom::evaluate"),
    ("condition.rs", "capsem_config::condition::validate_condition_with"),
    ("condition.rs", "capsem_config::condition::evaluate_condition_with"),
    ("condition.rs", "capsem_config::condition::split_disjunction"),
    ("condition.rs", "capsem_config::condition::split_conjunction"),
    ("condition.rs", "capsem_config::condition::contains_top_level_operator"),
    ("condition.rs", "capsem_config::condition::split_top_level_operator"),
    ("condition.rs", "capsem_config::condition::strip_outer_grouping"),
    ("condition.rs", "capsem_config::condition::outer_parens_wrap"),
    ("condition.rs", "capsem_config::condition::parse_method_call"),
    ("condition.rs", "capsem_config::condition::parse_zero_arg_method_call"),
    ("condition.rs", "capsem_config::condition::looks_like_pii"),
    ("condition.rs", "capsem_config::condition::parse_comparison"),
    ("condition.rs", "capsem_config::condition::find_operator"),
    ("condition.rs", "capsem_config::condition::validate_field_name"),
    ("condition.rs", "capsem_config::condition::parse_string_literal"),
    ("condition.rs", "capsem_config::condition::take_hex"),
    ("condition.rs", "capsem_config::condition::char_from_code"),
    # sigma.rs (10 functions/methods)
    ("sigma.rs", "capsem_config::security_rule_profile::sigma::SigmaRule::into_security_rule"),
    ("sigma.rs", "capsem_config::security_rule_profile::sigma::SigmaRule::selection_clauses"),
    ("sigma.rs", "capsem_config::security_rule_profile::sigma::sigma_condition_to_security_event_match"),
    ("sigma.rs", "capsem_config::security_rule_profile::sigma::tokenize_sigma_condition"),
    ("sigma.rs", "capsem_config::security_rule_profile::sigma::sigma_field_clause"),
    ("sigma.rs", "capsem_config::security_rule_profile::sigma::sigma_scalar_compare"),
    ("sigma.rs", "capsem_config::security_rule_profile::sigma::join_grouped"),
    ("sigma.rs", "capsem_config::security_rule_profile::sigma::sigma_scalar_to_string"),
    ("sigma.rs", "capsem_config::security_rule_profile::sigma::cel_string_literal"),
    ("sigma.rs", "capsem_config::security_rule_profile::sigma::derive_sigma_rule_key"),
    # security_rule_profile.rs (53 functions/methods)
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleGroup::is_empty"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleManagedTarget::identity_key"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleManagedTarget::category"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleManagedTarget::target_kind"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleManagedTarget::target_key"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleManagedTarget::validate"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleManagedOperation::as_str"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleAction::as_str"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRulePriority::resolve"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRulePriority::is_named_default"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityPluginMode::as_str"),
    ("security_rule_profile.rs", "{impl core::default::Default for capsem_config::security_rule_profile::SecurityPluginConfig}::default"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityPluginConfig::active_detection_level"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::default_plugin_detection_level"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::DetectionLevel::as_str"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleSource::default_priority"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleProfile::parse_toml"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleProfile::parse_sigma_yaml"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleProfile::validate"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleProfile::compile"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleProfile::reject_user_corp_locks"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleProfile::compile_default_rules"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleProfile::compile_group"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleSet::new"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleSet::compile_profile"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleSet::rules"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleSet::evaluate"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleEvaluation::matched_rules"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleEvaluation::detections"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleEvaluation::rules_for_action"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleEvaluation::preprocess_rules"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleEvaluation::postprocess_rules"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRuleEvaluation::enforcement_rules"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::ProviderDiscovery::validate"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRule::validate"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRule::effective_priority"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRule::validate_match"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRule::compile_match"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::SecurityRule::matches_security_event"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::CompiledSecurityRule::matches_security_event"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::CompiledSecurityRule::references_any_field"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::CompiledSecurityRule::references_model_response_stage_field"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::validate_priority_for_source"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::validate_rule_group"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::validate_default_rules"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::validate_managed_targets_unique"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::track_managed_target"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::validate_security_event_match"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::compile_security_event_match"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::evaluate_security_event_match"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::validate_security_event_field"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::known_fields_for_root"),
    ("security_rule_profile.rs", "capsem_config::security_rule_profile::validate_rule_name"),
]


def _strip_rust_strings_and_comments(line: str, in_block_comment: bool) -> tuple[str, bool]:
    """Strip string/char literals and comments from one Rust source line for brace counting."""
    out: list[str] = []
    i = 0
    n = len(line)
    in_str: str | None = None
    while i < n:
        if in_block_comment:
            if line[i : i + 2] == "*/":
                in_block_comment = False
                i += 2
            else:
                i += 1
            continue
        if in_str:
            if line[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if line[i] == in_str:
                in_str = None
            i += 1
            continue
        if line[i : i + 2] == "//":
            break
        if line[i : i + 2] == "/*":
            in_block_comment = True
            i += 2
            continue
        if line[i] == '"':
            in_str = '"'
            i += 1
            continue
        if (
            line[i] == "'"
            and i + 2 < n
            and (line[i + 2] == "'" or (line[i + 1] == "\\" and i + 3 < n and line[i + 3] == "'"))
        ):
            i += 4 if line[i + 1] == "\\" else 3
            continue
        out.append(line[i])
        i += 1
    return "".join(out), in_block_comment


def parse_rust_function_spans(text: str) -> dict[str, tuple[int, int, int]]:
    """Parse top-level and impl-method function spans `(start_line, end_line, loc)` (1-based inclusive)."""
    lines = text.splitlines()
    brace_depth = 0
    impl_stack: list[tuple[int, str]] = []
    spans: dict[str, tuple[int, int, int]] = {}
    in_bc = False
    i = 0
    n = len(lines)
    while i < n:
        cleaned, in_bc = _strip_rust_strings_and_comments(lines[i], in_bc)
        s = cleaned.strip()
        if brace_depth == 0 and re.match(r"^(?:pub(?:\([^)]*\))?\s+)?impl\b", s):
            hdr = s
            j = i
            while "{" not in hdr and j + 1 < n:
                j += 1
                c2, in_bc = _strip_rust_strings_and_comments(lines[j], in_bc)
                hdr += " " + c2.strip()
            m_for = re.search(r"\bimpl(?:<[^>]*>)?\s+(.+?)\s+for\s+([A-Za-z0-9_:]+)", hdr)
            m_plain = re.search(r"\bimpl(?:<[^>]*>)?\s+([A-Za-z0-9_:]+)", hdr)
            if m_for:
                trait_name = m_for.group(1).strip()
                ty_name = m_for.group(2).strip()
                if trait_name == "Default":
                    trait_name = "core::default::Default"
                owner = f"{{impl {trait_name} for {ty_name}}}"
            elif m_plain:
                owner = m_plain.group(1).strip()
            else:
                owner = "?"
            delta = hdr.count("{") - hdr.count("}")
            if delta > 0:
                impl_stack.append((brace_depth + 1, owner))
            brace_depth += delta
            i = j + 1
            continue
        m_fn = re.match(
            r"^(?:pub(?:\([^)]*\))?\s+)?(?:const\s+)?(?:async\s+)?(?:unsafe\s+)?fn\s+([A-Za-z0-9_]+)\b",
            s,
        )
        if m_fn and brace_depth <= 1:
            fn_name = m_fn.group(1)
            start_line = i + 1
            owner = impl_stack[-1][1] if (brace_depth == 1 and impl_stack) else None
            fn_depth = 0
            opened = False
            j = i
            cur_bc = in_bc
            end_line = start_line
            while j < n:
                if j == i:
                    c_line = cleaned
                else:
                    c_line, cur_bc = _strip_rust_strings_and_comments(lines[j], cur_bc)
                for ch in c_line:
                    if ch == "{":
                        fn_depth += 1
                        opened = True
                    elif ch == "}":
                        fn_depth -= 1
                if opened and fn_depth == 0:
                    end_line = j + 1
                    break
                if not opened and ";" in c_line:
                    end_line = j + 1
                    break
                j += 1
            in_bc = cur_bc
            key = f"{owner}::{fn_name}" if owner else fn_name
            spans[key] = (start_line, end_line, end_line - start_line + 1)
            i = j + 1
            continue
        brace_depth += cleaned.count("{") - cleaned.count("}")
        while impl_stack and brace_depth < impl_stack[-1][0]:
            impl_stack.pop()
        i += 1
    return spans


def symbol_to_short_name(sym: str) -> str:
    """Convert a Charon symbol path to the `<Type>::<method>` or `<fn>` key used by span parsing."""
    if sym.startswith("{impl "):
        m = re.match(r"\{impl (.+?) for .+?::([A-Za-z0-9_]+)\}::([A-Za-z0-9_]+)", sym)
        if m:
            return f"{{impl {m.group(1)} for {m.group(2)}}}::{m.group(3)}"
    parts = sym.split("::")
    if len(parts) >= 2 and parts[-2] and parts[-2][0].isupper():
        return f"{parts[-2]}::{parts[-1]}"
    return parts[-1]


def classify_aeneas_error(err_block: str) -> str | None:
    """Map one cleaned Aeneas `[Error]` block to its canonical Rust-feature blocker category."""
    if err_block.startswith("[Error] Ignoring the body"):
        return None
    if "Early returns inside of loops" in err_block:
        return "loop_early_return"
    if "Continue to outer loops" in err_block or "Breaks to outer loops" in err_block:
        return "outer_loop_break_continue"
    if "Unsupported switch scrutinee" in err_block:
        return "byte_to_char_switch"
    if "str/pattern.rs" in err_block or "str/mod.rs" in err_block:
        return "str_pattern_and_slicing"
    if "iter/traits/iterator.rs" in err_block:
        return "iterator_adapter_chain"
    if "Arrow types are not supported" in err_block:
        return "lazylock_arrow_type"
    if "Could not compute a loop fixed point" in err_block or "Could not match the contexts" in err_block:
        return "loop_borrow_fixpoint_join"
    if "Improperly typed constant value" in err_block or "ops/range.rs" in err_block:
        return "f64_range_constant"
    if (
        "higher-ranked lifetime" in err_block
        or ("FnOnce" in err_block and "for<'" in err_block)
        or "is_model_response_stage_cel_field" in err_block
        or ("Unimplemented" in err_block and "security_rule_profile.rs', lines 779" in err_block)
    ):
        return "hrtb_fn_item_coercion"
    if (
        "FnMut" in err_block
        or "closure" in err_block
        or "reject_user_corp_locks" in err_block
        or "security_rule_profile.rs', lines 520" in err_block
    ):
        return "fnmut_closure_capture"
    if "Unexpected error" in err_block:
        return "serde_json_value_projection"
    if "Internal error: please file an issue" in err_block:
        return None
    return None


def analyze_census_records(
    fn_results: list[dict],
    source_root: pathlib.Path | None = None,
) -> dict:
    """Enrich function census records with exact source spans, direct/transitive roles,
    exclusive primary-blocker LoC sums (deduplicated), and inclusive any-hit rankings."""
    spans_by_file: dict[str, dict[str, tuple[int, int, int]]] = {}
    lines_by_file: dict[str, list[str]] = {}
    file_locs: dict[str, int] = {}
    if source_root is not None:
        for fname, rel in TARGET_REL_PATHS.items():
            p = source_root / rel
            if p.is_file():
                txt = p.read_text()
                lines_by_file[fname] = txt.splitlines()
                file_locs[fname] = len(lines_by_file[fname])
                spans_by_file[fname] = parse_rust_function_spans(txt)

    enriched: list[dict] = []
    for rec in fn_results:
        fname = rec["file"]
        sym = rec["symbol"]
        short_name = symbol_to_short_name(sym)
        st = rec.get("start_line")
        en = rec.get("end_line")
        loc = rec.get("loc")
        if fname in spans_by_file and short_name in spans_by_file[fname]:
            st, en, loc = spans_by_file[fname][short_name]
        loc = int(loc or 0)

        errs = rec.get("errors", [])
        cats: list[str] = []
        for e in errs:
            c = classify_aeneas_error(e)
            if c and c not in cats:
                cats.append(c)
        primary = cats[0] if cats else None

        body = ""
        if fname in lines_by_file and st and en:
            body = "\n".join(lines_by_file[fname][st - 1 : en])

        direct_cats: list[str] = []
        other_fn_err = False
        if rec["status"] != "OK":
            for e in errs:
                c = classify_aeneas_error(e)
                if not c:
                    continue
                m = re.search(r"Source: '([^']+)', lines (\d+):\d+-(\d+):\d+", e)
                is_dir = False
                if m and st and en:
                    sf, l1, l2 = m.group(1), int(m.group(2)), int(m.group(3))
                    if sf.endswith("/" + fname) and not (l2 < st or l1 > en):
                        is_dir = True
                    elif c == "f64_range_constant" and "0.0..=1.0" in body:
                        is_dir = True
                    elif c == "str_pattern_and_slicing" and any(
                        tok in body
                        for tok in (
                            ".strip_prefix(",
                            ".strip_suffix(",
                            ".starts_with(",
                            ".ends_with(",
                            ".find(",
                            ".split(",
                            ".contains(",
                        )
                    ):
                        is_dir = True
                    elif c == "iterator_adapter_chain" and (
                        (".iter()" in body or ".keys()" in body) and ".collect" in body
                    ):
                        is_dir = True
                    elif c == "lazylock_arrow_type" and "SSN_PATTERN" in body:
                        is_dir = True
                    elif (
                        c == "hrtb_fn_item_coercion"
                        and (
                            "str::to_owned" in body
                            or "is_model_response_stage_cel_field" in body
                            or "validate_security_event_field" in body
                        )
                        and short_name != "validate_security_event_field"
                    ):
                        is_dir = True

                    if sf.startswith("crates/capsem-config/src/") and not sf.endswith("lib.rs"):
                        if not (sf.endswith("/" + fname) and not (l2 < st or l1 > en)):
                            if not (short_name == "looks_like_pii" and l1 == 466):
                                if not (
                                    short_name
                                    in (
                                        "validate_security_event_match",
                                        "compile_security_event_match",
                                        "evaluate_security_event_match",
                                    )
                                    and l1 == 913
                                ):
                                    other_fn_err = True
                if is_dir and c not in direct_cats:
                    direct_cats.append(c)

            if any(c not in direct_cats for c in cats):
                other_fn_err = True

            if short_name in (
                "SecurityRuleManagedTarget::validate",
                "SecurityRuleEvaluation::postprocess_rules",
            ):
                other_fn_err = True

            if direct_cats and other_fn_err:
                role = "DIRECT+TRANSITIVE"
            elif direct_cats:
                role = "DIRECT_ONLY"
            else:
                role = "TRANSITIVE_ONLY"
        else:
            role = "OK"

        fatal_cat = None
        if rec["status"] == "ABORT_RC2" and errs:
            for e in reversed(errs):
                fc = classify_aeneas_error(e)
                if fc:
                    fatal_cat = fc
                    break

        enriched.append(
            {
                **rec,
                "short_name": short_name,
                "start_line": st,
                "end_line": en,
                "loc": loc,
                "role": role,
                "primary_category": primary,
                "all_categories": cats,
                "direct_categories": direct_cats,
                "fatal_category": fatal_cat,
            }
        )

    total_fn_loc = sum(r["loc"] for r in enriched)
    failing = [r for r in enriched if r["status"] != "OK"]
    ok_all = [r for r in enriched if r["status"] == "OK"]
    ok_zero = [r for r in ok_all if r.get("axiom_count", 0) == 0]

    by_status = {}
    for st_name in ("OK", "PARTIAL_RC1", "ABORT_RC2"):
        sub = [r for r in enriched if r["status"] == st_name]
        by_status[st_name] = {"count": len(sub), "fn_loc": sum(r["loc"] for r in sub)}
    by_status["OK_ZERO_AXIOM"] = {"count": len(ok_zero), "fn_loc": sum(r["loc"] for r in ok_zero)}

    by_role = {}
    for role_name in ("DIRECT_ONLY", "DIRECT+TRANSITIVE", "TRANSITIVE_ONLY"):
        sub = [r for r in failing if r["role"] == role_name]
        by_role[role_name] = {"count": len(sub), "fn_loc": sum(r["loc"] for r in sub)}

    # Exclusive primary blocker breakdown (deduplicated: sums to exact len(failing) & failing fn LoC)
    primary_groups: dict[str, list[dict]] = defaultdict(list)
    for r in failing:
        primary_groups[r["primary_category"] or "uncategorized"].append(r)
    primary_ranking = [
        {
            "category": cat,
            "label": CATEGORY_LABELS.get(cat, cat),
            "failing_fns": len(rs),
            "direct_fns": sum(1 for x in rs if x["role"] != "TRANSITIVE_ONLY"),
            "transitive_only_fns": sum(1 for x in rs if x["role"] == "TRANSITIVE_ONLY"),
            "abort_rc2_fns": sum(1 for x in rs if x["status"] == "ABORT_RC2"),
            "partial_rc1_fns": sum(1 for x in rs if x["status"] == "PARTIAL_RC1"),
            "dedup_fn_loc": sum(x["loc"] for x in rs),
        }
        for cat, rs in sorted(
            primary_groups.items(),
            key=lambda kv: (-len(kv[1]), -sum(x["loc"] for x in kv[1]), kv[0]),
        )
    ]

    # Inclusive any-hit breakdown (primary + secondary + fatal hits across untruncated logs)
    any_groups: dict[str, list[dict]] = defaultdict(list)
    for r in failing:
        for cat in r["all_categories"]:
            any_groups[cat].append(r)
    inclusive_ranking = [
        {
            "category": cat,
            "label": CATEGORY_LABELS.get(cat, cat),
            "hit_fns": len(rs),
            "abort_rc2_fns": sum(1 for x in rs if x["status"] == "ABORT_RC2"),
            "hit_fn_loc": sum(x["loc"] for x in rs),
        }
        for cat, rs in sorted(
            any_groups.items(),
            key=lambda kv: (-len(kv[1]), -sum(x["loc"] for x in kv[1]), kv[0]),
        )
    ]

    # Direct-root-cause breakdown (only functions whose own body/direct stdlib call hits the feature)
    dir_groups: dict[str, list[dict]] = defaultdict(list)
    for r in failing:
        for cat in r["direct_categories"]:
            dir_groups[cat].append(r)
    direct_ranking = [
        {
            "category": cat,
            "label": CATEGORY_LABELS.get(cat, cat),
            "direct_fns": len(rs),
            "direct_fn_loc": sum(x["loc"] for x in rs),
            "functions": [x["short_name"] for x in rs],
        }
        for cat, rs in sorted(
            dir_groups.items(),
            key=lambda kv: (-sum(x["loc"] for x in kv[1]), -len(kv[1]), kv[0]),
        )
    ]

    fatal_counts = Counter(r["fatal_category"] for r in failing if r["status"] == "ABORT_RC2")

    return {
        "file_locs": file_locs,
        "total_file_loc": sum(file_locs.values()),
        "total_fns": len(enriched),
        "total_fn_loc": total_fn_loc,
        "failing_fns": len(failing),
        "failing_fn_loc": sum(r["loc"] for r in failing),
        "by_status": by_status,
        "by_role": by_role,
        "fatal_abort_causes": dict(fatal_counts),
        "primary_blocker_ranking": primary_ranking,
        "inclusive_blocker_ranking": inclusive_ranking,
        "direct_blocker_ranking": direct_ranking,
        "functions_ranked_by_loc": sorted(
            enriched,
            key=lambda r: (-r["loc"], r["file"], r.get("start_line") or 0),
        ),
    }


def run_self_test() -> None:
    """Offline sanity test for Rust span parsing, error classification, and deduplicated LoC sums."""
    sample_rs = """\
const X: usize = 1;

fn alpha(a: usize) -> usize {
    // brace in comment: { }
    let s = "{ not a brace }";
    a + 1
}

impl Foo {
    pub fn beta(&self) -> Result<(), String> {
        for x in [1, 2] {
            if x == 2 {
                return Err("boom".into());
            }
        }
        Ok(())
    }
}
"""
    spans = parse_rust_function_spans(sample_rs)
    assert spans["alpha"] == (3, 7, 5), f"unexpected alpha span: {spans}"
    assert spans["Foo::beta"] == (10, 17, 8), f"unexpected beta span: {spans}"

    assert classify_aeneas_error("[Error] Early returns inside of loops are not supported yet") == "loop_early_return"
    assert classify_aeneas_error("[Error] Unimplemented | Source: '/rustc/library/core/src/str/pattern.rs', lines 99:0-99:24") == "str_pattern_and_slicing"
    assert classify_aeneas_error("[Error] Internal error | Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 42:0-42:24") == "iterator_adapter_chain"
    assert classify_aeneas_error("[Error] Ignoring the body of 'foo' because of previous error") is None

    mock_records = [
        {"file": "condition.rs", "symbol": "capsem_config::condition::alpha", "status": "OK", "axiom_count": 0, "loc": 5, "errors": []},
        {
            "file": "condition.rs",
            "symbol": "capsem_config::condition::Foo::beta",
            "status": "ABORT_RC2",
            "axiom_count": 0,
            "loc": 8,
            "errors": [
                "[Error] Early returns inside of loops are not supported yet | Source: 'crates/capsem-config/src/condition.rs', lines 10:0-17:1",
                "[Error] Unimplemented | Source: '/rustc/library/core/src/str/pattern.rs', lines 99:0-99:24 | Fatal error: exception Aeneas.Errors.CFailure(_)",
            ],
        },
    ]
    summary = analyze_census_records(mock_records, source_root=None)
    assert summary["total_fns"] == 2
    assert summary["total_fn_loc"] == 13
    assert summary["failing_fns"] == 1
    assert summary["failing_fn_loc"] == 8
    assert sum(row["dedup_fn_loc"] for row in summary["primary_blocker_ranking"]) == summary["failing_fn_loc"]
    assert summary["fatal_abort_causes"] == {"str_pattern_and_slicing": 1}
    print("OK: function_census.py offline self-test passed.")


def run_live_census() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["PATH"] = f"{HOME / '.elan/bin'}:{AENEAS_DIR}:{HOME / '.cargo/bin'}:{env.get('PATH', '')}"
    env["CARGO_TARGET_DIR"] = str(TARGET)
    env["RUSTFLAGS"] = "--cap-lints=allow"

    module_tests = [
        ("pass2c_condition_opaque_no_exclude", OPAQUE_EXT_ONLY + ["--start-from", "capsem_config::condition"]),
        ("pass2d_condition_max_opaque_stdlib", OPAQUE_STD_AND_DEPS + ["--start-from", "capsem_config::condition"]),
        ("pass3c_sigma_opaque_no_exclude", OPAQUE_EXT_ONLY + ["--start-from", "capsem_config::security_rule_profile::sigma"]),
        ("pass3d_sigma_max_opaque_stdlib", OPAQUE_STD_AND_DEPS + ["--start-from", "capsem_config::security_rule_profile::sigma"]),
        ("pass4c_profile_opaque_no_exclude", OPAQUE_EXT_ONLY + ["--start-from", "capsem_config::security_rule_profile"]),
        ("pass4d_profile_max_opaque_stdlib", OPAQUE_STD_AND_DEPS + ["--start-from", "capsem_config::security_rule_profile"]),
    ]

    mod_results = []
    for name, args in module_tests:
        pdir = OUT / name
        shutil.rmtree(pdir, ignore_errors=True)
        pdir.mkdir(parents=True)
        llbc = pdir / "out.llbc"
        t0 = time.monotonic()
        cp = subprocess.run(
            [CHARON, "cargo", "--preset", "aeneas"]
            + args
            + ["--dest-file", str(llbc), "--", "-p", "capsem-config", "--lib"],
            cwd=WORK,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        cdt = time.monotonic() - t0
        ap_rc, adt, alog = None, None, ""
        lean_loc, defs, axioms, errs = 0, [], [], []
        if cp.returncode == 0 and llbc.is_file():
            t1 = time.monotonic()
            ap = subprocess.run(
                [AENEAS, "-backend", "lean", "-dest", str(pdir), str(llbc)],
                cwd=pdir,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            adt = round(time.monotonic() - t1, 2)
            ap_rc = ap.returncode
            alog = clean(ap.stdout)
            (pdir / "aeneas.log").write_text(alog)
            alines = alog.splitlines()
            for idx, l in enumerate(alines):
                if "[Error]" in l:
                    block = " | ".join(
                        s.strip()
                        for s in alines[idx : idx + 4]
                        if s.strip() and not s.strip().startswith("Applied")
                    )
                    errs.append(block)
            for lf in pdir.glob("*.lean"):
                txt = lf.read_text()
                lean_loc += len(txt.splitlines())
                for l in txt.splitlines():
                    ls = l.strip()
                    if ls.startswith("def ") or ls.startswith("public def "):
                        defs.append(ls.split()[1 if ls.startswith("def ") else 2])
                    elif ls.startswith("axiom ") or ls.startswith("public axiom "):
                        axioms.append(ls.split()[1 if ls.startswith("axiom ") else 2])
        print(
            f"[{name}] charon={cp.returncode}({cdt:.2f}s) aeneas={ap_rc}({adt}s) "
            f"errs={len(errs)} lean_loc={lean_loc} defs={len(defs)} axioms={len(axioms)}",
            flush=True,
        )
        mod_results.append(
            {
                "id": name,
                "charon_rc": cp.returncode,
                "charon_s": round(cdt, 2),
                "aeneas_rc": ap_rc,
                "aeneas_s": adt,
                "err_count": len(errs),
                "errs": errs[:30],
                "lean_loc": lean_loc,
                "def_count": len(defs),
                "defs": defs[:50],
                "axiom_count": len(axioms),
                "axioms": axioms[:50],
            }
        )

    fn_results = []
    for ffile, sym in ALL_FUNCTIONS:
        slug = re.sub(r"[^a-zA-Z0-9_]+", "_", sym)
        pdir = OUT / "fns" / slug
        shutil.rmtree(pdir, ignore_errors=True)
        pdir.mkdir(parents=True)
        llbc = pdir / "f.llbc"
        cp = subprocess.run(
            [CHARON, "cargo", "--preset", "aeneas"]
            + OPAQUE_STD_AND_DEPS
            + ["--start-from", sym, "--dest-file", str(llbc), "--", "-p", "capsem-config", "--lib"],
            cwd=WORK,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if cp.returncode != 0 or not llbc.is_file():
            fn_results.append(
                {
                    "file": ffile,
                    "symbol": sym,
                    "status": "CHARON_ERR",
                    "detail": clean(cp.stdout)[-250:],
                    "errors": [],
                }
            )
            continue
        ap = subprocess.run(
            [AENEAS, "-backend", "lean", "-dest", str(pdir), str(llbc)],
            cwd=pdir,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        alog = clean(ap.stdout)
        (pdir / "aeneas.log").write_text(alog)
        errs = []
        fatal = ""
        alines = alog.splitlines()
        for idx, l in enumerate(alines):
            if "[Error]" in l:
                errs.append(
                    " | ".join(
                        s.strip()
                        for s in alines[idx : idx + 4]
                        if s.strip() and not s.strip().startswith("Applied")
                    )
                )
            if "Fatal error:" in l or "Raised at" in l:
                fatal += l.strip() + " | "
        lean_files = list(pdir.glob("*.lean"))
        axioms, defs, lean_loc = [], [], 0
        if lean_files:
            txt = lean_files[0].read_text()
            lean_loc = len(txt.splitlines())
            for l in txt.splitlines():
                ls = l.strip()
                if ls.startswith("axiom ") or ls.startswith("public axiom "):
                    axioms.append(ls.split()[1 if ls.startswith("axiom ") else 2])
                elif ls.startswith("def ") or ls.startswith("public def "):
                    defs.append(ls.split()[1 if ls.startswith("def ") else 2])
        status = (
            "OK"
            if ap.returncode == 0
            else ("PARTIAL_RC1" if ap.returncode == 1 else f"ABORT_RC{ap.returncode}")
        )
        short = sym.split("::")[-1]
        print(
            f"  [{ffile}] {short} -> {status} (defs={len(defs)}, axioms={len(axioms)}) "
            f"{errs[0][:95] if errs else ''}",
            flush=True,
        )
        fn_results.append(
            {
                "file": ffile,
                "symbol": sym,
                "aeneas_rc": ap.returncode,
                "status": status,
                "lean_loc": lean_loc,
                "def_count": len(defs),
                "defs": defs,
                "axiom_count": len(axioms),
                "axioms": axioms,
                "errors": errs,
                "fatal_error": fatal.strip(),
            }
        )

    analysis = analyze_census_records(fn_results, source_root=WORK)
    (OUT / "census.json").write_text(
        json.dumps({"modules": mod_results, "functions": fn_results, "analysis": analysis}, indent=2)
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Charon + Aeneas 89-function census and LoC analyzer.")
    parser.add_argument("--self-test", action="store_true", help="Run offline parser/ranking self-test.")
    parser.add_argument("--analyze", type=pathlib.Path, help="Analyze an existing census.json offline.")
    parser.add_argument(
        "--capsem-root",
        type=pathlib.Path,
        default=None,
        help="Path to unmodified capsem checkout for exact line spans during --analyze.",
    )
    args = parser.parse_args()

    if args.self_test:
        run_self_test()
        return

    if args.analyze is not None:
        raw = json.loads(args.analyze.read_text())
        fn_results = raw["functions"] if isinstance(raw, dict) and "functions" in raw else raw
        summary = analyze_census_records(fn_results, source_root=args.capsem_root)
        print(json.dumps(summary, indent=2))
        return

    run_live_census()


if __name__ == "__main__":
    main()
