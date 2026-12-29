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

"""Z3 SMT-backed static policy linter for Capsem security rules and settings."""

from __future__ import annotations

import time
from dataclasses import asdict, dataclass, field
from enum import Enum
from typing import Any, Sequence

from .cel import smt_str
from .model import (
    ACTION_RESTRICTIVENESS,
    CompiledRule,
    RuleSource,
    SecurityRuleProfile,
    SettingsFile,
    compile_merged_rules,
)
from .smt import (
    field_decls_3state,
    find_z3_binary,
    model_to_policy_event,
    parse_unsat_core,
    parse_z3_model,
    run_z3_batch,
    run_z3_smt2,
)


class Severity(str, Enum):
    ERROR = "error"
    WARNING = "warning"
    INFO = "info"


@dataclass(frozen=True)
class LintFinding:
    code: str
    severity: Severity
    rule_id: str
    message: str
    related_rule_ids: tuple[str, ...] = ()
    witness_event: dict[str, Any] | None = None
    details: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["severity"] = self.severity.value
        return d


@dataclass(frozen=True)
class LintTiming:
    parse_ms: float
    z3_sat_ms: float
    z3_shadow_ms: float
    z3_muc_ms: float
    z3_conflict_ms: float
    total_ms: float
    z3_queries: int

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class LintReport:
    total_rules: int
    enabled_rules: int
    enforcement_rules: int
    dead_rule_ids: tuple[str, ...]
    shadowed_rule_ids: tuple[str, ...]
    findings: tuple[LintFinding, ...]
    timing: LintTiming

    @property
    def error_count(self) -> int:
        return sum(1 for f in self.findings if f.severity == Severity.ERROR)

    @property
    def warning_count(self) -> int:
        return sum(1 for f in self.findings if f.severity == Severity.WARNING)

    @property
    def info_count(self) -> int:
        return sum(1 for f in self.findings if f.severity == Severity.INFO)

    def to_dict(self) -> dict[str, Any]:
        return {
            "total_rules": self.total_rules,
            "enabled_rules": self.enabled_rules,
            "enforcement_rules": self.enforcement_rules,
            "dead_rule_ids": list(self.dead_rule_ids),
            "shadowed_rule_ids": list(self.shadowed_rule_ids),
            "error_count": self.error_count,
            "warning_count": self.warning_count,
            "info_count": self.info_count,
            "timing": self.timing.to_dict(),
            "findings": [f.to_dict() for f in self.findings],
        }


def _collect_fields(rules: Sequence[CompiledRule]) -> list[str]:
    fields: list[str] = []
    seen = set()
    for r in rules:
        for f in r.compiled_condition.fields:
            if f not in seen:
                seen.add(f)
                fields.append(f)
    return fields


def _smt_label_safe(idx: int) -> str:
    return f"r_{idx}"


def _sigma_exact_neg_smt(selections: dict[str, dict[str, list[str]]], condition_str: str) -> str | None:
    """Build exact 3-state SMT formula for Sigma rule (using `not (f == v)` instead of `f != v`)."""
    import re

    tokens = re.findall(r"[()]|[A-Za-z0-9_]+", condition_str)
    pos_map: dict[str, str] = {}
    for name, fvals in selections.items():
        conj = []
        for field_name, vals in fvals.items():
            sym = field_name.replace(".", "_")
            if len(vals) == 1:
                conj.append(f"(and s_{sym} (= v_{sym} {smt_str(vals[0])}))")
            else:
                disj = " ".join(f"(and s_{sym} (= v_{sym} {smt_str(v)}))" for v in vals)
                conj.append(f"(or {disj})")
        pos_map[name] = conj[0] if len(conj) == 1 else "(and " + " ".join(conj) + ")"

    # Sigma grammar: left-to-right `and` / `or` with optional `not <sel>`
    # Mirror sigma.rs token stream (with `and` binding tighter or flat matching CEL `&&` over `||`).
    or_groups: list[list[str]] = [[]]
    negate_next = False
    for tok in tokens:
        if tok == "or":
            or_groups.append([])
        elif tok == "and":
            continue
        elif tok == "not":
            negate_next = True
        elif tok in pos_map:
            expr = f"(not {pos_map[tok]})" if negate_next else pos_map[tok]
            negate_next = False
            or_groups[-1].append(expr)
        else:
            return None
    or_exprs = []
    for g in or_groups:
        if not g:
            return None
        or_exprs.append(g[0] if len(g) == 1 else "(and " + " ".join(g) + ")")
    return or_exprs[0] if len(or_exprs) == 1 else "(or " + " ".join(or_exprs) + ")"


def lint_policy(
    *,
    builtin_profile: SecurityRuleProfile | None = None,
    user_profile: SecurityRuleProfile | None = None,
    corp_profile: SecurityRuleProfile | None = None,
    user_settings: SettingsFile | None = None,
    corp_settings: SettingsFile | None = None,
    include_partial: bool = False,
    z3_bin: str | None = None,
) -> LintReport:
    """Run Z3 static checks over merged (builtin, user, corp) security rules & settings."""
    t_start = time.perf_counter()
    z3 = z3_bin or find_z3_binary()

    t_parse0 = time.perf_counter()
    merged = compile_merged_rules(
        builtin_profile=builtin_profile,
        user_profile=user_profile,
        corp_profile=corp_profile,
        strict_band=False,
    )
    parse_ms = (time.perf_counter() - t_parse0) * 1000.0

    findings: list[LintFinding] = []
    z3_queries = 0

    # 1. Structural priority-band, corp_locked, and compile errors
    for issue in merged.band_issues:
        findings.append(
            LintFinding(
                code="CORP_USER_BAND_VIOLATION",
                severity=Severity.ERROR,
                rule_id=issue.rule_id,
                message=issue.reason,
                details={
                    "source": issue.source.value,
                    "raw_priority": issue.raw_priority,
                    "resolved_priority": issue.resolved_priority,
                    "corp_locked": issue.corp_locked,
                },
            )
        )

    for rule_id, err in merged.compile_errors:
        findings.append(
            LintFinding(
                code="COMPILE_ERROR",
                severity=Severity.ERROR,
                rule_id=rule_id,
                message=err,
            )
        )

    # 2. Rule-ID overwrites across layers
    for old_r, new_r in merged.overwritten_rules:
        if old_r.source == RuleSource.BUILTIN_DEFAULT and new_r.source == RuleSource.USER:
            weakens = ACTION_RESTRICTIVENESS[new_r.action] < ACTION_RESTRICTIVENESS[old_r.action]
            findings.append(
                LintFinding(
                    code="USER_OVERRIDES_BUILTIN_RULE_ID",
                    severity=Severity.WARNING if weakens else Severity.INFO,
                    rule_id=new_r.rule_id,
                    message=(
                        f"user rule '{new_r.name}' ({new_r.action}, prio={new_r.priority}) "
                        f"overwrites built-in rule '{old_r.name}' ({old_r.action}, prio={old_r.priority})"
                    ),
                    related_rule_ids=(old_r.rule_id,),
                )
            )
        elif old_r.source == RuleSource.USER and new_r.source == RuleSource.CORP:
            findings.append(
                LintFinding(
                    code="CORP_OVERRIDES_USER_RULE_ID",
                    severity=Severity.INFO,
                    rule_id=new_r.rule_id,
                    message=f"corp rule '{new_r.name}' replaces user rule '{old_r.name}' with same rule_id",
                    related_rule_ids=(old_r.rule_id,),
                )
            )

    # 3. Settings resolver corp_locked checks (resolver.rs)
    if user_settings is not None and corp_settings is not None:
        for key, u_entry in sorted(user_settings.settings.items()):
            if key in corp_settings.settings:
                c_val = corp_settings.settings[key].get("value")
                u_val = u_entry.get("value")
                if u_val != c_val:
                    findings.append(
                        LintFinding(
                            code="SETTING_CORP_LOCKED_CONFLICT",
                            severity=Severity.INFO,
                            rule_id=f"settings.{key}",
                            message=(
                                f"user setting '{key}' ({u_val!r}) is overridden and corp-locked "
                                f"by corp setting ({c_val!r})"
                            ),
                            details={"user_value": u_val, "corp_value": c_val},
                        )
                    )

    rules = merged.rules
    for r in rules:
        if not r.enabled:
            findings.append(
                LintFinding(
                    code="DISABLED_RULE",
                    severity=Severity.INFO,
                    rule_id=r.rule_id,
                    message=f"rule '{r.name}' ({r.action}) is disabled (enabled=false)",
                )
            )

    # 4. Z3 Satisfiability (Dead / Unsatisfiable condition) in a single batched QF_S call
    # Using `(reset)` per rule inside one Z3 process prevents cross-rule string/regex lemma pollution.
    dead_rule_ids: list[str] = []
    dead_set: set[str] = set()
    z3_sat_ms = 0.0
    if rules:
        sat_lines: list[str] = []
        for r in rules:
            sat_lines.append("(reset)")
            sat_lines.append("(set-logic QF_S)")
            sat_lines.append(field_decls_3state(r.compiled_condition.fields))
            sat_lines.append(f"(assert {r.compiled_condition.to_smt()})")
            sat_lines.append("(check-sat)")
        statuses, z3_sat_ms, _ = run_z3_batch(z3, "\n".join(sat_lines))
        z3_queries += len(rules)
        if len(statuses) != len(rules):
            raise RuntimeError(f"expected {len(rules)} sat statuses from Z3, got {len(statuses)}")
        for r, st in zip(rules, statuses):
            if st == "unsat":
                dead_rule_ids.append(r.rule_id)
                dead_set.add(r.rule_id)
                findings.append(
                    LintFinding(
                        code="DEAD_RULE",
                        severity=Severity.ERROR,
                        rule_id=r.rule_id,
                        message=(
                            f"rule '{r.name}' ({r.action}, prio={r.priority}) has an unsatisfiable "
                            f"condition and can never match any event: {r.condition_raw}"
                        ),
                        details={"priority": r.priority, "action": r.action, "source": r.source.value},
                    )
                )

    # 5. Enforcement shadowing check (only enabled, satisfiable enforcement rules in priority order)
    enf_rules = [r for r in rules if r.enabled and r.is_enforcement and r.rule_id not in dead_set]
    shadowed_rule_ids: list[str] = []
    z3_shadow_ms = 0.0
    z3_muc_ms = 0.0

    if len(enf_rules) > 1:
        enf_field_sets = [set(r.compiled_condition.fields) for r in enf_rules]
        # Fast witness pre-filter: synthesize one SAT event for each rule E_k and check
        # whether it already evades all earlier rules sharing >= 1 field in Python.
        evaded_by_witness: set[int] = set()
        t_sh0 = time.perf_counter()
        for k in range(1, len(enf_rules)):
            rk = enf_rules[k]
            relevant_prev = [j for j in range(k) if not enf_field_sets[j].isdisjoint(enf_field_sets[k])]
            if not relevant_prev:
                evaded_by_witness.add(k)
                continue
            fields = sorted(enf_field_sets[k])
            w_res = run_z3_smt2(
                z3,
                "(set-logic QF_S)\n"
                + field_decls_3state(fields)
                + f"\n(assert {rk.compiled_condition.to_smt()})\n(check-sat)\n(get-model)\n",
            )
            z3_queries += 1
            if w_res.status == "sat":
                ev = model_to_policy_event(parse_z3_model(w_res.stdout), fields)
                if not any(enf_rules[j].compiled_condition.evaluate_event(ev) for j in relevant_prev):
                    evaded_by_witness.add(k)
        z3_shadow_ms += (time.perf_counter() - t_sh0) * 1000.0

        check_indices: list[tuple[int, list[int]]] = []
        enf_fields = _collect_fields(enf_rules)
        decls = field_decls_3state(enf_fields)
        shadow_lines = ["(set-logic QF_S)", decls]
        for idx, r in enumerate(enf_rules):
            shadow_lines.append(f"(define-fun E_{idx} () Bool {r.compiled_condition.to_smt()})")

        for k in range(1, len(enf_rules)):
            if k in evaded_by_witness:
                continue
            relevant_prev = [j for j in range(k) if not enf_field_sets[j].isdisjoint(enf_field_sets[k])]
            if not relevant_prev:
                continue
            check_indices.append((k, relevant_prev))
            earlier = " ".join(f"E_{j}" for j in relevant_prev)
            earlier_disj = f"E_{relevant_prev[0]}" if len(relevant_prev) == 1 else f"(or {earlier})"
            shadow_lines.append("(push)")
            shadow_lines.append(f"(assert (and E_{k} (not {earlier_disj})))")
            shadow_lines.append("(check-sat)")
            shadow_lines.append("(pop)")

        if check_indices:
            statuses, batch_sh_ms, _ = run_z3_batch(z3, "\n".join(shadow_lines))
            z3_shadow_ms += batch_sh_ms
            z3_queries += len(check_indices)
            if len(statuses) != len(check_indices):
                raise RuntimeError(f"expected {len(check_indices)} shadow statuses, got {len(statuses)}")

            for (k, relevant_prev), st in zip(check_indices, statuses):
                if st != "unsat":
                    continue
                rk = enf_rules[k]
                shadowed_rule_ids.append(rk.rule_id)

                # Extract minimal unsat core of shadowing earlier rules
                muc_fields = _collect_fields([rk, *(enf_rules[j] for j in relevant_prev)])
                muc_lines = [
                    "(set-option :produce-unsat-cores true)",
                    "(set-logic QF_S)",
                    field_decls_3state(muc_fields),
                    f"(assert (! {rk.compiled_condition.to_smt()} :named target_rule))",
                ]
                idx_by_label: dict[str, CompiledRule] = {}
                for j in relevant_prev:
                    lbl = _smt_label_safe(j)
                    idx_by_label[lbl] = enf_rules[j]
                    muc_lines.append(f"(assert (! (not {enf_rules[j].compiled_condition.to_smt()}) :named {lbl}))")
                muc_lines.append("(check-sat)")
                muc_lines.append("(get-unsat-core)")
                muc_res = run_z3_smt2(z3, "\n".join(muc_lines))
                z3_muc_ms += muc_res.latency_ms
                z3_queries += 1
                core_labels = [c for c in parse_unsat_core(muc_res.stdout) if c in idx_by_label]
                shadowers = [idx_by_label[lbl] for lbl in core_labels] if core_labels else [enf_rules[j] for j in relevant_prev]

                contradicts_action = any(s.action != rk.action for s in shadowers)
                weakens_action = any(
                    ACTION_RESTRICTIVENESS[s.action] < ACTION_RESTRICTIVENESS[rk.action] for s in shadowers
                )
                shadower_ids = tuple(s.rule_id for s in shadowers)
                shadower_desc = ", ".join(f"{s.rule_id} ({s.action}, prio={s.priority})" for s in shadowers)

                if weakens_action:
                    code = "SHADOWED_ENFORCEMENT_RULE"
                    sev = Severity.ERROR
                    msg = (
                        f"enforcement rule '{rk.name}' ({rk.action}, prio={rk.priority}) is completely "
                        f"shadowed by less-restrictive earlier rule(s) [{shadower_desc}]"
                        + (" (detection telemetry still fires)" if rk.detection_level else "")
                    )
                elif rk.detection_level is not None:
                    code = "ENFORCEMENT_SHADOWED_DETECTION_ACTIVE"
                    sev = Severity.WARNING
                    msg = (
                        f"rule '{rk.name}' ({rk.action}, prio={rk.priority}, detection={rk.detection_level}) "
                        f"is shadowed on enforcement by [{shadower_desc}] (detection_level keeps telemetry active)"
                    )
                else:
                    code = "SHADOWED_ENFORCEMENT_RULE"
                    sev = Severity.ERROR
                    msg = (
                        f"enforcement rule '{rk.name}' ({rk.action}, prio={rk.priority}) is completely "
                        f"shadowed by [{shadower_desc}] and has zero runtime effect"
                    )

                findings.append(
                    LintFinding(
                        code=code,
                        severity=sev,
                        rule_id=rk.rule_id,
                        message=msg,
                        related_rule_ids=shadower_ids,
                        details={
                            "priority": rk.priority,
                            "action": rk.action,
                            "detection_level": rk.detection_level,
                            "contradicts_action": contradicts_action,
                            "weakens_action": weakens_action,
                        },
                    )
                )

    # 6. Corp-vs-User bypass & Corp intra-band conflict checks
    z3_conflict_ms = 0.0
    corp_enf = [r for r in enf_rules if r.corp_locked or r.source == RuleSource.CORP]
    seen_conflict_pairs: set[tuple[str, str]] = set()

    for c_idx, c_rule in enumerate(enf_rules):
        if not (c_rule.corp_locked or c_rule.source == RuleSource.CORP):
            continue
        for u_rule in enf_rules[:c_idx]:
            if u_rule.rule_id == c_rule.rule_id:
                continue
            pair_key = (u_rule.rule_id, c_rule.rule_id)
            if pair_key in seen_conflict_pairs:
                continue
            # Check whenever an earlier non-corp rule is less restrictive than a corp/corp_locked rule,
            # OR whenever two corp rules have conflicting actions.
            u_is_corp = u_rule.source == RuleSource.CORP
            if not u_is_corp:
                if ACTION_RESTRICTIVENESS[u_rule.action] >= ACTION_RESTRICTIVENESS[c_rule.action]:
                    continue
                code = "CORP_LOCKED_BYPASS"
                sev = Severity.ERROR
            else:
                if u_rule.action == c_rule.action:
                    continue
                code = "CORP_ACTION_CONFLICT"
                weakens = ACTION_RESTRICTIVENESS[u_rule.action] < ACTION_RESTRICTIVENESS[c_rule.action]
                sev = Severity.ERROR if weakens else Severity.WARNING

            fields = _collect_fields([u_rule, c_rule])
            smt2 = (
                "(set-logic QF_S)\n"
                + field_decls_3state(fields)
                + f"\n(assert {u_rule.compiled_condition.to_smt()})\n"
                + f"(assert {c_rule.compiled_condition.to_smt()})\n"
                + "(check-sat)\n(get-model)\n"
            )
            res = run_z3_smt2(z3, smt2)
            z3_conflict_ms += res.latency_ms
            z3_queries += 1
            if res.status == "sat":
                seen_conflict_pairs.add(pair_key)
                witness = model_to_policy_event(parse_z3_model(res.stdout), fields)
                findings.append(
                    LintFinding(
                        code=code,
                        severity=sev,
                        rule_id=c_rule.rule_id,
                        related_rule_ids=(u_rule.rule_id,),
                        witness_event=witness,
                        message=(
                            f"{u_rule.source.value} rule '{u_rule.name}' ({u_rule.action}, prio={u_rule.priority}) "
                            f"precedes corp rule '{c_rule.name}' ({c_rule.action}, prio={c_rule.priority}) "
                            f"on overlapping events"
                        ),
                        details={
                            "preceding_rule": u_rule.rule_id,
                            "preceding_priority": u_rule.priority,
                            "preceding_action": u_rule.action,
                            "corp_priority": c_rule.priority,
                            "corp_action": c_rule.action,
                        },
                    )
                )

    # 7. Sigma negation fail-open check (3-state distinction between `!=` and `!(==)`)
    for r in rules:
        if r.sigma_meta and r.sigma_meta.get("negated_selections"):
            exact_smt = _sigma_exact_neg_smt(
                r.sigma_meta["selections"],
                r.sigma_meta["condition"],
            )
            if exact_smt is None:
                continue
            fields = _collect_fields([r])
            smt2 = (
                "(set-logic QF_S)\n"
                + field_decls_3state(fields)
                + f"\n(assert (distinct {r.compiled_condition.to_smt()} {exact_smt}))\n"
                + "(check-sat)\n(get-model)\n"
            )
            res = run_z3_smt2(z3, smt2)
            z3_conflict_ms += res.latency_ms
            z3_queries += 1
            if res.status == "sat":
                witness = model_to_policy_event(parse_z3_model(res.stdout), fields)
                findings.append(
                    LintFinding(
                        code="SIGMA_NEGATION_FAIL_OPEN",
                        severity=Severity.ERROR,
                        rule_id=r.rule_id,
                        witness_event=witness,
                        message=(
                            f"Sigma rule '{r.name}' uses negated selection(s) "
                            f"{r.sigma_meta['negated_selections']} which compile to `!=` and fail open "
                            f"when the negated field is absent or non-scalar"
                        ),
                        details={"negated_selections": r.sigma_meta["negated_selections"]},
                    )
                )

    # 8. Optional partial cross-rule action conflicts across all remaining enforcement rules
    if include_partial and len(enf_rules) > 1:
        enf_field_sets = [set(r.compiled_condition.fields) for r in enf_rules]
        for i in range(len(enf_rules)):
            for j in range(i + 1, len(enf_rules)):
                ri, rj = enf_rules[i], enf_rules[j]
                if ri.action == rj.action:
                    continue
                if (ri.rule_id, rj.rule_id) in seen_conflict_pairs:
                    continue
                if rj.rule_id in shadowed_rule_ids:
                    continue
                if enf_field_sets[i].isdisjoint(enf_field_sets[j]):
                    continue
                fields = _collect_fields([ri, rj])
                smt2 = (
                    "(set-option :timeout 1000)\n"
                    "(set-logic QF_S)\n"
                    + field_decls_3state(fields)
                    + f"\n(assert {ri.compiled_condition.to_smt()})\n"
                    + f"(assert {rj.compiled_condition.to_smt()})\n"
                    + "(check-sat)\n(get-model)\n"
                )
                res = run_z3_smt2(z3, smt2, timeout_s=5.0)
                z3_conflict_ms += res.latency_ms
                z3_queries += 1
                if res.status == "sat":
                    witness = model_to_policy_event(parse_z3_model(res.stdout), fields)
                    findings.append(
                        LintFinding(
                            code="PARTIAL_ACTION_CONFLICT",
                            severity=Severity.INFO,
                            rule_id=rj.rule_id,
                            related_rule_ids=(ri.rule_id,),
                            witness_event=witness,
                            message=(
                                f"rule '{ri.name}' ({ri.action}, prio={ri.priority}) overlaps partially "
                                f"with '{rj.name}' ({rj.action}, prio={rj.priority})"
                            ),
                        )
                    )

    total_ms = (time.perf_counter() - t_start) * 1000.0
    timing = LintTiming(
        parse_ms=round(parse_ms, 2),
        z3_sat_ms=round(z3_sat_ms, 2),
        z3_shadow_ms=round(z3_shadow_ms, 2),
        z3_muc_ms=round(z3_muc_ms, 2),
        z3_conflict_ms=round(z3_conflict_ms, 2),
        total_ms=round(total_ms, 2),
        z3_queries=z3_queries,
    )
    return LintReport(
        total_rules=len(rules),
        enabled_rules=sum(1 for r in rules if r.enabled),
        enforcement_rules=len(enf_rules),
        dead_rule_ids=tuple(dead_rule_ids),
        shadowed_rule_ids=tuple(shadowed_rule_ids),
        findings=tuple(findings),
        timing=timing,
    )


def lint_settings_and_rules(
    *,
    builtin_toml: str | None = None,
    user_toml: str | None = None,
    corp_toml: str | None = None,
    sigma_yaml: str | None = None,
    include_partial: bool = False,
    z3_bin: str | None = None,
) -> LintReport:
    """Convenience entrypoint linting raw TOML/YAML strings."""
    builtin_prof = SecurityRuleProfile.from_toml_str(builtin_toml) if builtin_toml else None
    user_settings = SettingsFile.from_toml_str(user_toml) if user_toml else None
    corp_settings = SettingsFile.from_toml_str(corp_toml) if corp_toml else None

    user_prof = user_settings.as_security_rule_profile(include_corp=True) if user_settings else None
    corp_prof = corp_settings.as_security_rule_profile(include_corp=True) if corp_settings else None

    if sigma_yaml:
        sigma_prof = SecurityRuleProfile.from_sigma_yaml_str(sigma_yaml)
        if user_prof is None:
            user_prof = sigma_prof
        else:
            user_prof.profiles_rules.update(sigma_prof.profiles_rules)
            user_prof.sigma_meta_by_key.update(sigma_prof.sigma_meta_by_key)

    return lint_policy(
        builtin_profile=builtin_prof,
        user_profile=user_prof,
        corp_profile=corp_prof,
        user_settings=user_settings,
        corp_settings=corp_settings,
        include_partial=include_partial,
        z3_bin=z3_bin,
    )
