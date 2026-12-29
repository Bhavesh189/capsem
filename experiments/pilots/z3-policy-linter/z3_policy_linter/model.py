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

"""Capsem SecurityRuleProfile, Sigma YAML, SettingsFile, and Resolver policy model.

Faithfully mirrors:
  - `crates/capsem-config/src/security_rule_profile.rs`
  - `crates/capsem-config/src/security_rule_profile/sigma.rs`
  - `crates/capsem-config/src/resolver.rs`
  - `crates/capsem-core/src/net/policy_config/builder.rs`
  - `crates/capsem-core/src/net/policy_config/active_policy/toggles.rs`
"""

from __future__ import annotations

import json
import re
import tomllib
from dataclasses import dataclass, field
from enum import Enum
from typing import Any

import yaml

from .cel import CompiledCondition, compile_condition

CORP_PRIORITY_MIN = -1000
CORP_PRIORITY_MAX = -10
USER_PRIORITY_MIN = 10
USER_PRIORITY_MAX = 1000
DEFAULT_RULE_PRIORITY = USER_PRIORITY_MAX + 1  # 1001

ENFORCEMENT_ACTIONS = frozenset({"allow", "ask", "block"})
ALL_ACTIONS = frozenset({"allow", "ask", "block", "preprocess", "rewrite", "postprocess"})
ACTION_ALIASES = {
    "redact": "rewrite",
    "mutate": "rewrite",
    "neutralize": "rewrite",
}

ACTION_RESTRICTIVENESS = {
    "allow": 0,
    "preprocess": 0,
    "rewrite": 0,
    "postprocess": 0,
    "ask": 1,
    "block": 2,
}


class RuleSource(str, Enum):
    BUILTIN_DEFAULT = "builtin_default"
    USER = "user"
    CORP = "corp"

    def default_priority(self, corp_locked: bool) -> int:
        if corp_locked or self == RuleSource.CORP:
            return CORP_PRIORITY_MAX
        if self == RuleSource.BUILTIN_DEFAULT:
            return DEFAULT_RULE_PRIORITY
        return USER_PRIORITY_MIN


@dataclass(frozen=True)
class RawSecurityRule:
    rule_id: str
    provider: str
    namespace: str
    rule_key: str
    default_rule: bool
    name: str
    action: str
    condition_raw: str
    enabled: bool
    detection_level: str | None
    raw_priority: int | str | None
    corp_locked_flag: bool
    source: RuleSource
    reason: str | None = None
    sigma_meta: dict[str, Any] | None = None


@dataclass(frozen=True)
class PriorityBandIssue:
    rule_id: str
    source: RuleSource
    raw_priority: int | str | None
    resolved_priority: int | None
    corp_locked: bool
    reason: str


@dataclass(frozen=True)
class CompiledRule:
    rule_id: str
    provider: str
    namespace: str
    rule_key: str
    default_rule: bool
    enabled: bool
    name: str
    action: str
    condition_raw: str
    compiled_condition: CompiledCondition
    detection_level: str | None
    priority: int
    corp_locked: bool
    source: RuleSource
    reason: str | None = None
    sigma_meta: dict[str, Any] | None = None

    @property
    def is_enforcement(self) -> bool:
        return self.action in ENFORCEMENT_ACTIONS

    @property
    def sort_key(self) -> tuple[int, str]:
        return (self.priority, self.rule_id)


@dataclass
class SecurityRuleProfile:
    default: dict[str, dict[str, Any]] = field(default_factory=dict)
    corp_rules: dict[str, dict[str, Any]] = field(default_factory=dict)
    profiles_rules: dict[str, dict[str, Any]] = field(default_factory=dict)
    ai: dict[str, dict[str, Any]] = field(default_factory=dict)
    plugins: dict[str, dict[str, Any]] = field(default_factory=dict)
    sigma_meta_by_key: dict[str, dict[str, Any]] = field(default_factory=dict)

    @classmethod
    def from_toml_str(cls, text: str) -> "SecurityRuleProfile":
        data = tomllib.loads(text)
        return cls.from_mapping(data)

    @classmethod
    def from_mapping(cls, data: dict[str, Any]) -> "SecurityRuleProfile":
        corp = data.get("corp") or {}
        profiles = data.get("profiles") or {}
        return cls(
            default=dict(data.get("default") or {}),
            corp_rules=dict(corp.get("rules") or {}),
            profiles_rules=dict(profiles.get("rules") or {}),
            ai=dict(data.get("ai") or {}),
            plugins=dict(data.get("plugins") or {}),
        )

    @classmethod
    def from_sigma_yaml_str(cls, text: str) -> "SecurityRuleProfile":
        docs = [d for d in yaml.safe_load_all(text) if d is not None]
        if not docs:
            raise ValueError("security rule Sigma YAML: no rules found")
        profile = cls()
        for doc in docs:
            rule_key, rule_dict, sigma_meta = _sigma_doc_to_rule(doc)
            if rule_key in profile.profiles_rules:
                raise ValueError(f"duplicate Sigma-derived rule '{rule_key}'")
            profile.profiles_rules[rule_key] = rule_dict
            profile.sigma_meta_by_key[rule_key] = sigma_meta
        return profile

    def extract_raw_rules(self, source: RuleSource) -> list[RawSecurityRule]:
        out: list[RawSecurityRule] = []
        for rule_key, rule in self.default.items():
            compiled_key = f"default_{rule_key}"
            out.append(
                _to_raw_rule(
                    rule_id=f"profiles.rules.{compiled_key}",
                    provider="profiles",
                    namespace="profiles",
                    rule_key=compiled_key,
                    default_rule=True,
                    rule=rule,
                    source=source,
                    sigma_meta=None,
                )
            )
        for rule_key, rule in self.corp_rules.items():
            out.append(
                _to_raw_rule(
                    rule_id=f"corp.rules.{rule_key}",
                    provider="corp",
                    namespace="corp",
                    rule_key=rule_key,
                    default_rule=False,
                    rule=rule,
                    source=RuleSource.CORP,
                    sigma_meta=None,
                )
            )
        for rule_key, rule in self.profiles_rules.items():
            out.append(
                _to_raw_rule(
                    rule_id=f"profiles.rules.{rule_key}",
                    provider="profiles",
                    namespace="profiles",
                    rule_key=rule_key,
                    default_rule=False,
                    rule=rule,
                    source=source,
                    sigma_meta=self.sigma_meta_by_key.get(rule_key),
                )
            )
        for provider_id, prov in self.ai.items():
            for rule_key, rule in (prov.get("rules") or {}).items():
                out.append(
                    _to_raw_rule(
                        rule_id=f"profiles.rules.ai_{provider_id}_{rule_key}",
                        provider=provider_id,
                        namespace="profiles",
                        rule_key=rule_key,
                        default_rule=False,
                        rule=rule,
                        source=source,
                        sigma_meta=None,
                    )
                )
        return out


@dataclass
class SettingsFile:
    settings: dict[str, dict[str, Any]] = field(default_factory=dict)
    default: dict[str, dict[str, Any]] = field(default_factory=dict)
    profiles_rules: dict[str, dict[str, Any]] = field(default_factory=dict)
    corp_rules: dict[str, dict[str, Any]] = field(default_factory=dict)
    ai: dict[str, dict[str, Any]] = field(default_factory=dict)
    plugins: dict[str, dict[str, Any]] = field(default_factory=dict)

    @classmethod
    def from_toml_str(cls, text: str) -> "SettingsFile":
        data = tomllib.loads(text)
        return cls(
            settings=dict(data.get("settings") or {}),
            default=dict(data.get("default") or {}),
            profiles_rules=dict((data.get("profiles") or {}).get("rules") or {}),
            corp_rules=dict((data.get("corp") or {}).get("rules") or {}),
            ai=dict(data.get("ai") or {}),
            plugins=dict(data.get("plugins") or {}),
        )

    def as_security_rule_profile(self, include_corp: bool = False) -> SecurityRuleProfile:
        return SecurityRuleProfile(
            default=dict(self.default),
            corp_rules=dict(self.corp_rules) if include_corp else {},
            profiles_rules=dict(self.profiles_rules),
            ai=dict(self.ai),
            plugins=dict(self.plugins),
        )


def _normalize_action(raw: str) -> str:
    low = str(raw).strip().lower()
    low = ACTION_ALIASES.get(low, low)
    if low not in ALL_ACTIONS:
        raise ValueError(f"unknown security rule action {raw!r}")
    return low


def _to_raw_rule(
    *,
    rule_id: str,
    provider: str,
    namespace: str,
    rule_key: str,
    default_rule: bool,
    rule: dict[str, Any],
    source: RuleSource,
    sigma_meta: dict[str, Any] | None,
) -> RawSecurityRule:
    return RawSecurityRule(
        rule_id=rule_id,
        provider=provider,
        namespace=namespace,
        rule_key=rule_key,
        default_rule=default_rule,
        name=str(rule.get("name") or rule_key),
        action=_normalize_action(rule["action"]),
        condition_raw=str(rule["match"]),
        enabled=bool(rule.get("enabled", True)),
        detection_level=rule.get("detection_level"),
        raw_priority=rule.get("priority"),
        corp_locked_flag=bool(rule.get("corp_locked", False)),
        source=source,
        reason=rule.get("reason"),
        sigma_meta=sigma_meta,
    )


def resolve_rule_priority(raw: RawSecurityRule) -> tuple[int, PriorityBandIssue | None]:
    """Resolve effective priority and return any Capsem priority-band / corp_locked violation."""
    if raw.raw_priority is None:
        prio = raw.source.default_priority(raw.corp_locked_flag)
    elif isinstance(raw.raw_priority, str):
        if raw.raw_priority == "default":
            prio = DEFAULT_RULE_PRIORITY
        else:
            return (
                DEFAULT_RULE_PRIORITY,
                PriorityBandIssue(
                    rule_id=raw.rule_id,
                    source=raw.source,
                    raw_priority=raw.raw_priority,
                    resolved_priority=None,
                    corp_locked=raw.corp_locked_flag,
                    reason=f"unknown named priority {raw.raw_priority!r}",
                ),
            )
    else:
        prio = int(raw.raw_priority)

    # Check user setting corp_locked=true (forbidden in security_rule_profile.rs)
    if raw.source == RuleSource.USER and raw.corp_locked_flag:
        return (
            prio,
            PriorityBandIssue(
                rule_id=raw.rule_id,
                source=raw.source,
                raw_priority=raw.raw_priority,
                resolved_priority=prio,
                corp_locked=True,
                reason=f"rule '{raw.rule_id}' sets corp_locked=true, which only corp config may set",
            ),
        )

    if raw.raw_priority == "default":
        if raw.corp_locked_flag or raw.source == RuleSource.CORP:
            return (
                prio,
                PriorityBandIssue(
                    rule_id=raw.rule_id,
                    source=raw.source,
                    raw_priority=raw.raw_priority,
                    resolved_priority=prio,
                    corp_locked=raw.corp_locked_flag,
                    reason=f"corp rule '{raw.name}' cannot use named 'default' priority",
                ),
            )
        return (prio, None)

    if raw.source == RuleSource.BUILTIN_DEFAULT and raw.raw_priority is None:
        return (prio, None)

    if not (CORP_PRIORITY_MIN <= prio <= USER_PRIORITY_MAX):
        return (
            prio,
            PriorityBandIssue(
                rule_id=raw.rule_id,
                source=raw.source,
                raw_priority=raw.raw_priority,
                resolved_priority=prio,
                corp_locked=raw.corp_locked_flag,
                reason=f"rule '{raw.name}' priority {prio} outside [-1000, 1000]",
            ),
        )

    if raw.corp_locked_flag or raw.source == RuleSource.CORP:
        if prio <= CORP_PRIORITY_MAX:
            return (prio, None)
        return (
            prio,
            PriorityBandIssue(
                rule_id=raw.rule_id,
                source=raw.source,
                raw_priority=raw.raw_priority,
                resolved_priority=prio,
                corp_locked=raw.corp_locked_flag,
                reason=f"corp rule '{raw.name}' priority {prio} must be <= {CORP_PRIORITY_MAX}",
            ),
        )

    if raw.source == RuleSource.BUILTIN_DEFAULT:
        if prio == DEFAULT_RULE_PRIORITY:
            return (prio, None)
        return (
            prio,
            PriorityBandIssue(
                rule_id=raw.rule_id,
                source=raw.source,
                raw_priority=raw.raw_priority,
                resolved_priority=prio,
                corp_locked=False,
                reason=f"builtin default rule '{raw.name}' priority {prio} must be 'default' (1001)",
            ),
        )

    # User source
    if prio < 0:
        return (
            prio,
            PriorityBandIssue(
                rule_id=raw.rule_id,
                source=raw.source,
                raw_priority=raw.raw_priority,
                resolved_priority=prio,
                corp_locked=False,
                reason=f"user rule '{raw.name}' priority {prio} overlaps negative corp band",
            ),
        )
    if prio < USER_PRIORITY_MIN:
        return (
            prio,
            PriorityBandIssue(
                rule_id=raw.rule_id,
                source=raw.source,
                raw_priority=raw.raw_priority,
                resolved_priority=prio,
                corp_locked=False,
                reason=f"user rule '{raw.name}' priority {prio} falls in reserved gap (0..9), must be >= {USER_PRIORITY_MIN}",
            ),
        )
    return (prio, None)


@dataclass
class MergeResult:
    rules: list[CompiledRule]
    band_issues: list[PriorityBandIssue]
    overwritten_rules: list[tuple[CompiledRule, CompiledRule]]  # (overwritten, winner)
    compile_errors: list[tuple[str, str]]  # (rule_id, error)


def compile_merged_rules(
    *,
    builtin_profile: SecurityRuleProfile | None = None,
    user_profile: SecurityRuleProfile | None = None,
    corp_profile: SecurityRuleProfile | None = None,
    strict_band: bool = False,
) -> MergeResult:
    """Compile and merge (builtin_default, user, corp) rules matching builder.rs order.

    When `strict_band=False` (default for static linting), rules with invalid priority
    bands or user `corp_locked` flags still compile into the rule set so downstream
    semantic Z3 bypass checks can exhibit concrete exploit witnesses alongside the
    `PriorityBandIssue` diagnostic.
    """
    by_rule_id: dict[str, CompiledRule] = {}
    band_issues: list[PriorityBandIssue] = []
    overwritten: list[tuple[CompiledRule, CompiledRule]] = []
    compile_errors: list[tuple[str, str]] = []

    layers: list[tuple[SecurityRuleProfile | None, RuleSource]] = [
        (builtin_profile, RuleSource.BUILTIN_DEFAULT),
        (user_profile, RuleSource.USER),
        (corp_profile, RuleSource.CORP),
    ]

    for prof, src in layers:
        if prof is None:
            continue
        for raw in prof.extract_raw_rules(src):
            prio, issue = resolve_rule_priority(raw)
            if issue is not None:
                band_issues.append(issue)
                if strict_band:
                    compile_errors.append((raw.rule_id, issue.reason))
                    continue
            try:
                compiled_cond = compile_condition(raw.condition_raw)
            except Exception as exc:
                compile_errors.append((raw.rule_id, str(exc)))
                continue

            comp = CompiledRule(
                rule_id=raw.rule_id,
                provider=raw.provider,
                namespace=raw.namespace,
                rule_key=raw.rule_key,
                default_rule=raw.default_rule,
                enabled=raw.enabled,
                name=raw.name,
                action=raw.action,
                condition_raw=raw.condition_raw,
                compiled_condition=compiled_cond,
                detection_level=raw.detection_level,
                priority=prio,
                corp_locked=raw.corp_locked_flag or (raw.source == RuleSource.CORP),
                source=raw.source,
                reason=raw.reason,
                sigma_meta=raw.sigma_meta,
            )
            if raw.rule_id in by_rule_id:
                overwritten.append((by_rule_id[raw.rule_id], comp))
            by_rule_id[raw.rule_id] = comp

    rules = sorted(by_rule_id.values(), key=lambda r: r.sort_key)
    return MergeResult(
        rules=rules,
        band_issues=band_issues,
        overwritten_rules=overwritten,
        compile_errors=compile_errors,
    )


def load_profile_toml(path: str) -> SecurityRuleProfile:
    with open(path, "r", encoding="utf-8") as fh:
        return SecurityRuleProfile.from_toml_str(fh.read())


def load_sigma_yaml(path: str) -> SecurityRuleProfile:
    with open(path, "r", encoding="utf-8") as fh:
        return SecurityRuleProfile.from_sigma_yaml_str(fh.read())


def load_settings_toml(path: str) -> SettingsFile:
    with open(path, "r", encoding="utf-8") as fh:
        return SettingsFile.from_toml_str(fh.read())


# ---------------------------------------------------------------------------
# Sigma YAML -> SecurityRule translation (exact parity with sigma.rs)
# ---------------------------------------------------------------------------


def _derive_sigma_rule_key(title: str) -> str:
    out: list[str] = []
    last_was_sep = True
    for ch in title:
        if ch.isascii() and ch.isalnum():
            out.append(ch.lower())
            last_was_sep = False
        elif not last_was_sep:
            out.append("_")
            last_was_sep = True
    key = "".join(out).rstrip("_")
    if len(key) > 64:
        key = key[:64].rstrip("_")
    if not key:
        raise ValueError(f"invalid Sigma rule title {title!r}")
    return key


def _sigma_scalar_to_str(val: Any) -> str:
    if isinstance(val, bool):
        return "true" if val else "false"
    if isinstance(val, (str, int, float)):
        return str(val)
    raise ValueError(f"Sigma field value must be scalar, got {type(val).__name__}")


def _join_grouped(clauses: list[str], op: str) -> str:
    expr = op.join(clauses)
    return f"({expr})" if len(clauses) > 1 else expr


def _sigma_doc_to_rule(doc: dict[str, Any]) -> tuple[str, dict[str, Any], dict[str, Any]]:
    title = doc["title"]
    logsource = doc.get("logsource") or {}
    if logsource.get("product") != "capsem" or logsource.get("service") != "security_event":
        raise ValueError(f"Sigma rule '{title}' must use logsource product=capsem service=security_event")
    detection = doc.get("detection") or {}
    cond_str = detection.get("condition")
    if not isinstance(cond_str, str) or not cond_str.strip():
        raise ValueError(f"Sigma rule '{title}' missing detection.condition")

    selections: dict[str, tuple[str, str]] = {}
    parsed_selections: dict[str, dict[str, list[str]]] = {}
    for name, mapping in detection.items():
        if name == "condition":
            continue
        if not isinstance(mapping, dict) or not mapping:
            raise ValueError(f"Sigma selection '{name}' must be a non-empty mapping")
        pos_parts: list[str] = []
        neg_parts: list[str] = []
        field_vals: dict[str, list[str]] = {}
        for field, expected in mapping.items():
            if isinstance(expected, list):
                if not expected:
                    raise ValueError(f"Sigma field '{field}' sequence must not be empty")
                vals = [_sigma_scalar_to_str(v) for v in expected]
                pos_parts.append(_join_grouped([f"{field} == {json.dumps(v)}" for v in vals], " || "))
                neg_parts.append(_join_grouped([f"{field} != {json.dumps(v)}" for v in vals], " && "))
                field_vals[field] = vals
            else:
                v = _sigma_scalar_to_str(expected)
                pos_parts.append(f"{field} == {json.dumps(v)}")
                neg_parts.append(f"{field} != {json.dumps(v)}")
                field_vals[field] = [v]
        selections[name] = (_join_grouped(pos_parts, " && "), _join_grouped(neg_parts, " || "))
        parsed_selections[name] = field_vals

    tokens = re.findall(r"[()]|[A-Za-z0-9_]+", cond_str)
    out: list[str] = []
    negate_next = False
    negated_selections: list[str] = []
    for tok in tokens:
        if tok == "and":
            out.append("&&")
        elif tok == "or":
            out.append("||")
        elif tok == "not":
            if negate_next:
                raise ValueError("Sigma condition has repeated 'not'")
            negate_next = True
        elif tok in ("(", ")"):
            raise ValueError("Sigma condition grouping is not supported")
        else:
            if tok not in selections:
                raise ValueError(f"Sigma condition references unknown selection '{tok}'")
            pos, neg = selections[tok]
            if negate_next:
                out.append(neg)
                negated_selections.append(tok)
                negate_next = False
            else:
                out.append(pos)
    if negate_next:
        raise ValueError("Sigma condition ends with 'not'")

    capsem_meta = doc.get("capsem") or {}
    rule_key = _derive_sigma_rule_key(title)
    rule_dict: dict[str, Any] = {
        "name": rule_key,
        "action": capsem_meta.get("action") or "allow",
        "match": " ".join(out),
        "enabled": True,
        "detection_level": doc.get("level"),
        "priority": capsem_meta.get("priority"),
        "corp_locked": bool(capsem_meta.get("corp_locked", False)),
        "reason": capsem_meta.get("reason") or doc.get("description"),
    }
    sigma_meta = {
        "title": title,
        "condition": cond_str,
        "selections": parsed_selections,
        "negated_selections": negated_selections,
    }
    return rule_key, rule_dict, sigma_meta
