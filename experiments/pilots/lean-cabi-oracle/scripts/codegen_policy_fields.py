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

"""Deterministic Capsem policy-schema -> Lean 4 codegen & zero-drift verifier.

Extracts directly from `crates/capsem-config/src/`:
  - `SECURITY_EVENT_CEL_FIELDS` (all 113 sorted policy CEL fields)
  - `security_event_type_is_known` (all 21 known security event types)
  - `SecurityRuleAction` (all 6 enforcement/lifecycle rule actions)
  - `MAX_COMPILED_CLAUSES` and `MAX_COMPILED_ATOMS` complexity bounds

Emits `LeanCabiOracle/Generated/PolicyFields.lean` (Lean 4 module-system
compliant, compatible with v4.36.0 and v4.33.1) and verifies byte-for-byte
zero drift in `--check` mode.
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import pathlib
import re
import sys


def _strip_rust_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    in_str = False
    while i < n:
        if in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            i += 1
            continue
        if src[i : i + 2] == "//":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src[i : i + 2] == "/*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i : i + 2] == "/*":
                    depth += 1
                    i += 2
                elif src[i : i + 2] == "*/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        if src[i] == '"':
            in_str = True
        out.append(src[i])
        i += 1
    return "".join(out)


def _extract_cel_fields(lib_rs: str) -> list[str]:
    m = re.search(
        r"pub\s+const\s+SECURITY_EVENT_CEL_FIELDS\s*:\s*&\[&str\]\s*=\s*&\[(.*?)\];",
        lib_rs,
        re.DOTALL,
    )
    if not m:
        raise ValueError("SECURITY_EVENT_CEL_FIELDS not found in capsem-config/src/lib.rs")
    fields = re.findall(r'"([^"]+)"', m.group(1))
    if not fields:
        raise ValueError("SECURITY_EVENT_CEL_FIELDS extracted empty list")
    return fields


def _extract_event_types(lib_rs: str) -> list[str]:
    m = re.search(
        r"pub\s+fn\s+security_event_type_is_known\s*\([^)]*\)\s*->\s*bool\s*\{(.*?)\n\}",
        lib_rs,
        re.DOTALL,
    )
    if not m:
        raise ValueError("security_event_type_is_known not found in capsem-config/src/lib.rs")
    events = re.findall(r'"([^"]+)"', m.group(1))
    if not events:
        raise ValueError("security_event_type_is_known extracted empty list")
    return events


def _extract_rule_actions(profile_rs: str) -> list[tuple[str, str]]:
    m = re.search(
        r"pub\s+enum\s+SecurityRuleAction\s*\{(.*?)\}",
        profile_rs,
        re.DOTALL,
    )
    if not m:
        raise ValueError("pub enum SecurityRuleAction not found in security_rule_profile.rs")
    body = _strip_rust_comments(m.group(1))
    variants: list[str] = []
    for line in body.splitlines():
        s = line.strip()
        if not s or s.startswith("#["):
            continue
        vm = re.match(r"^([A-Z][A-Za-z0-9_]*)\s*,?$", s)
        if vm:
            variants.append(vm.group(1))
    if not variants:
        raise ValueError("SecurityRuleAction extracted empty variant list")

    m_str = re.search(
        r"impl\s+SecurityRuleAction\s*\{.*?pub\s+(?:const\s+)?fn\s+as_str\s*\([^)]*\)\s*->\s*&'static\s+str\s*\{(.*?)\n    \}",
        profile_rs,
        re.DOTALL,
    )
    str_map: dict[str, str] = {}
    if m_str:
        for vm in re.finditer(r"Self::([A-Z][A-Za-z0-9_]*)\s*=>\s*\"([^\"]+)\"", m_str.group(1)):
            str_map[vm.group(1)] = vm.group(2)

    out: list[tuple[str, str]] = []
    for v in variants:
        out.append((v, str_map.get(v, v.lower())))
    return out


def _extract_complexity_const(condition_rs: str, name: str) -> int:
    m = re.search(
        rf"(?:pub\s+)?const\s+{re.escape(name)}\s*:\s*usize\s*=\s*([0-9_]+(?:\s*\*\s*[0-9_]+)*)\s*;",
        condition_rs,
    )
    if not m:
        raise ValueError(f"const {name} not found in capsem-config/src/condition.rs")
    acc = 1
    for part in m.group(1).split("*"):
        acc *= int(part.strip().replace("_", ""))
    return acc


def _field_ctor(field: str) -> str:
    return field.replace(".", "_")


def _event_ctor(event: str) -> str:
    parts = re.split(r"[._]", event)
    if not parts:
        raise ValueError(f"invalid event name: {event!r}")
    return parts[0] + "".join(p[:1].upper() + p[1:] for p in parts[1:])


def _lower_first(name: str) -> str:
    return name[:1].lower() + name[1:]


def generate_lean(capsem_root: pathlib.Path) -> tuple[str, dict[str, int]]:
    lib_path = capsem_root / "crates" / "capsem-config" / "src" / "lib.rs"
    profile_path = capsem_root / "crates" / "capsem-config" / "src" / "security_rule_profile.rs"
    cond_path = capsem_root / "crates" / "capsem-config" / "src" / "condition.rs"

    for p in (lib_path, profile_path, cond_path):
        if not p.is_file():
            raise FileNotFoundError(f"Missing expected capsem-config source file: {p}")

    lib_rs = _strip_rust_comments(lib_path.read_text(encoding="utf-8"))
    profile_rs = _strip_rust_comments(profile_path.read_text(encoding="utf-8"))
    cond_rs = _strip_rust_comments(cond_path.read_text(encoding="utf-8"))

    cel_fields = _extract_cel_fields(lib_rs)
    event_types = _extract_event_types(lib_rs)
    rule_actions = _extract_rule_actions(profile_rs)
    max_clauses = _extract_complexity_const(cond_rs, "MAX_COMPILED_CLAUSES")
    max_atoms = _extract_complexity_const(cond_rs, "MAX_COMPILED_ATOMS")

    # Fail closed on constructor collisions.
    field_ctors = [_field_ctor(f) for f in cel_fields]
    if len(set(field_ctors)) != len(field_ctors):
        raise ValueError("Duplicate PolicyCelField constructor generated")
    event_ctors = [_event_ctor(e) for e in event_types]
    if len(set(event_ctors)) != len(event_ctors):
        raise ValueError("Duplicate KnownSecurityEventType constructor generated")

    namespaces = sorted({f.split(".", 1)[0] for f in cel_fields})

    lines: list[str] = [
        "/-",
        "Copyright 2026 Google LLC",
        "",
        'Licensed under the Apache License, Version 2.0 (the "License");',
        "you may not use this file except in compliance with the License.",
        "You may obtain a copy of the License at",
        "",
        "    https://www.apache.org/licenses/LICENSE-2.0",
        "",
        "Unless required by applicable law or agreed to in writing, software",
        'distributed under the License is distributed on an "AS IS" BASIS,',
        "WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.",
        "See the License for the specific language governing permissions and",
        "limitations under the License.",
        "-/",
        "",
        "module",
        "",
        "/-!",
        "# Auto-Generated Capsem Policy Schema (`capsem-config` -> Lean 4)",
        "",
        "DO NOT EDIT BY HAND.",
        "Generated by `scripts/codegen_policy_fields.py` directly from:",
        "- `crates/capsem-config/src/lib.rs` (`SECURITY_EVENT_CEL_FIELDS`, `security_event_type_is_known`)",
        "- `crates/capsem-config/src/security_rule_profile.rs` (`SecurityRuleAction`)",
        "- `crates/capsem-config/src/condition.rs` (`MAX_COMPILED_CLAUSES`, `MAX_COMPILED_ATOMS`)",
        "",
        "Verified byte-for-byte in CI via `scripts/codegen_policy_fields.py --check`.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "namespace Capsem.LeanCabiOracle.Generated",
        "",
        f"def generatedMaxCompiledClauses : Nat := {max_clauses}",
        f"def generatedMaxCompiledAtoms : Nat := {max_atoms}",
        f"def policyCelFieldCount : Nat := {len(cel_fields)}",
        f"def knownSecurityEventTypeCount : Nat := {len(event_types)}",
        f"def generatedSecurityRuleActionCount : Nat := {len(rule_actions)}",
        "",
        "/-- Top-level policy field namespaces extracted from `SECURITY_EVENT_CEL_FIELDS`. -/",
        "inductive PolicyFieldNamespace where",
    ]
    for ns in namespaces:
        lines.append(f"  | {ns}")
    lines += [
        "  deriving Repr, DecidableEq, BEq",
        "",
        "/-- Exhaustive enum of Capsem's `SECURITY_EVENT_CEL_FIELDS` contract. -/",
        "inductive PolicyCelField where",
    ]
    for ctor in field_ctors:
        lines.append(f"  | {ctor}")
    lines += [
        "  deriving Repr, DecidableEq, BEq",
        "",
        "namespace PolicyCelField",
        "",
        "def asStr : PolicyCelField → String",
    ]
    for f, ctor in zip(cel_fields, field_ctors):
        lines.append(f'  | .{ctor} => "{f}"')
    lines += [
        "",
        "def fromStr? : String → Option PolicyCelField",
    ]
    for f, ctor in zip(cel_fields, field_ctors):
        lines.append(f'  | "{f}" => some .{ctor}')
    lines += [
        "  | _ => none",
        "",
        "def toTag : PolicyCelField → UInt16",
    ]
    for idx, ctor in enumerate(field_ctors):
        lines.append(f"  | .{ctor} => {idx}")
    lines += [
        "",
        "def ofTag? : UInt16 → Option PolicyCelField",
    ]
    for idx, ctor in enumerate(field_ctors):
        lines.append(f"  | {idx} => some .{ctor}")
    lines += [
        "  | _ => none",
        "",
        "def namespaceOf : PolicyCelField → PolicyFieldNamespace",
    ]
    for f, ctor in zip(cel_fields, field_ctors):
        ns = f.split(".", 1)[0]
        lines.append(f"  | .{ctor} => .{ns}")
    lines += [
        "",
        "def isValidityField : PolicyCelField → Bool",
    ]
    for f, ctor in zip(cel_fields, field_ctors):
        is_val = "true" if f.endswith(".valid") else "false"
        lines.append(f"  | .{ctor} => {is_val}")
    lines += [
        "",
        "def all : List PolicyCelField := [",
    ]
    for idx, ctor in enumerate(field_ctors):
        comma = "," if idx + 1 < len(field_ctors) else ""
        lines.append(f"  .{ctor}{comma}")
    lines += [
        "]",
        "",
        "end PolicyCelField",
        "",
        "def isKnownPolicyCelField (s : String) : Bool :=",
        "  (PolicyCelField.fromStr? s).isSome",
        "",
        "def policyCelFieldTagOrInvalid (s : String) : UInt16 :=",
        "  match PolicyCelField.fromStr? s with",
        "  | some f => f.toTag",
        "  | none => 65535",
        "",
        "/-- Exhaustive enum of `security_event_type_is_known` in `capsem-config/src/lib.rs`. -/",
        "inductive KnownSecurityEventType where",
    ]
    for ctor in event_ctors:
        lines.append(f"  | {ctor}")
    lines += [
        "  deriving Repr, DecidableEq, BEq",
        "",
        "namespace KnownSecurityEventType",
        "",
        "def asStr : KnownSecurityEventType → String",
    ]
    for ev, ctor in zip(event_types, event_ctors):
        lines.append(f'  | .{ctor} => "{ev}"')
    lines += [
        "",
        "def fromStr? : String → Option KnownSecurityEventType",
    ]
    for ev, ctor in zip(event_types, event_ctors):
        lines.append(f'  | "{ev}" => some .{ctor}')
    lines += [
        "  | _ => none",
        "",
        "def toTag : KnownSecurityEventType → UInt8",
    ]
    for idx, ctor in enumerate(event_ctors):
        lines.append(f"  | .{ctor} => {idx}")
    lines += [
        "",
        "def ofTag? : UInt8 → Option KnownSecurityEventType",
    ]
    for idx, ctor in enumerate(event_ctors):
        lines.append(f"  | {idx} => some .{ctor}")
    lines += [
        "  | _ => none",
        "",
        "def all : List KnownSecurityEventType := [",
    ]
    for idx, ctor in enumerate(event_ctors):
        comma = "," if idx + 1 < len(event_ctors) else ""
        lines.append(f"  .{ctor}{comma}")
    lines += [
        "]",
        "",
        "end KnownSecurityEventType",
        "",
        "def isKnownSecurityEventType (s : String) : Bool :=",
        "  (KnownSecurityEventType.fromStr? s).isSome",
        "",
        "/-- Exhaustive enum of `SecurityRuleAction` in `capsem-config/src/security_rule_profile.rs`. -/",
        "inductive GeneratedSecurityRuleAction where",
    ]
    for v_name, _ in rule_actions:
        lines.append(f"  | {_lower_first(v_name)}")
    lines += [
        "  deriving Repr, DecidableEq, BEq",
        "",
        "namespace GeneratedSecurityRuleAction",
        "",
        "def asStr : GeneratedSecurityRuleAction → String",
    ]
    for v_name, s_val in rule_actions:
        lines.append(f'  | .{_lower_first(v_name)} => "{s_val}"')
    lines += [
        "",
        "def fromStr? : String → Option GeneratedSecurityRuleAction",
    ]
    for v_name, s_val in rule_actions:
        lines.append(f'  | "{s_val}" => some .{_lower_first(v_name)}')
    lines += [
        "  | _ => none",
        "",
        "def toTag : GeneratedSecurityRuleAction → UInt8",
    ]
    for idx, (v_name, _) in enumerate(rule_actions):
        lines.append(f"  | .{_lower_first(v_name)} => {idx}")
    lines += [
        "",
        "def ofTag? : UInt8 → Option GeneratedSecurityRuleAction",
    ]
    for idx, (v_name, _) in enumerate(rule_actions):
        lines.append(f"  | {idx} => some .{_lower_first(v_name)}")
    lines += [
        "  | _ => none",
        "",
        "def all : List GeneratedSecurityRuleAction := [",
    ]
    for idx, (v_name, _) in enumerate(rule_actions):
        comma = "," if idx + 1 < len(rule_actions) else ""
        lines.append(f"  .{_lower_first(v_name)}{comma}")
    lines += [
        "]",
        "",
        "end GeneratedSecurityRuleAction",
        "",
        "end Capsem.LeanCabiOracle.Generated",
        "",
    ]
    stats = {
        "fields": len(cel_fields),
        "events": len(event_types),
        "actions": len(rule_actions),
        "namespaces": len(namespaces),
        "max_clauses": max_clauses,
        "max_atoms": max_atoms,
    }
    return "\n".join(lines), stats


def _discover_capsem_root(script_path: pathlib.Path) -> pathlib.Path:
    pilot_root = script_path.resolve().parent.parent
    candidates = [
        pilot_root.parent.parent.parent / "capsem",
        pilot_root.parent.parent.parent.parent / "capsem",
        pilot_root.parent.parent.parent.parent.parent / "capsem",
        pathlib.Path.home() / "capsem",
    ]
    for cand in candidates:
        if (cand / "crates" / "capsem-config" / "src" / "lib.rs").is_file():
            return cand.resolve()
    raise FileNotFoundError(
        "Could not locate Capsem repository; pass --capsem-root /path/to/capsem"
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate and zero-drift-check Capsem policy fields in Lean 4."
    )
    parser.add_argument(
        "--capsem-root",
        type=pathlib.Path,
        default=None,
        help="Path to Capsem checkout (auto-discovered if omitted).",
    )
    parser.add_argument(
        "--output",
        type=pathlib.Path,
        default=None,
        help="Output Lean file path (defaults to LeanCabiOracle/Generated/PolicyFields.lean).",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="Verify byte-for-byte zero drift against existing generated Lean file.",
    )
    mode.add_argument(
        "--update",
        action="store_true",
        help="Write/update the generated Lean file on disk.",
    )
    args = parser.parse_args(argv)

    script_path = pathlib.Path(__file__).resolve()
    pilot_root = script_path.parent.parent
    capsem_root = (
        args.capsem_root.resolve()
        if args.capsem_root is not None
        else _discover_capsem_root(script_path)
    )
    output_path = (
        args.output.resolve()
        if args.output is not None
        else (pilot_root / "LeanCabiOracle" / "Generated" / "PolicyFields.lean")
    )

    generated, stats = generate_lean(capsem_root)
    gen_sha = hashlib.sha256(generated.encode("utf-8")).hexdigest()

    if args.check:
        if not output_path.is_file():
            print(
                f"DRIFT: generated file does not exist at {output_path}",
                file=sys.stderr,
            )
            return 2
        existing = output_path.read_text(encoding="utf-8")
        if existing != generated:
            diff = "".join(
                difflib.unified_diff(
                    existing.splitlines(keepends=True),
                    generated.splitlines(keepends=True),
                    fromfile=str(output_path),
                    tofile="<regenerated-from-capsem-config>",
                    n=2,
                )
            )
            print("DRIFT DETECTED: capsem-config policy schema diverged from Lean 4:", file=sys.stderr)
            print(diff[:4000], file=sys.stderr)
            return 2
        print(
            f"ZERO DRIFT OK: {output_path.name} matches capsem-config byte-for-byte "
            f"(sha256={gen_sha[:16]}, fields={stats['fields']}, events={stats['events']}, "
            f"actions={stats['actions']}, namespaces={stats['namespaces']})"
        )
        return 0

    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(generated, encoding="utf-8")
    print(
        f"GENERATED: {output_path} (sha256={gen_sha[:16]}, bytes={len(generated.encode('utf-8'))}, "
        f"fields={stats['fields']}, events={stats['events']}, actions={stats['actions']})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
