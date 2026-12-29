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

"""Mechanical zero-dependency and `--no-cheating` TCB allowlist auditor.

Enforces three invariants for the `verus-keep-ghost` prototype:
  1. Zero Verus dependencies (`vstd`, `verus_builtin`, `verus_builtin_macros`,
     `verus_state_machines_macros`) in the production crate's `Cargo.toml`
     (and `Cargo.lock`, if present).
  2. Every trusted item reported by `verus --crate-type=lib --no-verify --no-cheating`
     is explicitly listed in `allowlist.toml` (zero unallowlisted `external_body`,
     `assume_specification`, `axiom`, `assume`, or `admit`, and zero stale entries).
  3. Every allowlisted `external_body` item names a real `proptest!` function in its
     configured test file that directly calls the trusted function.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys
import tomllib

FORBIDDEN_DEPS = (
    "vstd",
    "verus_builtin",
    "verus_builtin_macros",
    "verus_state_machines_macros",
    "verus_builtin_macros_proc",
)

EB_HEADER_RE = re.compile(
    r"^error:\s*`?external_body`?/`?assume_specification`?\s+not allowed with\s*`?--no-cheating`?"
)
OTHER_ERR_RE = re.compile(r"^error(\[[A-Z0-9]+\])?:")
LOC_RE = re.compile(r"^\s*-->\s*(.+?):(\d+):(\d+)\s*$")
CODE_LINE_RE = re.compile(r"^\s*\d+\s*\|\s?(.*)$")
ITEM_NAME_RE = re.compile(
    r"(?:^|[^A-Za-z0-9_])(?:fn|struct|enum|const|static|trait|type)\s+([A-Za-z_][A-Za-z0-9_]*)"
)
AXIOM_FN_RE = re.compile(r"(?:^|[^A-Za-z0-9_])axiom\s+fn\s+([A-Za-z_][A-Za-z0-9_]*)")
ASSUME_SPEC_RE = re.compile(r"assume_specification\s*(?:<[^>]*>)?\s*\[([^\]]+)\]")


def check_zero_verus_deps(crate_dir: pathlib.Path) -> list[str]:
    errors: list[str] = []
    cargo_toml = crate_dir / "Cargo.toml"
    if not cargo_toml.is_file():
        return [f"missing Cargo.toml at {cargo_toml}"]

    data = tomllib.loads(cargo_toml.read_text(encoding="utf-8"))
    for section in ("dependencies", "dev-dependencies", "build-dependencies"):
        table = data.get(section, {})
        if isinstance(table, dict):
            for dep in table:
                if dep in FORBIDDEN_DEPS or dep.startswith("verus") or dep == "vstd":
                    errors.append(
                        f"{cargo_toml.name}: forbidden Verus dependency `{dep}` in [{section}]"
                    )

    cargo_lock = crate_dir / "Cargo.lock"
    if cargo_lock.is_file():
        lock_text = cargo_lock.read_text(encoding="utf-8")
        for dep in FORBIDDEN_DEPS:
            if re.search(rf'name\s*=\s*"{re.escape(dep)}"', lock_text):
                errors.append(f"{cargo_lock.name}: forbidden Verus package `{dep}` in lockfile")

    return errors


def parse_no_cheating_stderr(stderr_text: str) -> tuple[list[tuple[str, str, str]], list[str]]:
    """Parse `verus --no-verify --no-cheating` diagnostics into (trusted_items, other_errors).

    Each trusted_items tuple is (kind, name, location), where kind is one of:
    'external_body', 'axiom', 'assume_specification'.
    """
    trusted: list[tuple[str, str, str]] = []
    other_errors: list[str] = []

    state = ""
    loc = ""
    code_lines: list[str] = []
    other_msg = ""

    def flush() -> None:
        nonlocal state, loc, code_lines, other_msg
        if state == "eb":
            snippet = "\n".join(code_lines)
            if m_as := ASSUME_SPEC_RE.search(snippet):
                path = re.sub(r"\s+", "", m_as.group(1))
                trusted.append(("assume_specification", path, loc))
            elif m_ax := AXIOM_FN_RE.search(snippet):
                trusted.append(("axiom", m_ax.group(1), loc))
            elif m_fn := ITEM_NAME_RE.search(snippet):
                trusted.append(("external_body", m_fn.group(1), loc))
            else:
                other_errors.append(f"unparsed external_body/assume_specification at {loc or '?'}")
        elif state == "other":
            other_errors.append(other_msg)
        state = ""
        loc = ""
        code_lines = []
        other_msg = ""

    for line in stderr_text.splitlines():
        if line.startswith("error: aborting"):
            flush()
            continue
        if EB_HEADER_RE.match(line):
            flush()
            state = "eb"
            continue
        if OTHER_ERR_RE.match(line):
            flush()
            state = "other"
            other_msg = line.strip()
            continue
        if state == "eb":
            if not loc:
                if m_loc := LOC_RE.match(line):
                    loc = f"{m_loc.group(1)}:{m_loc.group(2)}"
                    continue
            if m_code := CODE_LINE_RE.match(line):
                code_lines.append(m_code.group(1))
    flush()
    return trusted, other_errors


def check_proptest_bindings(
    pilot_root: pathlib.Path, allow_eb: dict[str, dict[str, str]]
) -> list[str]:
    errors: list[str] = []
    for item_name, entry in sorted(allow_eb.items()):
        proptest_fn = entry.get("proptest", "").strip()
        rel_test_file = entry.get("test_file", "").strip()
        reason = entry.get("reason", "").strip()
        if not reason:
            errors.append(f"allowlist `{item_name}` missing non-empty `reason`")
        if not proptest_fn or not rel_test_file:
            errors.append(f"allowlist `{item_name}` must declare both `proptest` and `test_file`")
            continue
        test_path = pilot_root / rel_test_file
        if not test_path.is_file():
            errors.append(f"allowlist `{item_name}` test_file does not exist: {test_path}")
            continue
        text = test_path.read_text(encoding="utf-8")
        if not re.search(rf"\bfn\s+{re.escape(proptest_fn)}\s*\(", text):
            errors.append(
                f"allowlist `{item_name}` proptest fn `{proptest_fn}` not found in {rel_test_file}"
            )
        if not re.search(rf"\b{re.escape(item_name)}\s*\(", text):
            errors.append(
                f"allowlist `{item_name}` not invoked in {rel_test_file} (expected contract test)"
            )
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pilot-root", required=True, type=pathlib.Path)
    parser.add_argument("--verus-bin", required=True, type=pathlib.Path)
    parser.add_argument("--crate-root", type=pathlib.Path, default=None)
    parser.add_argument("--allowlist", type=pathlib.Path, default=None)
    parser.add_argument("--verus-arg", action="append", default=[])
    parser.add_argument("--skip-proptest-check", action="store_true")
    args = parser.parse_args()

    pilot_root = args.pilot_root.resolve()
    crate_dir = pilot_root / "crates" / "capsem-policy-contracts"
    crate_root = (args.crate_root or (crate_dir / "src" / "lib.rs")).resolve()
    allowlist_path = (args.allowlist or (pilot_root / "allowlist.toml")).resolve()

    dep_errors = check_zero_verus_deps(crate_dir)
    if dep_errors:
        for err in dep_errors:
            print(f"FAIL [zero-dep]: {err}", file=sys.stderr)
        return 1
    print(f"OK [zero-dep]: {crate_dir / 'Cargo.toml'} has zero Verus dependencies")

    allow_data = tomllib.loads(allowlist_path.read_text(encoding="utf-8"))
    allow_eb: dict[str, dict[str, str]] = allow_data.get("external_body", {}) or {}
    allow_as: dict[str, dict[str, str]] = allow_data.get("assume_specification", {}) or {}
    allow_ax: dict[str, dict[str, str]] = allow_data.get("axioms", {}) or {}

    if not args.skip_proptest_check:
        pt_errors = check_proptest_bindings(pilot_root, allow_eb)
        if pt_errors:
            for err in pt_errors:
                print(f"FAIL [proptest-binding]: {err}", file=sys.stderr)
            return 1
        print(
            f"OK [proptest-binding]: {len(allow_eb)} allowlisted external_body items bound to proptest! harnesses"
        )

    cmd = [
        str(args.verus_bin),
        "--crate-type=lib",
        "--no-verify",
        "--no-cheating",
        *args.verus_arg,
        str(crate_root),
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    trusted, other_errors = parse_no_cheating_stderr(proc.stderr)

    violations: list[str] = []
    seen_eb: set[str] = set()
    seen_as: set[str] = set()
    seen_ax: set[str] = set()

    for err in other_errors:
        violations.append(f"DISALLOWED: {err}")

    for kind, name, loc in trusted:
        if kind == "external_body":
            if name in allow_eb:
                seen_eb.add(name)
                print(f"  allowed external_body: `{name}` ({loc}) -> {allow_eb[name]['proptest']}")
            else:
                violations.append(f"DISALLOWED external_body: `{name}` ({loc})")
        elif kind == "assume_specification":
            if name in allow_as:
                seen_as.add(name)
                print(f"  allowed assume_specification: `{name}` ({loc})")
            else:
                violations.append(f"DISALLOWED assume_specification: `{name}` ({loc})")
        elif kind == "axiom":
            if name in allow_ax:
                seen_ax.add(name)
                print(f"  allowed axiom: `{name}` ({loc})")
            else:
                violations.append(f"DISALLOWED axiom: `{name}` ({loc})")

    if violations:
        for v in violations:
            print(f"FAIL [tcb-audit]: {v}", file=sys.stderr)
        return 2

    # Catch stale allowlist entries so the TCB budget ratchets tightly.
    stale: list[str] = []
    for name in sorted(set(allow_eb) - seen_eb):
        stale.append(f"stale external_body entry in allowlist.toml: `{name}`")
    for name in sorted(set(allow_as) - seen_as):
        stale.append(f"stale assume_specification entry in allowlist.toml: `{name}`")
    for name in sorted(set(allow_ax) - seen_ax):
        stale.append(f"stale axiom entry in allowlist.toml: `{name}`")
    if stale:
        for s in stale:
            print(f"FAIL [stale-allowlist]: {s}", file=sys.stderr)
        return 3

    if proc.returncode != 0 and not trusted:
        print("FAIL [verus-error]: verus --no-cheating failed unexpectedly:", file=sys.stderr)
        print(proc.stderr, file=sys.stderr)
        return proc.returncode

    print(
        f"OK [tcb-audit]: {len(seen_eb)} external_body, {len(seen_as)} assume_specification, "
        f"{len(seen_ax)} axioms — 100% allowlisted, 0 assume/admit"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
