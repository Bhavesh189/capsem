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

"""Shared Mechanical TCB & Proof Hygiene Auditor for Verus/Kani pilots & probes.

Provides a single fail-closed Rust comment/literal lexer and parameterized audit
checks across all verified-agent-sandboxes pilots and probes:
  - `pilots/capsem-ledger`
  - `pilots/capsem-network-switch`
  - `pilots/credential-broker-grants`
  - `pilots/rule-emission-functional-core`
  - `pilots/virtiofs-budgets`
  - `pilots/virtiofs-contained-fsmonitor`
  - `probes/verus-kani-shootout`
"""

from __future__ import annotations

from dataclasses import dataclass
import pathlib
import re
import sys

try:
    import tomllib
except ModuleNotFoundError:  # pragma: no cover
    import tomli as tomllib  # type: ignore[no-redef]


REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


class RustLexError(ValueError):
    """Raised when Rust source contains an unterminated comment or literal."""

    def __init__(self, lineno: int, message: str) -> None:
        self.lineno = lineno
        self.message = message
        super().__init__(f"line {lineno}: {message}")


def _is_ident_start(ch: str) -> bool:
    return ch == "_" or ch.isalpha()


def _is_ident_continue(ch: str) -> bool:
    return ch == "_" or ch.isalnum()


_HEX_DIGITS = frozenset("0123456789abcdefABCDEF")
_SIMPLE_CHAR_ESCAPES = frozenset(("n", "r", "t", "\\", "0", "'", '"'))


def _scan_escaped_char_literal(
    text: str,
    start_after_backslash: int,
    start_line: int,
    kind: str,
) -> int:
    """Scan past the escape body and closing `'` of `'\\...'` or `b'\\...'`."""
    n = len(text)
    i = start_after_backslash
    if i >= n:
        raise RustLexError(start_line, f"unterminated {kind} literal")
    esc = text[i]
    if esc in _SIMPLE_CHAR_ESCAPES:
        end_quote = i + 1
    elif esc == "x":
        if (
            i + 2 >= n
            or text[i + 1] not in _HEX_DIGITS
            or text[i + 2] not in _HEX_DIGITS
        ):
            raise RustLexError(start_line, f"unterminated {kind} literal")
        end_quote = i + 3
    elif kind == "char" and esc == "u" and i + 1 < n and text[i + 1] == "{":
        j = i + 2
        hex_count = 0
        while j < n and (text[j] in _HEX_DIGITS or text[j] == "_"):
            if text[j] in _HEX_DIGITS:
                hex_count += 1
            j += 1
        if hex_count == 0 or j >= n or text[j] != "}":
            raise RustLexError(start_line, f"unterminated {kind} literal")
        end_quote = j + 1
    else:
        raise RustLexError(start_line, f"unterminated {kind} literal")

    if end_quote >= n or text[end_quote] != "'":
        raise RustLexError(start_line, f"unterminated {kind} literal")
    return end_quote + 1


def strip_rust_comments(text: str) -> str:
    """Strip Rust `//` and nested `/* ... */` comments while preserving newlines.

    Recognizes normal (`"..."`), byte (`b"..."`), C (`c"..."`), and raw
    (`r#"..."#`, `br#"..."#`, `cr#"..."#`) string literals, byte/char literals
    (`b'...'`, `'...'`), and lifetimes/labels (`'a`, `'_`, `'r#ident`) so that
    `//` or `/*` inside literals cannot truncate or hide subsequent code.
    Fails closed by raising `RustLexError` on unterminated comments or literals.
    """
    out: list[str] = []
    i = 0
    n = len(text)
    lineno = 1

    while i < n:
        ch = text[i]

        # Line comment (`//`, `///`, `//!`).
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            out.append(" ")
            i += 2
            while i < n and text[i] != "\n":
                i += 1
            continue

        # Nested block comment (`/* ... */`).
        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            start_line = lineno
            depth = 1
            i += 2
            out.append(" ")
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "*":
                    depth += 1
                    i += 2
                elif text[i] == "*" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                        lineno += 1
                    i += 1
            if depth > 0:
                raise RustLexError(start_line, "unterminated block comment")
            out.append(" ")
            continue

        prev_is_ident = i > 0 and _is_ident_continue(text[i - 1])

        # Raw string literal: r"...", r#"..."#, br#"..."#, cr#"..."#.
        if not prev_is_ident and (
            ch == "r"
            or (ch in ("b", "c") and i + 1 < n and text[i + 1] == "r")
        ):
            prefix_len = 1 if ch == "r" else 2
            j = i + prefix_len
            while j < n and text[j] == "#":
                j += 1
            if j < n and text[j] == '"':
                hashes = j - (i + prefix_len)
                start_line = lineno
                closing = '"' + ("#" * hashes)
                end = text.find(closing, j + 1)
                if end == -1:
                    raise RustLexError(start_line, "unterminated raw string literal")
                end_pos = end + len(closing)
                chunk = text[i:end_pos]
                out.append(chunk)
                lineno += chunk.count("\n")
                i = end_pos
                continue

        # Normal, byte, or C string literal: "...", b"...", c"...".
        if ch == '"' or (
            not prev_is_ident and ch in ("b", "c") and i + 1 < n and text[i + 1] == '"'
        ):
            start_line = lineno
            if ch != '"':
                out.append(ch)
                i += 1
            out.append('"')
            i += 1
            closed = False
            while i < n:
                c = text[i]
                if c == "\\":
                    if i + 1 >= n:
                        raise RustLexError(start_line, "unterminated string literal")
                    out.append(text[i : i + 2])
                    if text[i + 1] == "\n":
                        lineno += 1
                    i += 2
                elif c == '"':
                    out.append('"')
                    i += 1
                    closed = True
                    break
                else:
                    out.append(c)
                    if c == "\n":
                        lineno += 1
                    i += 1
            if not closed:
                raise RustLexError(start_line, "unterminated string literal")
            continue

        # Byte character literal: b'a', b'\'', b'\x7f'.
        if not prev_is_ident and ch == "b" and i + 1 < n and text[i + 1] == "'":
            start_line = lineno
            if i + 2 >= n:
                raise RustLexError(start_line, "unterminated byte literal")
            if text[i + 2] == "\\":
                end_pos = _scan_escaped_char_literal(text, i + 3, start_line, "byte")
                out.append(text[i:end_pos])
                i = end_pos
            elif (
                text[i + 2] not in ("'", "\n", "\r")
                and i + 3 < n
                and text[i + 3] == "'"
            ):
                out.append(text[i : i + 4])
                i += 4
            else:
                raise RustLexError(start_line, "unterminated byte literal")
            continue

        # Character literal ('a', '\'', '\u{...}') vs lifetime/label ('a, '_, 'r#ident).
        if ch == "'":
            start_line = lineno
            if i + 1 < n and text[i + 1] == "\\":
                end_pos = _scan_escaped_char_literal(text, i + 2, start_line, "char")
                out.append(text[i:end_pos])
                i = end_pos
            elif (
                i + 2 < n
                and text[i + 1] not in ("'", "\\", "\n", "\r")
                and text[i + 2] == "'"
            ):
                out.append(text[i : i + 3])
                i += 3
            elif (
                text[i + 1 : i + 3] == "r#"
                and i + 3 < n
                and _is_ident_start(text[i + 3])
            ):
                j = i + 4
                while j < n and _is_ident_continue(text[j]):
                    j += 1
                out.append(text[i:j])
                i = j
            elif i + 1 < n and _is_ident_start(text[i + 1]):
                j = i + 2
                while j < n and _is_ident_continue(text[j]):
                    j += 1
                out.append(text[i:j])
                i = j
            else:
                raise RustLexError(start_line, "unterminated char literal")
            continue

        out.append(ch)
        if ch == "\n":
            lineno += 1
        i += 1

    return "".join(out)


FORBIDDEN_VERUS: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"\bassume\s*\("), "assume("),
    (re.compile(r"\badmit\s*\("), "admit("),
    (re.compile(r"external_body"), "external_body"),
    (re.compile(r"external_fn_specification"), "external_fn_specification"),
    (re.compile(r"verifier\s*::\s*external"), "verifier::external"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"\b(todo|unimplemented)\s*!\s*\("), "todo!/unimplemented!"),
]

FORBIDDEN_TCB: list[tuple[re.Pattern[str], str]] = [
    (re.compile(r"\bassume\s*\("), "assume("),
    (re.compile(r"\badmit\s*\("), "admit("),
    (re.compile(r"external_fn_specification"), "external_fn_specification"),
    (re.compile(r"verifier\s*::\s*external\b"), "verifier::external"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"\btodo\s*!\s*\("), "todo!"),
]

EXTERNAL_BODY_ATTR_RE = re.compile(r"#\s*\[\s*verifier\s*::\s*external_body\s*\]")
KANI_ASSUME_RE = re.compile(r"\bkani\s*::\s*assume\b|\bassume\s*\(")
UNSAFE_RE = re.compile(r"\bunsafe\b")
TODO_UNIMPL_RE = re.compile(r"\b(todo|unimplemented)\s*!\s*\(")


@dataclass(frozen=True)
class PilotAuditConfig:
    """Per-pilot/probe audit rules for the shared TCB & proof hygiene auditor."""

    name: str
    root_subdir: str = "pilots"
    verus_dir: str = "verus"
    extra_verus_dirs: tuple[str, ...] = ()
    required_verus_files: tuple[str, ...] = ()
    tcb_file: str | None = None
    tcb_max_loc: int | None = None
    zero_dep_manifest: str | None = None
    kani_file: str | None = None
    allowed_kani_assume_re: re.Pattern[str] | None = None


PILOT_CONFIGS: dict[str, PilotAuditConfig] = {
    "capsem-ledger": PilotAuditConfig(
        name="capsem-ledger",
        verus_dir="verus",
        kani_file="kani-harnesses/src/lib.rs",
        allowed_kani_assume_re=re.compile(
            r"^\s*kani::assume\((len\s*<=\s*16|glen\s*<=\s*34|"
            r"gen\s*!=\s*\[0u8;\s*16\]|client_id\s*!=\s*0)\);\s*$"
        ),
    ),
    "capsem-network-switch": PilotAuditConfig(
        name="capsem-network-switch",
        verus_dir="verus",
        required_verus_files=(
            "main.rs",
            "spec.rs",
            "switch_model.rs",
            "router_control.rs",
        ),
        kani_file="kani-harnesses/src/lib.rs",
        allowed_kani_assume_re=re.compile(
            r"^\s*kani::assume\((len\s*<=\s*40|len\s*>=\s*14\s*&&\s*len\s*<=\s*34|"
            r"elapsed_ms\s*<\s*2000|limit\s*>=\s*1\s*&&\s*limit\s*<=\s*2|gen\s*<=\s*4)\);\s*$"
        ),
    ),
    "credential-broker-grants": PilotAuditConfig(
        name="credential-broker-grants",
        verus_dir="verus",
        required_verus_files=(
            "main.rs",
            "spec.rs",
            "grant_authority.rs",
            "security_admission.rs",
            "broker_injection.rs",
            "query_redaction_b3.rs",
        ),
        tcb_file="crypto_tcb.rs",
        tcb_max_loc=80,
    ),
    "rule-emission-functional-core": PilotAuditConfig(
        name="rule-emission-functional-core",
        verus_dir="crates/rule-emission-contracts/src",
        required_verus_files=("lib.rs",),
        zero_dep_manifest="crates/rule-emission-contracts/Cargo.toml",
        kani_file="kani-harnesses/src/lib.rs",
        allowed_kani_assume_re=re.compile(
            r"^\s*kani::assume\((matched_rule_count\s*<=\s*8|"
            r"matched_rule_count\s*>=\s*1|matched_rule_count\s*==\s*0)\);\s*$"
        ),
    ),
    "virtiofs-budgets": PilotAuditConfig(
        name="virtiofs-budgets",
        verus_dir="verus",
        required_verus_files=(
            "main.rs",
            "spec.rs",
            "space_gate.rs",
            "dir_listing.rs",
            "inode_table.rs",
        ),
        kani_file="kani-harnesses/src/lib.rs",
    ),
    "virtiofs-contained-fsmonitor": PilotAuditConfig(
        name="virtiofs-contained-fsmonitor",
        verus_dir="verus",
        required_verus_files=(
            "main.rs",
            "spec.rs",
            "contained_ops.rs",
            "overlay_session.rs",
            "fuse_b4.rs",
            "fs_monitor_core.rs",
            "statfs_noninterference.rs",
        ),
        tcb_file="syscall_tcb.rs",
        tcb_max_loc=80,
    ),
    "verus-kani-shootout": PilotAuditConfig(
        name="verus-kani-shootout",
        root_subdir="probes",
        verus_dir="verus-contained",
        extra_verus_dirs=("credential-broker/verus-probe",),
        required_verus_files=(
            "verus-contained/contained_proof.rs",
            "credential-broker/verus-probe/credential_broker_verus.rs",
        ),
        tcb_file="syscall_tcb.rs",
        tcb_max_loc=80,
    ),
}


def _scan_forbidden(
    stripped: str,
    patterns: list[tuple[re.Pattern[str], str]],
) -> list[tuple[int, str]]:
    seen: set[tuple[int, str]] = set()
    hits: list[tuple[int, str]] = []
    for pat, label in patterns:
        for match in pat.finditer(stripped):
            lineno = stripped.count("\n", 0, match.start()) + 1
            key = (lineno, label)
            if key not in seen:
                seen.add(key)
                hits.append(key)
    return sorted(hits)


def audit_pilot(
    root: pathlib.Path,
    config: PilotAuditConfig | str = "capsem-ledger",
) -> tuple[list[str], list[str]]:
    """Audit a pilot root directory and return `(violations, ok_messages)`."""
    if isinstance(config, str):
        if config not in PILOT_CONFIGS:
            raise ValueError(f"unknown pilot config: {config}")
        cfg = PILOT_CONFIGS[config]
    else:
        cfg = config

    violations: list[str] = []
    ok_messages: list[str] = []

    if cfg.zero_dep_manifest is not None:
        manifest = root / cfg.zero_dep_manifest
        if not manifest.is_file():
            violations.append(f"missing Cargo manifest: {cfg.zero_dep_manifest}")
        else:
            try:
                data = tomllib.loads(manifest.read_text(encoding="utf-8"))
            except tomllib.TOMLDecodeError as exc:
                violations.append(f"{cfg.zero_dep_manifest}: invalid TOML: {exc}")
            else:
                deps = data.get("dependencies", {})
                if not isinstance(deps, dict) or deps:
                    got = list(deps) if isinstance(deps, dict) else repr(deps)
                    violations.append(
                        f"{cfg.zero_dep_manifest}: expected empty [dependencies], got {got}"
                    )

    verus_dir = root / cfg.verus_dir

    if cfg.tcb_file is not None:
        tcb_path = verus_dir / cfg.tcb_file
        tcb_rel = f"{cfg.verus_dir}/{cfg.tcb_file}"
        if not tcb_path.is_file():
            violations.append(f"missing TCB file {tcb_rel}")
        else:
            tcb_raw = tcb_path.read_text(encoding="utf-8")
            tcb_loc = len(tcb_raw.splitlines())
            if cfg.tcb_max_loc is not None and tcb_loc > cfg.tcb_max_loc:
                violations.append(
                    f"{tcb_rel} is {tcb_loc} LoC (limit <= {cfg.tcb_max_loc} LoC)"
                )
            try:
                stripped_tcb = strip_rust_comments(tcb_raw)
            except RustLexError as exc:
                violations.append(f"{tcb_rel}:{exc.lineno}: {exc.message}")
            else:
                for lineno, label in _scan_forbidden(stripped_tcb, FORBIDDEN_TCB):
                    violations.append(f"{tcb_rel}:{lineno}: forbidden `{label}`")
                ext_count = len(EXTERNAL_BODY_ATTR_RE.findall(stripped_tcb))
                limit_str = f" (<= {cfg.tcb_max_loc} limit)" if cfg.tcb_max_loc is not None else ""
                ok_messages.append(
                    f"OK: {tcb_rel} = {tcb_loc} LoC{limit_str}, "
                    f"{ext_count} audited #[verifier::external_body] contracts"
                )

    tcb_root_rel = f"{cfg.verus_dir}/{cfg.tcb_file}" if cfg.tcb_file is not None else None
    all_verus_dirs = (cfg.verus_dir, *cfg.extra_verus_dirs)
    seen_verus_files: set[pathlib.Path] = set()
    all_verus_files: list[pathlib.Path] = []
    for vdir_rel in all_verus_dirs:
        vdir = root / vdir_rel
        if vdir.is_dir():
            for p in sorted(vdir.rglob("*.rs")):
                if p.is_file() and p not in seen_verus_files:
                    seen_verus_files.add(p)
                    all_verus_files.append(p)
    all_verus_files.sort(key=lambda p: p.relative_to(root).as_posix())
    untrusted_files = [
        p
        for p in all_verus_files
        if tcb_root_rel is None or p.relative_to(root).as_posix() != tcb_root_rel
    ]
    found_root_rels = {p.relative_to(root).as_posix() for p in untrusted_files}
    for req in cfg.required_verus_files:
        req_root_rel = req if cfg.extra_verus_dirs else f"{cfg.verus_dir}/{req}"
        if req_root_rel not in found_root_rels:
            violations.append(f"missing expected Verus module: {req_root_rel}")

    loc_summary: list[str] = []
    total_verus = 0
    if not untrusted_files:
        dirs_label = ", ".join(f"{d}/" for d in all_verus_dirs)
        violations.append(f"missing Verus .rs modules under {dirs_label}")
    else:
        for fpath in untrusted_files:
            root_rel = fpath.relative_to(root).as_posix()
            summary_rel = (
                root_rel
                if cfg.extra_verus_dirs
                else fpath.relative_to(verus_dir).as_posix()
            )
            raw_text = fpath.read_text(encoding="utf-8")
            line_count = len(raw_text.splitlines())
            total_verus += line_count
            loc_summary.append(f"{summary_rel}={line_count}")
            try:
                stripped = strip_rust_comments(raw_text)
            except RustLexError as exc:
                violations.append(f"{root_rel}:{exc.lineno}: {exc.message}")
                continue
            for lineno, label in _scan_forbidden(stripped, FORBIDDEN_VERUS):
                violations.append(f"{root_rel}:{lineno}: forbidden `{label}`")

    if cfg.kani_file is not None:
        kani_entry = root / cfg.kani_file
        if not kani_entry.is_file():
            violations.append(f"missing {cfg.kani_file}")
        else:
            kani_files = sorted(
                p for p in kani_entry.parent.rglob("*.rs") if p.is_file()
            )
            kani_line_count = 0
            kani_assume_count = 0
            kani_lex_failed = False
            for kpath in kani_files:
                krel = kpath.relative_to(root).as_posix()
                kani_text = kpath.read_text(encoding="utf-8")
                kani_line_count += len(kani_text.splitlines())
                try:
                    stripped_kani = strip_rust_comments(kani_text)
                except RustLexError as exc:
                    kani_lex_failed = True
                    violations.append(f"{krel}:{exc.lineno}: {exc.message}")
                    continue
                stripped_lines = stripped_kani.split("\n")
                unsafe_lines: set[int] = set()
                for match in UNSAFE_RE.finditer(stripped_kani):
                    lineno = stripped_kani.count("\n", 0, match.start()) + 1
                    if lineno not in unsafe_lines:
                        unsafe_lines.add(lineno)
                        violations.append(f"{krel}:{lineno}: forbidden `unsafe`")
                todo_lines: set[int] = set()
                for match in TODO_UNIMPL_RE.finditer(stripped_kani):
                    lineno = stripped_kani.count("\n", 0, match.start()) + 1
                    if lineno not in todo_lines:
                        todo_lines.add(lineno)
                        violations.append(
                            f"{krel}:{lineno}: forbidden `todo!/unimplemented!`"
                        )
                for match in KANI_ASSUME_RE.finditer(stripped_kani):
                    lineno = stripped_kani.count("\n", 0, match.start()) + 1
                    code_line = stripped_lines[lineno - 1]
                    kani_assume_count += 1
                    if (
                        cfg.allowed_kani_assume_re is None
                        or not cfg.allowed_kani_assume_re.match(code_line)
                    ):
                        violations.append(
                            f"{krel}:{lineno}: unexpected kani::assume: {code_line.strip()}"
                        )
            if not kani_lex_failed:
                kani_label = (
                    cfg.kani_file
                    if len(kani_files) == 1
                    else f"{kani_entry.parent.relative_to(root).as_posix()} ({len(kani_files)} files)"
                )
                ok_messages.append(
                    f"OK: {kani_label} = {kani_line_count} LoC, 0 unsafe, "
                    f"{kani_assume_count} audited bounded-domain kani::assume calls"
                )

    if cfg.tcb_file is None:
        prefix = (
            "OK: 0-LoC Verus TCB & 0 Cargo deps — "
            if cfg.zero_dep_manifest is not None
            else "OK: 0-LoC Verus TCB — "
        )
    else:
        prefix = "OK: "
    ok_messages.append(
        f"{prefix}zero assume/admit/external_body/unsafe/unimplemented! across "
        f"{total_verus} LoC ({', '.join(loc_summary)})"
    )
    return violations, ok_messages


def _emit_audit_result(root: pathlib.Path, cfg: PilotAuditConfig) -> int:
    violations, ok_messages = audit_pilot(root, cfg)
    if violations:
        for v in violations:
            print(f"FAIL: {v}", file=sys.stderr)
        return 1
    for msg in ok_messages:
        print(msg)
    return 0


def run_pilot_wrapper(
    pilot_name: str,
    default_root: pathlib.Path,
    argv: list[str] | None = None,
) -> int:
    """CLI entrypoint used by thin per-pilot `pilots/<pilot>/scripts/audit_tcb.py` wrappers."""
    args = sys.argv[1:] if argv is None else argv
    if len(args) > 1 or (len(args) == 1 and args[0].startswith("-")):
        print("usage: audit_tcb.py [pilot-root]", file=sys.stderr)
        return 2
    if pilot_name not in PILOT_CONFIGS:
        print(f"FAIL: unknown pilot `{pilot_name}`", file=sys.stderr)
        return 2
    root = pathlib.Path(args[0]).resolve() if len(args) == 1 else default_root.resolve()
    return _emit_audit_result(root, PILOT_CONFIGS[pilot_name])


def main(argv: list[str] | None = None) -> int:
    """Shared CLI entrypoint supporting `--pilot <name> [root]`, `<pilot-root>`, and `--all`."""
    args = sys.argv[1:] if argv is None else argv
    usage = (
        "usage: audit_tcb.py --all | audit_tcb.py --pilot <name> [pilot-root] "
        "| audit_tcb.py <pilot-root>"
    )

    if not args:
        print(usage, file=sys.stderr)
        return 2

    if args == ["--all"]:
        rc = 0
        for name, cfg in PILOT_CONFIGS.items():
            pilot_root = REPO_ROOT / cfg.root_subdir / name
            print(f"=== {name} ===")
            pilot_rc = _emit_audit_result(pilot_root, cfg)
            if pilot_rc != 0:
                rc = 1
        return rc

    pilot_name: str | None = None
    positional: list[str] = []
    i = 0
    while i < len(args):
        arg = args[i]
        if arg == "--pilot":
            if i + 1 >= len(args) or pilot_name is not None:
                print(usage, file=sys.stderr)
                return 2
            pilot_name = args[i + 1]
            i += 2
        elif arg.startswith("-"):
            print(usage, file=sys.stderr)
            return 2
        else:
            positional.append(arg)
            i += 1

    if len(positional) > 1:
        print(usage, file=sys.stderr)
        return 2

    if pilot_name is None:
        if len(positional) != 1:
            print(usage, file=sys.stderr)
            return 2
        root = pathlib.Path(positional[0]).resolve()
        pilot_name = root.name
        if pilot_name not in PILOT_CONFIGS:
            known = ", ".join(sorted(PILOT_CONFIGS))
            print(
                f"unknown pilot `{pilot_name}` (known: {known}); pass --pilot <name>",
                file=sys.stderr,
            )
            return 2
    else:
        if pilot_name not in PILOT_CONFIGS:
            known = ", ".join(sorted(PILOT_CONFIGS))
            print(
                f"unknown pilot `{pilot_name}` (known: {known}); pass --pilot <name>",
                file=sys.stderr,
            )
            return 2
        cfg = PILOT_CONFIGS[pilot_name]
        root = (
            pathlib.Path(positional[0]).resolve()
            if len(positional) == 1
            else (REPO_ROOT / cfg.root_subdir / pilot_name).resolve()
        )

    return _emit_audit_result(root, PILOT_CONFIGS[pilot_name])


if __name__ == "__main__":
    raise SystemExit(main())
