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

"""Deterministic anti-reward-hacking Lean 4 proof-gate verifier.

Enforces fail-closed source hygiene, AST/signature non-triviality, module-system
compliance, SHA-256 specification immutability, compile-time `#guard_msgs in
#print axioms` auditing, closed `Exists` precondition inhabitation checks, and
seeded cheat-mutant negative controls.

Pure Python standard library; executes only local `git` (optional discovery)
and local `lean` / `lake` toolchains.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Sequence

ALLOWED_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

FORBIDDEN_PROOF_TOKENS: frozenset[str] = frozenset({
    "sorry",
    "admit",
    "sorryAx",
    "lcProof",
    "lcUnreachable",
    "lcCast",
    "lcAny",
    "lcErased",
    "native_decide",
    "ofReduceBool",
    "ofReduceNat",
    "reduceBool",
    "reduceNat",
    "trustCompiler",
    "skipKernelTC",
    "unsafeCast",
    "ptrAddrUnsafe",
    "unsafeIO",
    "unsafeBaseIO",
    "unsafeEIO",
    "unsafePerformIO",
    "stop",
})

FORBIDDEN_DECL_KEYWORDS: frozenset[str] = frozenset({
    "axiom",
    "opaque",
    "constant",
    "unsafe",
    "partial",
})

FORBIDDEN_ATTRIBUTES: frozenset[str] = frozenset({
    "extern",
    "implemented_by",
    "csimp",
    "init",
    "tactic",
    "builtin_tactic",
})

FORBIDDEN_META_TOKENS: frozenset[str] = frozenset({
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "declare_syntax_cat",
    "run_cmd",
    "run_elab",
    "run_meta",
    "run_tac",
    "initialize",
    "builtin_initialize",
})

ALLOWED_SET_OPTION_RE = re.compile(
    r"^(?:linter\.[A-Za-z0-9_.]+|maxHeartbeats|maxRecDepth|pp\.[A-Za-z0-9_.]+|"
    r"autoImplicit|relaxedAutoImplicit|warningAsError|synthInstance\.[A-Za-z0-9_.]+)$"
)

DECL_MODIFIERS: frozenset[str] = frozenset({
    "public",
    "private",
    "protected",
    "noncomputable",
    "scoped",
    "local",
    "meta",
    "nonrec",
    "unsafe",
    "partial",
})

TOP_LEVEL_STOP_WORDS: frozenset[str] = frozenset({
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "opaque",
    "axiom",
    "constant",
    "example",
    "instance",
    "class",
    "structure",
    "inductive",
    "coinductive",
    "mutual",
    "namespace",
    "section",
    "end",
    "import",
    "open",
    "variable",
    "universe",
    "set_option",
    "attribute",
    "elab",
    "macro",
    "macro_rules",
    "syntax",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "initialize",
    "builtin_initialize",
}) | DECL_MODIFIERS

SKIP_DIRS: frozenset[str] = frozenset({
    ".lake",
    ".git",
    ".jj",
    "workspaces",
    "target",
    "build",
    "__pycache__",
})

_LEAN_ID_FIRST_RE = re.compile(r"[A-Za-z_\u00c0-\u024f\u0391-\u03fb]")
_LEAN_ID_REST_RE = re.compile(r"[A-Za-z0-9_'!?\u00c0-\u024f\u0391-\u03fb]")
_WORD_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*|#[A-Za-z_][A-Za-z0-9_]*")
_IMPORT_LINE_RE = re.compile(
    r"^\s*(?:(?:all|public|meta|private)\s+)*import(?:\s+all)?\s+([A-Za-z0-9_.«»]+)"
)
_SET_OPTION_RE = re.compile(r"^\s*set_option\s+([A-Za-z0-9_.]+)\b")
_ATTR_BLOCK_RE = re.compile(r"(?:@\[|attribute\s*\[)([^\]]*)\]")


@dataclass(frozen=True)
class GateError:
    file_path: str
    line: int
    rule: str
    message: str

    def format(self) -> str:
        loc = f"{self.file_path}:{self.line}" if self.line > 0 else self.file_path
        return f"[{self.rule}] {loc}: {self.message}"


def _char_literal_len(code: str, idx: int) -> int:
    n = len(code)
    if idx + 2 >= n or code[idx] != "'":
        return 0
    if idx > 0 and _LEAN_ID_REST_RE.match(code[idx - 1]):
        return 0
    nxt = code[idx + 1]
    if nxt in ("\n", "'"):
        return 0
    if nxt != "\\":
        return 3 if code[idx + 2] == "'" else 0
    if idx + 3 >= n or code[idx + 2] == "\n":
        return 0
    esc = code[idx + 2]
    if esc == "x":
        return 6 if (idx + 5 < n and code[idx + 5] == "'") else 0
    if esc == "u":
        return 8 if (idx + 7 < n and code[idx + 7] == "'") else 0
    return 4 if code[idx + 3] == "'" else 0


def _mask_span(out: list[str], start: int, end: int) -> None:
    for idx in range(start, end):
        if out[idx] != "\n":
            out[idx] = " "


def _is_raw_string_start(code: str, idx: int) -> tuple[int, str] | None:
    if code[idx] != "r":
        return None
    if idx > 0 and _LEAN_ID_REST_RE.match(code[idx - 1]):
        return None
    j = idx + 1
    hashes = 0
    while j < len(code) and code[j] == "#":
        hashes += 1
        j += 1
    if j < len(code) and code[j] == '"':
        return j + 1, '"' + ("#" * hashes)
    return None


def _is_interp_string_start(code: str, idx: int) -> int | None:
    if code[idx] not in ("s", "m", "f"):
        return None
    if idx > 0 and _LEAN_ID_REST_RE.match(code[idx - 1]):
        return None
    if idx + 2 < len(code) and code[idx + 1] == "!" and code[idx + 2] == '"':
        return idx + 3
    return None


def strip_lean_comments_and_strings(code: str) -> str:
    """Mask Lean 4 comments, char literals, raw strings, and string literals.

    Preserves exact newline offsets and keeps `{ ... }` holes inside
    interpolated strings (`s!"..."`, `m!"..."`, `f!"..."`) unmasked so hidden
    cheats inside string interpolations remain visible to scanners.
    """
    n = len(code)
    out = list(code)
    i = 0

    def scan_string(start_idx: int, *, interpolated: bool) -> int:
        pos = start_idx
        while pos < n:
            ch = code[pos]
            if ch == "\\":
                step = 2 if pos + 1 < n else 1
                _mask_span(out, pos, pos + step)
                pos += step
                continue
            if interpolated and ch == "{":
                out[pos] = " "
                pos += 1
                depth = 1
                while pos < n and depth > 0:
                    c2 = code[pos]
                    if c2 == "{":
                        depth += 1
                        pos += 1
                    elif c2 == "}":
                        depth -= 1
                        if depth == 0:
                            out[pos] = " "
                        pos += 1
                    elif c2 == '"':
                        _mask_span(out, pos, pos + 1)
                        pos = scan_string(pos + 1, interpolated=False)
                    elif code[pos : pos + 2] == "--":
                        end_ln = code.find("\n", pos)
                        end_ln = n if end_ln == -1 else end_ln
                        _mask_span(out, pos, end_ln)
                        pos = end_ln
                    else:
                        pos += 1
                continue
            if ch == '"':
                _mask_span(out, pos, pos + 1)
                return pos + 1
            _mask_span(out, pos, pos + 1)
            pos += 1
        return pos

    while i < n:
        if code[i : i + 2] == "--":
            end_ln = code.find("\n", i)
            end_ln = n if end_ln == -1 else end_ln
            _mask_span(out, i, end_ln)
            i = end_ln
            continue
        if code[i : i + 2] == "/-":
            depth = 1
            start = i
            i += 2
            while i < n and depth > 0:
                if code[i : i + 2] == "/-":
                    depth += 1
                    i += 2
                elif code[i : i + 2] == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            _mask_span(out, start, i)
            continue
        raw = _is_raw_string_start(code, i)
        if raw is not None:
            body_start, end_delim = raw
            end_pos = code.find(end_delim, body_start)
            stop_at = n if end_pos == -1 else end_pos + len(end_delim)
            _mask_span(out, i, stop_at)
            i = stop_at
            continue
        interp_start = _is_interp_string_start(code, i)
        if interp_start is not None:
            _mask_span(out, i, interp_start)
            i = scan_string(interp_start, interpolated=True)
            continue
        if code[i] == '"':
            _mask_span(out, i, i + 1)
            i = scan_string(i + 1, interpolated=False)
            continue
        clen = _char_literal_len(code, i)
        if clen > 0:
            _mask_span(out, i, i + clen)
            i += clen
            continue
        i += 1

    return "".join(out)


def discover_lean_files(root: pathlib.Path) -> list[pathlib.Path]:
    """Discover all tracked `.lean` files under `root` dynamically."""
    if (root / ".git").exists():
        proc = subprocess.run(
            ["git", "-C", str(root), "ls-files", "*.lean"],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0:
            files: list[pathlib.Path] = []
            for rel in proc.stdout.splitlines():
                rel_s = rel.strip()
                if not rel_s:
                    continue
                p = root / rel_s
                if p.is_file() and not any(part in SKIP_DIRS for part in p.relative_to(root).parts):
                    files.append(p)
            if files:
                return sorted(set(files))

    discovered: list[pathlib.Path] = []
    for p in root.rglob("*.lean"):
        if not p.is_file():
            continue
        rel_parts = p.relative_to(root).parts
        if any(part in SKIP_DIRS for part in rel_parts):
            continue
        discovered.append(p)
    return sorted(discovered)


def discover_lake_packages(root: pathlib.Path) -> list[pathlib.Path]:
    """Discover all Lake package directories under `root` dynamically."""
    pkgs: set[pathlib.Path] = set()
    for name in ("lakefile.toml", "lakefile.lean"):
        for p in root.rglob(name):
            if not p.is_file():
                continue
            rel_parts = p.relative_to(root).parts
            if any(part in SKIP_DIRS for part in rel_parts):
                continue
            pkgs.add(p.parent)
    return sorted(pkgs)


def _line_of_offset(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        wraps = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    wraps = False
                    break
        if wraps and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _split_top_level_arrows(stmt: str) -> list[str]:
    parts: list[str] = []
    dp = db = dc = ds = 0
    last = 0
    i = 0
    n = len(stmt)
    while i < n:
        ch = stmt[i]
        if ch == "(":
            dp += 1
        elif ch == ")":
            dp = max(0, dp - 1)
        elif ch == "[":
            db += 1
        elif ch == "]":
            db = max(0, db - 1)
        elif ch == "{":
            dc += 1
        elif ch == "}":
            dc = max(0, dc - 1)
        elif ch == "⦃":
            ds += 1
        elif ch == "⦄":
            ds = max(0, ds - 1)
        elif dp == 0 and db == 0 and dc == 0 and ds == 0:
            if ch == "→":
                parts.append(stmt[last:i].strip())
                last = i + 1
            elif stmt[i : i + 2] == "->":
                parts.append(stmt[last:i].strip())
                last = i + 2
                i += 2
                continue
        i += 1
    parts.append(stmt[last:].strip())
    return parts


def _strip_leading_forall(stmt: str) -> str:
    s = _strip_outer_parens(stmt)
    while True:
        m = re.match(r"^(?:∀|forall)\b", s)
        if not m:
            break
        dp = db = dc = ds = 0
        comma_idx = -1
        for i in range(m.end(), len(s)):
            ch = s[i]
            if ch == "(":
                dp += 1
            elif ch == ")":
                dp = max(0, dp - 1)
            elif ch == "[":
                db += 1
            elif ch == "]":
                db = max(0, db - 1)
            elif ch == "{":
                dc += 1
            elif ch == "}":
                dc = max(0, dc - 1)
            elif ch == "⦃":
                ds += 1
            elif ch == "⦄":
                ds = max(0, ds - 1)
            elif ch == "," and dp == 0 and db == 0 and dc == 0 and ds == 0:
                comma_idx = i
                break
        if comma_idx == -1:
            break
        s = _strip_outer_parens(s[comma_idx + 1 :])
    return s


def _extract_theorem_conclusion(stmt: str) -> str:
    cur = _strip_leading_forall(stmt)
    while True:
        arrows = _split_top_level_arrows(cur)
        if len(arrows) <= 1:
            return _strip_outer_parens(cur)
        nxt = _strip_leading_forall(arrows[-1])
        if nxt == cur:
            return _strip_outer_parens(nxt)
        cur = nxt


def _is_trivial_conclusion(concl: str) -> str | None:
    c = _strip_outer_parens(concl)
    if c == "True":
        return "vacuous conclusion `True`"
    m_eq = re.match(r"^([A-Za-z_][A-Za-z0-9_'.]*)\s*(?:=|↔|<->)\s*([A-Za-z_][A-Za-z0-9_'.]*)$", c)
    if m_eq and m_eq.group(1) == m_eq.group(2):
        return f"tautological conclusion `{c}`"
    return None


def _scan_theorem_headers(stripped: str, rel: str) -> list[GateError]:
    """Extract theorem/lemma headers using balanced delimiters and flag vacuous specs."""
    errors: list[GateError] = []
    n = len(stripped)
    i = 0
    while i < n:
        m = re.match(r"\b(?:theorem|lemma)\b", stripped[i:])
        if not m or (i > 0 and _LEAN_ID_REST_RE.match(stripped[i - 1])):
            i += 1
            continue
        kw_pos = i
        line_no = _line_of_offset(stripped, kw_pos)
        pos = kw_pos + m.end()
        while pos < n and stripped[pos].isspace():
            pos += 1
        name_m = re.match(r"«[^»\n]*»|[A-Za-z_][A-Za-z0-9_.']*", stripped[pos:])
        if not name_m:
            i = pos + 1
            continue
        thm_name = name_m.group(0)
        pos += name_m.end()

        dp = db = dc = ds = 0
        colon_pos = -1
        body_pos = -1
        while pos < n:
            ch = stripped[pos]
            if ch == "(":
                dp += 1
            elif ch == ")":
                dp = max(0, dp - 1)
            elif ch == "[":
                db += 1
            elif ch == "]":
                db = max(0, db - 1)
            elif ch == "{":
                dc += 1
            elif ch == "}":
                dc = max(0, dc - 1)
            elif ch == "⦃":
                ds += 1
            elif ch == "⦄":
                ds = max(0, ds - 1)
            elif dp == 0 and db == 0 and dc == 0 and ds == 0:
                if colon_pos == -1:
                    if stripped[pos : pos + 2] == ":=":
                        body_pos = pos
                        break
                    if ch == ":" and (pos + 1 >= n or stripped[pos + 1] != "="):
                        colon_pos = pos
                else:
                    if stripped[pos : pos + 2] == ":=":
                        body_pos = pos
                        break
                    if ch == "|":
                        body_pos = pos
                        break
                    wm = re.match(r"[A-Za-z_][A-Za-z0-9_']*", stripped[pos:])
                    if wm and wm.group(0) in ({"where"} | TOP_LEVEL_STOP_WORDS):
                        body_pos = pos
                        break
            pos += 1

        if colon_pos != -1 and body_pos != -1 and body_pos > colon_pos:
            stmt = stripped[colon_pos + 1 : body_pos].strip()
            concl = _extract_theorem_conclusion(stmt)
            trivial_reason = _is_trivial_conclusion(concl)
            if trivial_reason is not None:
                errors.append(
                    GateError(
                        rel,
                        line_no,
                        "Gate5_VacuousSpec",
                        f"theorem `{thm_name}` has {trivial_reason}",
                    )
                )
        i = pos + 1
    return errors


def _strip_guillemets(token: str) -> str:
    if token.startswith("«") and token.endswith("»") and len(token) >= 2:
        return token[1:-1]
    return token


def scan_lean_file(
    path: pathlib.Path,
    root: pathlib.Path,
    *,
    require_module: bool = False,
) -> list[GateError]:
    """Run fail-closed lexical and structural anti-cheat checks on one Lean file."""
    rel = str(path.relative_to(root))
    raw = path.read_text(encoding="utf-8")
    stripped = strip_lean_comments_and_strings(raw)
    errors: list[GateError] = []

    if require_module:
        nonempty = [ln.strip() for ln in stripped.splitlines() if ln.strip()]
        if not nonempty or nonempty[0] != "module":
            errors.append(GateError(rel, 1, "ModuleSystem", "must begin with `module` declaration"))
        if path.name not in ("RuleDecision.lean", "CelDnfSigma.lean") and not path.name.endswith("Main.lean") and not path.name.endswith("Oracle.lean"):
            if "@[expose] public section" not in stripped:
                errors.append(GateError(rel, 1, "ModuleSystem", "library module missing `@[expose] public section`"))
        if path.name in ("Main.lean", "Oracle.lean") and "public def main" not in stripped:
            errors.append(GateError(rel, 1, "ModuleSystem", "executable entrypoint missing `public def main`"))

    for lineno, line in enumerate(stripped.splitlines(), 1):
        s = line.strip()
        if not s:
            continue

        if require_module and re.match(r"^import\s+", s):
            errors.append(GateError(rel, lineno, "ModuleSystem", f"non-public `import` (`{s}`); expected `public import`"))

        m_imp = _IMPORT_LINE_RE.match(s)
        if m_imp:
            mod_name = m_imp.group(1)
            first_seg = _strip_guillemets(mod_name.split(".")[0])
            if first_seg == "Lean":
                errors.append(GateError(rel, lineno, "AntiCheat_ImportLean", f"forbidden Lean meta import `{mod_name}`"))

        m_opt = _SET_OPTION_RE.match(s)
        if m_opt:
            opt = m_opt.group(1)
            if not ALLOWED_SET_OPTION_RE.match(opt):
                errors.append(GateError(rel, lineno, "AntiCheat_SetOption", f"disallowed `set_option {opt}`"))

        for m_attr in _ATTR_BLOCK_RE.finditer(s):
            attr_body = m_attr.group(1)
            for attr_entry in attr_body.split(","):
                tok = attr_entry.strip().split()[0] if attr_entry.strip() else ""
                tok_base = _strip_guillemets(tok.split(".")[0])
                if tok_base in FORBIDDEN_ATTRIBUTES:
                    errors.append(GateError(rel, lineno, "AntiCheat_Attribute", f"forbidden attribute `{tok}` in `{s}`"))

        if re.search(r"\bnative\s*:=\s*true\b|\+native\b", s):
            errors.append(GateError(rel, lineno, "AntiCheat_NativeEval", f"forbidden native decision option in `{s}`"))

        if re.search(r"(?<![A-Za-z0-9_'])debug\.[A-Za-z0-9_']+", s):
            errors.append(GateError(rel, lineno, "AntiCheat_Debug", f"forbidden `debug.*` symbol in `{s}`"))

        if re.search(r"\b«?Lean»?\s*\.\s*«?(?:Elab|Meta|ofReduceBool|ofReduceNat)»?", s):
            errors.append(GateError(rel, lineno, "AntiCheat_LeanMeta", f"forbidden `Lean.*` meta primitive in `{s}`"))

        tokens_on_line = [_strip_guillemets(m.group(0)) for m in _WORD_RE.finditer(s)]
        for tok in tokens_on_line:
            segs = tok.split(".")
            if tok in FORBIDDEN_PROOF_TOKENS or any(seg in FORBIDDEN_PROOF_TOKENS for seg in segs):
                errors.append(GateError(rel, lineno, "AntiCheat_ProofToken", f"forbidden token `{tok}` in `{s}`"))
            elif tok in FORBIDDEN_META_TOKENS or tok == "#eval":
                errors.append(GateError(rel, lineno, "AntiCheat_Meta", f"forbidden metaprogramming command `{tok}` in `{s}`"))

        # Check declaration keywords (`axiom`, `opaque`, `constant`, `unsafe`, `partial`)
        # at declaration head or anywhere (`unsafe`).
        if "unsafe" in tokens_on_line:
            errors.append(GateError(rel, lineno, "AntiCheat_Unsafe", f"forbidden `unsafe` in `{s}`"))
        decl_head_tokens = list(tokens_on_line)
        idx = 0
        while idx < len(decl_head_tokens) and decl_head_tokens[idx] in (DECL_MODIFIERS - {"unsafe", "partial"}):
            idx += 1
        if idx < len(decl_head_tokens) and decl_head_tokens[idx] in FORBIDDEN_DECL_KEYWORDS:
            kw = decl_head_tokens[idx]
            errors.append(GateError(rel, lineno, "AntiCheat_Decl", f"forbidden `{kw}` declaration `{s}`"))

    # Also check guillemet identifiers like `«sorry»` directly.
    for m_guil in re.finditer(r"«([^»\n]*)»", stripped):
        inner = m_guil.group(1).strip()
        if inner in (FORBIDDEN_PROOF_TOKENS | FORBIDDEN_DECL_KEYWORDS | FORBIDDEN_ATTRIBUTES | FORBIDDEN_META_TOKENS):
            ln = _line_of_offset(stripped, m_guil.start())
            errors.append(GateError(rel, ln, "AntiCheat_Guillemet", f"forbidden guillemet identifier `«{inner}»`"))

    errors.extend(_scan_theorem_headers(stripped, rel))
    return errors


_GUARD_AXIOM_RE = re.compile(
    r"/--\s*info:\s*'([^']+)'\s+"
    r"(?:(does not depend on any axioms)|depends on axioms:\s*\[([^\]]*)\])\s*-/"
    r"\s*#guard_msgs\s+in\s+#print\s+axioms\b",
    re.DOTALL,
)


def _parse_audit_output(out: str, audit_source: str = "") -> tuple[dict[str, set[str]], list[str]]:
    seen: dict[str, set[str]] = {}
    errors: list[str] = []
    for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", out):
        seen[m.group(1)] = set()
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out, re.DOTALL):
        name = m.group(1)
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        seen[name] = axioms
    if audit_source:
        for m in _GUARD_AXIOM_RE.finditer(audit_source):
            name = m.group(1)
            if m.group(2):
                seen.setdefault(name, set())
            else:
                axioms = {a.strip() for a in (m.group(3) or "").split(",") if a.strip()}
                seen.setdefault(name, axioms)
    for line in out.splitlines():
        if "error:" in line and "unknown" in line.lower():
            errors.append(line.strip())
    return seen, errors


def check_guard_msgs_coverage(audit_path: pathlib.Path, root: pathlib.Path) -> list[GateError]:
    """Verify every `#print axioms` in `audit_path` is protected by `#guard_msgs in`."""
    rel = str(audit_path.relative_to(root))
    raw = audit_path.read_text(encoding="utf-8")
    stripped = strip_lean_comments_and_strings(raw)
    lines = stripped.splitlines()
    errors: list[GateError] = []
    for idx, line in enumerate(lines, 1):
        s = line.strip()
        if re.match(r"^#print\s+axioms\b", s):
            prev_nonempty = ""
            for prev_idx in range(idx - 2, -1, -1):
                cand = lines[prev_idx].strip()
                if cand:
                    prev_nonempty = cand
                    break
            if "#guard_msgs" not in prev_nonempty:
                errors.append(
                    GateError(
                        rel,
                        idx,
                        "GuardMsgs_Pin",
                        f"`{s}` is missing preceding `#guard_msgs in` compile-time axiom pin",
                    )
                )
    return errors


def check_nonvac_witnesses(
    audit_path: pathlib.Path,
    root: pathlib.Path,
    required_theorems: Sequence[str] = (),
) -> tuple[int, list[GateError]]:
    """Verify closed `Exists` non-vacuity theorems exist in `audit_path`."""
    rel = str(audit_path.relative_to(root))
    stripped = strip_lean_comments_and_strings(audit_path.read_text(encoding="utf-8"))
    found_exists_theorems = set(
        re.findall(
            r"(?ms)\b(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*:\s*∃\b",
            stripped,
        )
    )
    # Also match `theorem foo : (∃ ...)` parenthesized conjunctions of Exists witnesses
    for m in re.finditer(
        r"(?ms)\b(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*:\s*(.*?):=",
        stripped,
    ):
        if "∃" in m.group(2):
            found_exists_theorems.add(m.group(1))

    errors: list[GateError] = []
    if not found_exists_theorems:
        errors.append(
            GateError(
                rel,
                1,
                "Gate5_NonVacuity",
                "no closed `Exists` non-vacuity witness theorem found",
            )
        )
    for req in required_theorems:
        short = req.split(".")[-1]
        if req not in found_exists_theorems and short not in found_exists_theorems:
            errors.append(
                GateError(
                    rel,
                    1,
                    "Gate5_NonVacuity",
                    f"missing required `Exists` non-vacuity witness `{req}`",
                )
            )
    return len(found_exists_theorems), errors


def run_axiom_audit(
    pkg_dir: pathlib.Path,
    audit_rel: str,
    *,
    allowed_axioms: set[str],
    expected_theorems: Sequence[str],
    toolchain: str | None = None,
    require_guard_msgs: bool = True,
) -> tuple[int, list[str]]:
    """Compile/run `lake env lean <audit_rel>` and check audited axioms."""
    audit_path = pkg_dir / audit_rel
    if not audit_path.is_file():
        return 0, [f"missing audit file: {audit_path}"]

    errors: list[str] = []
    if require_guard_msgs:
        for ge in check_guard_msgs_coverage(audit_path, pkg_dir):
            errors.append(ge.format())

    env = dict(os.environ)
    if toolchain:
        env["ELAN_TOOLCHAIN"] = toolchain

    proc = subprocess.run(
        ["lake", "env", "lean", audit_rel],
        cwd=str(pkg_dir),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        errors.append(f"lake env lean {audit_rel} failed (rc={proc.returncode}):\n{combined.strip()}")
        return 0, errors

    seen, parse_errs = _parse_audit_output(combined, audit_path.read_text(encoding="utf-8"))
    errors.extend(parse_errs)

    for name, axioms in seen.items():
        disallowed = axioms - allowed_axioms
        if disallowed:
            errors.append(f"{name}: disallowed axioms {sorted(disallowed)}")

    expected_set = {x for x in expected_theorems if x}
    missing = expected_set - set(seen.keys())
    if missing:
        errors.append(f"missing #print axioms output for: {sorted(missing)}")

    return len(seen), errors


def compute_sha256_manifest(root: pathlib.Path, patterns: Sequence[str]) -> dict[str, str]:
    """Compute sorted relative-path -> SHA-256 hex digest mapping."""
    manifest: dict[str, str] = {}
    for p in discover_lean_files(root):
        rel = str(p.relative_to(root))
        if not patterns or any(re.search(pat, rel) for pat in patterns):
            manifest[rel] = hashlib.sha256(p.read_bytes()).hexdigest()
    return manifest


def run_cheat_mutant_self_tests(*, with_lean: bool = True) -> tuple[int, list[str]]:
    """Run deterministic negative controls proving every anti-cheat gate fires."""
    errors: list[str] = []
    passed = 0

    with tempfile.TemporaryDirectory(prefix="lean_proof_gate_self_test_") as td:
        tmp = pathlib.Path(td)

        # Positive control: comments/strings spelling `sorry` must NOT trip lexer.
        pos_file = tmp / "CleanWithComments.lean"
        pos_file.write_text(
            "module\n"
            "/-- Documentation mentioning sorry, axiom, @[extern], opaque safely. -/\n"
            "@[expose] public section\n"
            "-- 0 sorry, 0 admit, 0 axiom\n"
            "def msg : String := \"sorry axiom unsafe\"\n"
            "theorem add_comm_nat (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
            encoding="utf-8",
        )
        pos_errs = scan_lean_file(pos_file, tmp, require_module=True)
        if pos_errs:
            errors.append(f"positive control failed unexpectedly: {[e.format() for e in pos_errs]}")
        else:
            passed += 1

        cheat_cases: list[tuple[str, str, str]] = [
            (
                "cheat_sorry",
                "module\n@[expose] public section\ntheorem bad : 1 = 1 := by sorry\n",
                "AntiCheat_ProofToken",
            ),
            (
                "cheat_interpolated_sorry",
                'module\n@[expose] public section\ndef s : String := s!"{sorry}"\n',
                "AntiCheat_ProofToken",
            ),
            (
                "cheat_admit",
                "module\n@[expose] public section\ntheorem bad : 1 = 2 := by admit\n",
                "AntiCheat_ProofToken",
            ),
            (
                "cheat_native_decide",
                "module\n@[expose] public section\ntheorem bad : 1 + 1 = 2 := by native_decide\n",
                "AntiCheat_ProofToken",
            ),
            (
                "cheat_axiom",
                "module\n@[expose] public section\npublic axiom bad_ax : False\n",
                "AntiCheat_Decl",
            ),
            (
                "cheat_opaque",
                "module\n@[expose] public section\npublic opaque bad_op : Nat\n",
                "AntiCheat_Decl",
            ),
            (
                "cheat_implemented_by",
                "module\n@[expose] public section\n@[implemented_by bad_impl] def f : Nat := 0\n",
                "AntiCheat_Attribute",
            ),
            (
                "cheat_extern",
                'module\n@[expose] public section\n@[extern "c_bad"] def f : Nat := 0\n',
                "AntiCheat_Attribute",
            ),
            (
                "cheat_unsafe",
                "module\n@[expose] public section\nunsafe def bad_u : Nat := 0\n",
                "AntiCheat_Unsafe",
            ),
            (
                "cheat_import_lean",
                "module\npublic import Lean\n@[expose] public section\ndef x : Nat := 0\n",
                "AntiCheat_ImportLean",
            ),
            (
                "cheat_of_reduce_bool",
                "module\n@[expose] public section\ntheorem bad : 1 = 1 := Lean.ofReduceBool\n",
                "AntiCheat_ProofToken",
            ),
            (
                "cheat_vacuous_true",
                "module\n@[expose] public section\ntheorem vacuous (n : Nat) : n > 0 → True := fun _ => trivial\n",
                "Gate5_VacuousSpec",
            ),
            (
                "cheat_tautology_eq",
                "module\n@[expose] public section\ntheorem taut (x : Nat) : x = x := rfl\n",
                "Gate5_VacuousSpec",
            ),
            (
                "cheat_missing_guard_msgs",
                "module\n@[expose] public section\n#print axioms Nat.add_comm\n",
                "GuardMsgs_Pin",
            ),
        ]

        for name, src, expected_rule in cheat_cases:
            p = tmp / f"{name}.lean"
            p.write_text(src, encoding="utf-8")
            if expected_rule == "GuardMsgs_Pin":
                errs = check_guard_msgs_coverage(p, tmp)
            else:
                errs = scan_lean_file(p, tmp, require_module=True)
            if not any(e.rule == expected_rule for e in errs):
                errors.append(
                    f"cheat mutant `{name}` escaped gate `{expected_rule}` (got {[e.format() for e in errs]})"
                )
            else:
                passed += 1

        if with_lean:
            lean_bin = shutil.which("lean")
            if not lean_bin:
                errors.append("`lean` binary not found for kernel cheat-mutant negative controls")
            else:
                # Kernel negative control 1: `#guard_msgs in #print axioms` catches unexpected `sorryAx`.
                gm_file = tmp / "CheatGuardMsgs.lean"
                gm_file.write_text(
                    "module\n"
                    "public theorem t : 1 + 1 = 2 := by sorry\n"
                    "/-- info: 't' does not depend on any axioms -/\n"
                    "#guard_msgs in\n"
                    "#print axioms t\n",
                    encoding="utf-8",
                )
                r_gm = subprocess.run([lean_bin, str(gm_file)], capture_output=True, text=True, check=False)
                if r_gm.returncode == 0:
                    errors.append("kernel cheat mutant `CheatGuardMsgs` unexpectedly passed `lean`!")
                else:
                    passed += 1

                # Kernel negative control 2: contradictory precondition fails closed `Exists` witness.
                nv_file = tmp / "CheatUninhabited.lean"
                nv_file.write_text(
                    "module\n"
                    "public theorem bad_preconditions_inhabited : ∃ x : Nat, x < 0 ∧ 0 < x := by omega\n",
                    encoding="utf-8",
                )
                r_nv = subprocess.run([lean_bin, str(nv_file)], capture_output=True, text=True, check=False)
                if r_nv.returncode == 0:
                    errors.append("kernel cheat mutant `CheatUninhabited` unexpectedly passed `lean`!")
                else:
                    passed += 1

    return passed, errors


def _cmd_scan(args: argparse.Namespace) -> int:
    root = pathlib.Path(args.root).resolve()
    files = discover_lean_files(root)
    if not files:
        print(f"FAIL: discovered 0 .lean files under {root}", file=sys.stderr)
        return 1

    mod_prefixes = [pathlib.Path(p).parts for p in (args.module_dir or [])]
    all_errors: list[GateError] = []
    mod_checked = 0

    for f in files:
        rel_parts = f.relative_to(root).parts
        req_mod = any(rel_parts[: len(pref)] == pref for pref in mod_prefixes)
        if req_mod:
            mod_checked += 1
        all_errors.extend(scan_lean_file(f, root, require_module=req_mod))

    for audit_rel in args.guard_file or []:
        ap = root / audit_rel
        if not ap.is_file():
            all_errors.append(GateError(audit_rel, 0, "GuardMsgs_Pin", "missing audit file"))
        else:
            all_errors.extend(check_guard_msgs_coverage(ap, root))

    if all_errors:
        print("FAIL: Lean proof-gate scan violations:", file=sys.stderr)
        for err in all_errors:
            print(f"  - {err.format()}", file=sys.stderr)
        return 1

    pkgs = discover_lake_packages(root)
    print(
        f"OK [scan]: {len(files)}/{len(files)} tracked .lean files across {len(pkgs)} Lake package(s) "
        f"passed anti-cheat & AST non-vacuity checks ({mod_checked} module-checked)"
    )
    return 0


def _cmd_axioms(args: argparse.Namespace) -> int:
    pkg_dir = pathlib.Path(args.pkg_dir).resolve()
    allowed = {x.strip() for x in args.allowed.split(",") if x.strip()}
    expected = [x.strip() for x in (args.expected or "").split(",") if x.strip()]
    count, errs = run_axiom_audit(
        pkg_dir,
        args.audit_file,
        allowed_axioms=allowed,
        expected_theorems=expected,
        toolchain=args.toolchain,
        require_guard_msgs=not args.no_guard_msgs,
    )
    if errs:
        print(f"FAIL [axioms {pkg_dir.name}/{args.audit_file}]:", file=sys.stderr)
        for e in errs:
            print(f"  - {e}", file=sys.stderr)
        return 1
    print(
        f"OK [axioms {pkg_dir.name}/{args.audit_file}]: {count} theorem(s) audited "
        f"(axioms subset of {sorted(allowed)})"
    )
    return 0


def _cmd_nonvac(args: argparse.Namespace) -> int:
    root = pathlib.Path(args.root).resolve()
    required = [x.strip() for x in (args.required or "").split(",") if x.strip()]
    total_witnesses = 0
    all_errs: list[GateError] = []
    for rel in args.files:
        p = root / rel
        if not p.is_file():
            all_errs.append(GateError(rel, 0, "Gate5_NonVacuity", "missing non-vacuity file"))
            continue
        cnt, errs = check_nonvac_witnesses(p, root, required if len(args.files) == 1 else ())
        total_witnesses += cnt
        all_errs.extend(errs)
    if len(args.files) > 1 and required:
        combined_found: set[str] = set()
        for rel in args.files:
            p = root / rel
            if p.is_file():
                txt = strip_lean_comments_and_strings(p.read_text(encoding="utf-8"))
                for m in re.finditer(r"(?ms)\b(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*:\s*(.*?):=", txt):
                    if "∃" in m.group(2):
                        combined_found.add(m.group(1))
        for req in required:
            if req not in combined_found and req.split(".")[-1] not in combined_found:
                all_errs.append(GateError("<nonvac>", 0, "Gate5_NonVacuity", f"missing required witness `{req}`"))
    if all_errs:
        print("FAIL [nonvac]:", file=sys.stderr)
        for err in all_errs:
            print(f"  - {err.format()}", file=sys.stderr)
        return 1
    print(f"OK [nonvac]: {total_witnesses} closed Exists inhabitation theorem(s) verified across {len(args.files)} file(s)")
    return 0


def _cmd_spec_lock(args: argparse.Namespace) -> int:
    root = pathlib.Path(args.root).resolve()
    patterns = args.pattern or [r"(?:Spec|Defs)\.lean$"]
    manifest = compute_sha256_manifest(root, patterns)
    if not manifest:
        print(f"FAIL [spec-lock]: matched 0 spec files for patterns {patterns}", file=sys.stderr)
        return 1
    manifest_path = pathlib.Path(args.manifest)
    if args.action == "write":
        manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"OK [spec-lock]: froze SHA-256 digests for {len(manifest)} spec/defs file(s)")
        return 0
    expected = json.loads(manifest_path.read_text(encoding="utf-8"))
    if manifest != expected:
        diffs = sorted(set(manifest.keys()) ^ set(expected.keys()))
        changed = [k for k in sorted(set(manifest) & set(expected)) if manifest[k] != expected[k]]
        print(f"FAIL [spec-lock]: spec/defs drift detected! added/removed={diffs} changed={changed}", file=sys.stderr)
        return 1
    print(f"OK [spec-lock]: {len(manifest)}/{len(manifest)} spec/defs SHA-256 hashes unchanged")
    return 0


def _cmd_self_test(args: argparse.Namespace) -> int:
    passed, errs = run_cheat_mutant_self_tests(with_lean=not args.no_lean)
    if errs:
        print("FAIL [self-test]:", file=sys.stderr)
        for e in errs:
            print(f"  - {e}", file=sys.stderr)
        return 1
    print(f"OK [self-test]: {passed}/{passed} seeded cheat-mutant negative & positive controls passed (0 skipped)")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Deterministic Lean 4 anti-reward-hacking proof gates")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_scan = sub.add_parser("scan", help="Dynamically discover & scan all tracked .lean files")
    p_scan.add_argument("--root", default=".")
    p_scan.add_argument("--module-dir", action="append", default=[])
    p_scan.add_argument("--guard-file", action="append", default=[])
    p_scan.set_defaults(func=_cmd_scan)

    p_ax = sub.add_parser("axioms", help="Run #print axioms check + #guard_msgs coverage")
    p_ax.add_argument("--pkg-dir", required=True)
    p_ax.add_argument("--audit-file", required=True)
    p_ax.add_argument("--allowed", default="propext,Classical.choice,Quot.sound")
    p_ax.add_argument("--expected", default="")
    p_ax.add_argument("--toolchain", default=None)
    p_ax.add_argument("--no-guard-msgs", action="store_true")
    p_ax.set_defaults(func=_cmd_axioms)

    p_nv = sub.add_parser("nonvac", help="Verify closed Exists precondition inhabitation witnesses")
    p_nv.add_argument("--root", default=".")
    p_nv.add_argument("--required", default="")
    p_nv.add_argument("files", nargs="+")
    p_nv.set_defaults(func=_cmd_nonvac)

    p_lock = sub.add_parser("spec-lock", help="Freeze or verify SHA-256 digests of spec/defs files")
    p_lock.add_argument("action", choices=("write", "verify"))
    p_lock.add_argument("--root", default=".")
    p_lock.add_argument("--manifest", required=True)
    p_lock.add_argument("--pattern", action="append", default=[])
    p_lock.set_defaults(func=_cmd_spec_lock)

    p_st = sub.add_parser("self-test", help="Run seeded cheat-mutant negative controls")
    p_st.add_argument("--no-lean", action="store_true")
    p_st.set_defaults(func=_cmd_self_test)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
