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

"""Z3 SMT-LIB2 (QF_S) driver, 3-state SecurityEvent encoder, and witness/MUC extractor."""

from __future__ import annotations

import os
import pathlib
import shutil
import subprocess
import time
from dataclasses import dataclass
from typing import Iterable, Sequence

from .cel import field_sym


def find_z3_binary() -> str:
    env_z3 = os.environ.get("Z3_BIN")
    if env_z3 and pathlib.Path(env_z3).is_file():
        return env_z3
    candidates = [
        pathlib.Path.home() / ".cache/fv-tools/verus/verus-x86-linux/z3",
        pathlib.Path("/usr/bin/z3"),
        pathlib.Path("/usr/local/bin/z3"),
    ]
    for cand in candidates:
        if cand.is_file():
            return str(cand)
    found = shutil.which("z3")
    if found:
        return found
    raise FileNotFoundError("z3 binary not found; set Z3_BIN or add z3 to PATH")


@dataclass(frozen=True)
class SmtResult:
    status: str  # "sat" | "unsat" | "unknown"
    latency_ms: float
    stdout: str


def run_z3_smt2(z3_bin: str, smt2: str, timeout_s: float = 30.0) -> SmtResult:
    t0 = time.perf_counter()
    proc = subprocess.run(
        [z3_bin, "-smt2", "-in"],
        input=smt2,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=timeout_s,
    )
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    status = lines[0] if lines and lines[0] in ("sat", "unsat", "unknown") else "unknown"
    if proc.returncode != 0 and status == "unknown":
        # Z3 exits 1 if (get-model) follows a (check-sat) that timed out to `unknown`.
        if lines and lines[0] == "unknown" and "model is not available" in proc.stdout:
            return SmtResult(status="unknown", latency_ms=elapsed_ms, stdout=proc.stdout)
        raise RuntimeError(f"z3 failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")
    return SmtResult(status=status, latency_ms=elapsed_ms, stdout=proc.stdout)


def run_z3_batch(z3_bin: str, smt2: str, timeout_s: float = 60.0) -> tuple[list[str], float, str]:
    """Run a multi-(check-sat) SMT-LIB2 script in one Z3 process and collect statuses."""
    t0 = time.perf_counter()
    proc = subprocess.run(
        [z3_bin, "-smt2", "-in"],
        input=smt2,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=timeout_s,
    )
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    statuses = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip() in ("sat", "unsat", "unknown")]
    if proc.returncode != 0 and not statuses:
        raise RuntimeError(f"z3 batch failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")
    return statuses, elapsed_ms, proc.stdout


def field_decls_3state(fields: Iterable[str]) -> str:
    """Declare Z3 3-state PolicySubjectValue variables for each field:
    - p_f = is_some()
    - s_f = as_string().is_some()
    - v_f = string value when s_f holds
    Invariant: (=> s_f p_f).
    """
    lines: list[str] = []
    seen = set()
    for f in fields:
        if f in seen:
            continue
        seen.add(f)
        sym = field_sym(f)
        lines.append(f"(declare-const p_{sym} Bool)")
        lines.append(f"(declare-const s_{sym} Bool)")
        lines.append(f"(declare-const v_{sym} String)")
        lines.append(f"(assert (=> s_{sym} p_{sym}))")
    return "\n".join(lines)


def _decode_smt_string_literal(raw: str) -> str:
    """Decode a Z3 SMT-LIB 2.6 quoted string literal (already stripped of outer quotes)."""
    out: list[str] = []
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        if ch == '"' and i + 1 < n and raw[i + 1] == '"':
            out.append('"')
            i += 2
            continue
        if ch == "\\" and i + 3 < n and raw[i + 1] == "u":
            if raw[i + 2] == "{":
                end = raw.find("}", i + 3)
                if end != -1:
                    hex_part = raw[i + 3 : end]
                    try:
                        out.append(chr(int(hex_part, 16)))
                        i = end + 1
                        continue
                    except ValueError:
                        pass
            elif i + 6 <= n:
                hex_part = raw[i + 2 : i + 6]
                if all(c in "0123456789abcdefABCDEF" for c in hex_part):
                    out.append(chr(int(hex_part, 16)))
                    i += 6
                    continue
        out.append(ch)
        i += 1
    return "".join(out)


def _parse_sexp_tokens(text: str) -> list:
    """Minimal S-expression parser handling Z3 SMT-LIB 2.6 double-quoted strings."""
    stack: list[list] = [[]]
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        if ch == ";":
            nl = text.find("\n", i)
            i = n if nl == -1 else nl + 1
            continue
        if ch == "(":
            lst: list = []
            stack[-1].append(lst)
            stack.append(lst)
            i += 1
            continue
        if ch == ")":
            if len(stack) > 1:
                stack.pop()
            i += 1
            continue
        if ch == '"':
            i += 1
            start = i
            while i < n:
                if text[i] == '"':
                    if i + 1 < n and text[i + 1] == '"':
                        i += 2
                        continue
                    break
                i += 1
            raw = text[start:i]
            if i < n and text[i] == '"':
                i += 1
            stack[-1].append(("STRING", _decode_smt_string_literal(raw)))
            continue
        start = i
        while i < n and not text[i].isspace() and text[i] not in ("(", ")", '"'):
            i += 1
        stack[-1].append(("SYM", text[start:i]))
    return stack[0]


def parse_z3_model(z3_stdout: str) -> dict[str, object]:
    """Extract {const_name: bool | str} from Z3's (get-model) output."""
    idx = z3_stdout.find("(")
    if idx == -1:
        return {}
    exprs = _parse_sexp_tokens(z3_stdout[idx:])
    values: dict[str, object] = {}
    for top in exprs:
        if not isinstance(top, list):
            continue
        for item in top if (top and isinstance(top[0], list)) else [top]:
            if (
                isinstance(item, list)
                and len(item) == 5
                and item[0] == ("SYM", "define-fun")
                and isinstance(item[1], tuple)
                and item[2] == []
            ):
                name = item[1][1]
                val_node = item[4]
                if isinstance(val_node, tuple):
                    kind, val = val_node
                    if kind == "STRING":
                        values[name] = val
                    elif kind == "SYM":
                        if val == "true":
                            values[name] = True
                        elif val == "false":
                            values[name] = False
                        else:
                            values[name] = val
    return values


def model_to_policy_event(model: dict[str, object], fields: Sequence[str]) -> dict:
    """Reconstruct a JSON-compatible nested PolicySubject dict from Z3 3-state model."""
    event: dict = {}
    for field in fields:
        sym = field_sym(field)
        p = bool(model.get(f"p_{sym}", False))
        s = bool(model.get(f"s_{sym}", False))
        if not p:
            continue
        val: object = None
        if s:
            raw_v = model.get(f"v_{sym}", "")
            val = raw_v if isinstance(raw_v, str) else str(raw_v)
        # Insert into nested dict
        parts = field.split(".")
        cur = event
        for seg in parts[:-1]:
            nxt = cur.get(seg)
            if not isinstance(nxt, dict):
                nxt = {}
                cur[seg] = nxt
            cur = nxt
        cur[parts[-1]] = val
    return event


def parse_unsat_core(z3_stdout: str) -> list[str]:
    """Extract named assertion labels from Z3's (get-unsat-core) output."""
    lines = [ln.strip() for ln in z3_stdout.splitlines() if ln.strip()]
    for ln in reversed(lines):
        if ln.startswith("(") and ln.endswith(")"):
            inner = ln[1:-1].strip()
            return [tok for tok in inner.split() if tok]
    return []
