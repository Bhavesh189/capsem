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

"""Exact parser, DNF compiler, and SMT-LIB2 QF_S encoder for Capsem's 2-valued CEL subset.

Models `crates/capsem-config/src/condition.rs` without changing language semantics:
  - 2-valued leaf semantics: absent (`None`) and `Present` (JSON null/array/object)
    evaluate EVERY leaf predicate (`==`, `!=`, `contains`, `startsWith`, `endsWith`,
    `matches`, `contains_pii`) to `false`; only `has(f)` distinguishes `None` vs `Some`.
  - No unary `!` operator.
  - DNF expansion with complexity ceiling: `MAX_COMPILED_CLAUSES = 1024`,
    `MAX_COMPILED_ATOMS = 16384`.
  - Exact `parse_string_literal` escape semantics (preserving regex escapes like `\\.`
    and `\\d` while decoding `\\\\`, `\\"`, `\\'`, `\\/`, `\\n`, `\\t`, `\\r`, `\\xHH`,
    `\\uHHHH`, `\\UHHHHHHHH`).
  - Exact Rust-regex subset to SMT-LIB 2.6 `RegEx` (`str.in_re`) compiler.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Callable, Iterable, Sequence

MAX_COMPILED_CLAUSES = 1024
MAX_COMPILED_ATOMS = 16 * 1024

SECURITY_EVENT_CEL_ROOTS: tuple[str, ...] = (
    "http",
    "dns",
    "mcp",
    "model",
    "file",
    "process",
    "ip",
    "tcp",
    "udp",
    "network",
    "container",
)

SECURITY_EVENT_CEL_FIELDS: tuple[str, ...] = (
    "container.digest",
    "container.image",
    "container.registry",
    "container.valid",
    "dns.qname",
    "dns.qtype",
    "dns.valid",
    "file.content",
    "file.create.content",
    "file.create.ext",
    "file.create.mime_type",
    "file.create.name",
    "file.create.path",
    "file.create.valid",
    "file.delete.content",
    "file.delete.ext",
    "file.delete.mime_type",
    "file.delete.name",
    "file.delete.path",
    "file.delete.valid",
    "file.export.content",
    "file.export.ext",
    "file.export.mime_type",
    "file.export.name",
    "file.export.path",
    "file.export.valid",
    "file.import.content",
    "file.import.ext",
    "file.import.mime_type",
    "file.import.name",
    "file.import.path",
    "file.import.valid",
    "file.kind",
    "file.read.content",
    "file.read.ext",
    "file.read.mime_type",
    "file.read.name",
    "file.read.path",
    "file.read.valid",
    "file.valid",
    "file.write.content",
    "file.write.ext",
    "file.write.mime_type",
    "file.write.name",
    "file.write.path",
    "file.write.valid",
    "http.body",
    "http.host",
    "http.method",
    "http.path",
    "http.query",
    "http.status",
    "http.valid",
    "ip.valid",
    "ip.value",
    "ip.version",
    "mcp.event.valid",
    "mcp.method",
    "mcp.request.arguments",
    "mcp.request.id",
    "mcp.request.method",
    "mcp.request.valid",
    "mcp.response.content",
    "mcp.response.valid",
    "mcp.server.name",
    "mcp.server.valid",
    "mcp.tool_call.name",
    "mcp.tool_call.valid",
    "mcp.tool_list",
    "mcp.tool_list.valid",
    "mcp.valid",
    "model.name",
    "model.provider",
    "model.request.body",
    "model.request.tool_calls",
    "model.request.valid",
    "model.response.body",
    "model.response.valid",
    "model.tool_call.valid",
    "model.valid",
    "network.action",
    "network.destination.generation",
    "network.destination.ip",
    "network.destination.port",
    "network.destination.vm_id",
    "network.destination.vm_name",
    "network.id",
    "network.mode",
    "network.name",
    "network.protocol",
    "network.publication.id",
    "network.side",
    "network.source.generation",
    "network.source.ip",
    "network.source.port",
    "network.source.vm_id",
    "network.source.vm_name",
    "network.target",
    "network.valid",
    "process.audit.valid",
    "process.command",
    "process.exec.exit_code",
    "process.exec.id",
    "process.exec.path",
    "process.exec.stderr",
    "process.exec.stdout",
    "process.exec.valid",
    "process.name",
    "process.valid",
    "tcp.port",
    "tcp.valid",
    "udp.port",
    "udp.valid",
)

SECURITY_EVENT_CEL_FIELD_SET = frozenset(SECURITY_EVENT_CEL_FIELDS)
_SSN_PYTHON_RE = re.compile(r"\b\d{3}-\d{2}-\d{4}\b")


class CelParseError(ValueError):
    """Raised when a CEL condition violates Capsem syntax, field contract, or DNF limits."""


class RegexSmtError(ValueError):
    """Raised when a regex construct cannot be lowered to exact SMT-LIB2 QF_S RegEx."""


@dataclass(frozen=True)
class HasAtom:
    field: str


@dataclass(frozen=True)
class StringMethodAtom:
    field: str
    method: str  # "matches" | "contains" | "endsWith" | "startsWith"
    expected: str


@dataclass(frozen=True)
class ContainsPiiAtom:
    field: str


@dataclass(frozen=True)
class ComparisonAtom:
    field: str
    operator: str  # "==" | "!="
    expected: str


ConditionAtom = HasAtom | StringMethodAtom | ContainsPiiAtom | ComparisonAtom


@dataclass(frozen=True)
class CompiledCondition:
    raw: str
    clauses: tuple[tuple[ConditionAtom, ...], ...]

    @property
    def fields(self) -> tuple[str, ...]:
        seen: list[str] = []
        s = set()
        for clause in self.clauses:
            for atom in clause:
                if atom.field not in s:
                    s.add(atom.field)
                    seen.append(atom.field)
        return tuple(seen)

    @property
    def atom_count(self) -> int:
        return sum(len(c) for c in self.clauses)

    def evaluate_event(self, event: dict) -> bool:
        """Evaluate against a nested JSON-like dict matching PolicySubject for serde_json::Value."""
        for clause in self.clauses:
            if all(_eval_atom(atom, event) for atom in clause):
                return True
        return False

    def to_smt(self) -> str:
        """Encode in Z3 3-state QF_S matching exact condition.rs 2-valued semantics."""
        if not self.clauses:
            return "false"
        clause_exprs = []
        for clause in self.clauses:
            atom_exprs = [_atom_to_smt(a) for a in clause]
            if not atom_exprs:
                clause_exprs.append("true")
            elif len(atom_exprs) == 1:
                clause_exprs.append(atom_exprs[0])
            else:
                clause_exprs.append("(and " + " ".join(atom_exprs) + ")")
        if len(clause_exprs) == 1:
            return clause_exprs[0]
        return "(or " + " ".join(clause_exprs) + ")"


def field_sym(field: str) -> str:
    return field.replace(".", "_")


def smt_str(value: str) -> str:
    """Encode a Python str as an SMT-LIB 2.6 string literal."""
    out = ['"']
    for ch in value:
        code = ord(ch)
        if ch == '"':
            out.append('""')
        elif ch == "\\":
            # Avoid ambiguity with SMT-LIB 2.6 \u{...} escapes in solver input.
            out.append("\\u{5c}")
        elif 0x20 <= code <= 0x7E:
            out.append(ch)
        else:
            out.append(f"\\u{{{code:x}}}")
    out.append('"')
    return "".join(out)


def _lookup_policy_field(event: dict, field: str) -> tuple[bool, str | None]:
    """Return (is_present, string_or_none) matching serde_json::Value PolicySubject."""
    cur: object = event
    for seg in field.split("."):
        if isinstance(cur, dict) and seg in cur:
            cur = cur[seg]
        else:
            return (False, None)
    if isinstance(cur, bool):
        return (True, "true" if cur else "false")
    if isinstance(cur, str):
        return (True, cur)
    if isinstance(cur, (int, float)):
        return (True, str(cur))
    # Null, list, dict -> PolicySubjectValue::Present (as_string() == None)
    return (True, None)


def _eval_atom(atom: ConditionAtom, event: dict) -> bool:
    present, actual = _lookup_policy_field(event, atom.field)
    if isinstance(atom, HasAtom):
        return present
    if actual is None:
        return False
    if isinstance(atom, StringMethodAtom):
        if atom.method == "matches":
            return re.search(atom.expected, actual) is not None
        if atom.method == "contains":
            return atom.expected in actual
        if atom.method == "startsWith":
            return actual.startswith(atom.expected)
        if atom.method == "endsWith":
            return actual.endswith(atom.expected)
        raise AssertionError(f"unknown string method {atom.method}")
    if isinstance(atom, ContainsPiiAtom):
        return ("@" in actual) or (_SSN_PYTHON_RE.search(actual) is not None)
    if isinstance(atom, ComparisonAtom):
        if atom.operator == "==":
            return actual == atom.expected
        if atom.operator == "!=":
            return actual != atom.expected
        raise AssertionError(f"unknown operator {atom.operator}")
    raise AssertionError(f"unknown atom {atom}")


def _atom_to_smt(atom: ConditionAtom) -> str:
    sym = field_sym(atom.field)
    if isinstance(atom, HasAtom):
        return f"p_{sym}"
    if isinstance(atom, ComparisonAtom):
        if atom.operator == "==":
            return f"(and s_{sym} (= v_{sym} {smt_str(atom.expected)}))"
        if atom.operator == "!=":
            return f"(and s_{sym} (not (= v_{sym} {smt_str(atom.expected)})))"
        raise AssertionError(f"unknown comparison {atom.operator}")
    if isinstance(atom, StringMethodAtom):
        if atom.method == "contains":
            return f"(and s_{sym} (str.contains v_{sym} {smt_str(atom.expected)}))"
        if atom.method == "startsWith":
            return f"(and s_{sym} (str.prefixof {smt_str(atom.expected)} v_{sym}))"
        if atom.method == "endsWith":
            return f"(and s_{sym} (str.suffixof {smt_str(atom.expected)} v_{sym}))"
        if atom.method == "matches":
            branches = regex_to_smt_branches(atom.expected)
            if len(branches) == 1:
                return f"(and s_{sym} (str.in_re v_{sym} {branches[0]}))"
            disj = " ".join(f"(str.in_re v_{sym} {b})" for b in branches)
            return f"(and s_{sym} (or {disj}))"
        raise AssertionError(f"unknown string method {atom.method}")
    if isinstance(atom, ContainsPiiAtom):
        # condition.rs: value.contains('@') || \b\d{3}-\d{2}-\d{4}\b
        ssn_re = _ssn_smt_regex()
        return f"(and s_{sym} (or (str.contains v_{sym} \"@\") (str.in_re v_{sym} {ssn_re})))"
    raise AssertionError(f"unknown atom {atom}")


def validate_security_event_field(field: str) -> None:
    if not field:
        raise CelParseError("security-event CEL field must not be empty")
    root = field.split(".", 1)[0]
    if root not in SECURITY_EVENT_CEL_ROOTS:
        raise CelParseError(f"field '{field}' is not a first-party security-event root")
    if field not in SECURITY_EVENT_CEL_FIELD_SET:
        raise CelParseError(f"field '{field}' is not a known security-event field on root '{root}'")


def compile_condition(
    condition: str,
    validate_field: Callable[[str], None] = validate_security_event_field,
) -> CompiledCondition:
    clauses = _parse_clauses(condition, validate_field)
    if not clauses:
        raise CelParseError("policy condition must not be empty")
    return CompiledCondition(
        raw=condition,
        clauses=tuple(tuple(c) for c in clauses),
    )


def _check_complexity(clauses: int, atoms: int) -> None:
    if clauses > MAX_COMPILED_CLAUSES or atoms > MAX_COMPILED_ATOMS:
        raise CelParseError("policy condition is too complex after expanding grouped alternatives")


def _parse_clauses(
    condition: str,
    validate_field: Callable[[str], None],
) -> list[list[ConditionAtom]]:
    cond = _strip_outer_grouping(condition.strip())
    raw_clauses = _split_top_level_operator(cond, "||")
    if len(raw_clauses) > 1:
        clauses: list[list[ConditionAtom]] = []
        for raw_c in raw_clauses:
            nested = _parse_clauses(raw_c, validate_field)
            _check_complexity(
                len(clauses) + len(nested),
                sum(len(c) for c in clauses) + sum(len(c) for c in nested),
            )
            clauses.extend(nested)
        return clauses

    raw_terms = _split_top_level_operator(cond, "&&")
    if not raw_terms:
        raise CelParseError("policy condition contains an empty CEL term")
    clauses = [[]]
    for raw_term in raw_terms:
        term = _strip_outer_grouping(raw_term.strip())
        if len(_split_top_level_operator(term, "||")) > 1 or len(_split_top_level_operator(term, "&&")) > 1:
            nested = _parse_clauses(term, validate_field)
            cur_atoms = sum(len(c) for c in clauses)
            nested_atoms = sum(len(c) for c in nested)
            _check_complexity(
                len(clauses) * len(nested),
                cur_atoms * len(nested) + nested_atoms * len(clauses),
            )
            expanded: list[list[ConditionAtom]] = []
            for existing in clauses:
                for nclause in nested:
                    expanded.append([*existing, *nclause])
            clauses = expanded
        else:
            atom = _parse_atom(term, validate_field)
            cur_atoms = sum(len(c) for c in clauses)
            _check_complexity(len(clauses), cur_atoms + len(clauses))
            for c in clauses:
                c.append(atom)
    return clauses


def _parse_atom(atom: str, validate_field: Callable[[str], None]) -> ConditionAtom:
    if atom.startswith("has(") and atom.endswith(")"):
        field = atom[4:-1].strip()
        validate_field(field)
        _validate_field_name(field)
        return HasAtom(field=field)

    for method in ("matches", "contains", "endsWith", "startsWith"):
        parsed = _parse_method_call(atom, method)
        if parsed is not None:
            field, arg = parsed
            validate_field(field)
            _validate_field_name(field)
            expected = _parse_string_literal(arg)
            if method == "matches":
                try:
                    re.compile(expected)
                except re.error as exc:
                    raise CelParseError(f"invalid CEL matches() regex: {exc}") from exc
                # Validate SMT-LIB lowering eagerly so unsupported regex features surface clearly.
                regex_to_smt(expected)
            return StringMethodAtom(field=field, method=method, expected=expected)

    pii_field = _parse_zero_arg_method_call(atom, "contains_pii")
    if pii_field is not None:
        validate_field(pii_field)
        _validate_field_name(pii_field)
        return ContainsPiiAtom(field=pii_field)

    comp = _parse_comparison(atom)
    if comp is not None:
        field, op, val = comp
        validate_field(field)
        _validate_field_name(field)
        return ComparisonAtom(field=field, operator=op, expected=_parse_string_literal(val))

    raise CelParseError(f"unsupported CEL condition term: {atom}")


def _split_top_level_operator(condition: str, operator: str) -> list[str]:
    atoms: list[str] = []
    start = 0
    quote: str | None = None
    escaped = False
    paren_depth = 0
    i = 0
    n = len(condition)
    op_len = len(operator)

    while i < n:
        ch = condition[i]
        if quote is not None:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == quote:
                quote = None
            i += 1
            continue

        if ch in ("'", '"'):
            quote = ch
        elif ch == "(":
            paren_depth += 1
        elif ch == ")":
            if paren_depth == 0:
                raise CelParseError("policy condition has unmatched ')'")
            paren_depth -= 1
        elif paren_depth == 0 and condition.startswith(operator, i):
            atom = condition[start:i].strip()
            if not atom:
                raise CelParseError("policy condition contains an empty CEL term")
            atoms.append(atom)
            i += op_len
            start = i
            continue
        i += 1

    if quote is not None:
        raise CelParseError("policy condition has an unterminated string literal")
    if paren_depth != 0:
        raise CelParseError("policy condition has unmatched '('")

    tail = condition[start:].strip()
    if not tail:
        raise CelParseError("policy condition contains an empty CEL term")
    atoms.append(tail)
    return atoms


def _strip_outer_grouping(value: str) -> str:
    cur = value
    while True:
        trimmed = cur.strip()
        if not (trimmed.startswith("(") and trimmed.endswith(")")):
            return trimmed
        if _outer_parens_wrap(trimmed):
            cur = trimmed[1:-1]
        else:
            return trimmed


def _outer_parens_wrap(value: str) -> bool:
    quote: str | None = None
    escaped = False
    paren_depth = 0
    last_idx = len(value) - 1
    for idx, ch in enumerate(value):
        if quote is not None:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == quote:
                quote = None
            continue
        if ch in ("'", '"'):
            quote = ch
        elif ch == "(":
            paren_depth += 1
        elif ch == ")":
            if paren_depth == 0:
                raise CelParseError("policy condition has unmatched ')'")
            paren_depth -= 1
            if paren_depth == 0 and idx != last_idx:
                return False
    if quote is not None:
        raise CelParseError("policy condition has an unterminated string literal")
    if paren_depth != 0:
        raise CelParseError("policy condition has unmatched '('")
    return True


def _parse_method_call(atom: str, method: str) -> tuple[str, str] | None:
    needle = f".{method}("
    idx = atom.find(needle)
    if idx < 0:
        return None
    field = atom[:idx].strip()
    rest = atom[idx + len(needle) :].strip()
    if not rest.endswith(")"):
        raise CelParseError(f"CEL {method}() call is missing ')'")
    if not field:
        raise CelParseError(f"CEL {method}() call is missing its receiver")
    return (field, rest[:-1].strip())


def _parse_zero_arg_method_call(atom: str, method: str) -> str | None:
    needle = f".{method}("
    idx = atom.find(needle)
    if idx < 0:
        return None
    field = atom[:idx].strip()
    rest = atom[idx + len(needle) :].strip()
    if rest != ")":
        raise CelParseError(f"CEL {method}() does not accept arguments")
    if not field:
        raise CelParseError(f"CEL {method}() call is missing its receiver")
    return field


def _parse_comparison(atom: str) -> tuple[str, str, str] | None:
    for op in ("==", "!="):
        idx = _find_operator(atom, op)
        if idx is not None:
            return (atom[:idx].strip(), op, atom[idx + len(op) :].strip())
    return None


def _find_operator(atom: str, operator: str) -> int | None:
    quote: str | None = None
    escaped = False
    i = 0
    n = len(atom)
    while i < n:
        ch = atom[i]
        if quote is not None:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == quote:
                quote = None
            i += 1
            continue
        if ch in ("'", '"'):
            quote = ch
            i += 1
            continue
        if atom.startswith(operator, i):
            return i
        i += 1
    if quote is not None:
        raise CelParseError("policy condition has an unterminated string literal")
    return None


def _validate_field_name(field: str) -> None:
    if not field:
        raise CelParseError("policy condition names an empty field")
    parts = field.split(".")
    if any(not p for p in parts) or not all(ch.isascii() and (ch.isalnum() or ch in "_.") for ch in field):
        raise CelParseError(f"policy condition field {field!r} is not a dotted identifier")


def _parse_string_literal(value: str) -> str:
    s = value.strip()
    if not s or s[0] not in ("'", '"'):
        raise CelParseError("CEL comparison value must be a string literal")
    quote = s[0]
    out: list[str] = []
    i = 1
    n = len(s)
    while i < n:
        ch = s[i]
        i += 1
        if ch == quote:
            if s[i:].strip():
                raise CelParseError("CEL string literal has trailing content")
            return "".join(out)
        if ch != "\\":
            out.append(ch)
            continue
        if i >= n:
            break
        esc = s[i]
        i += 1
        if esc in ("\\", '"', "'", "/"):
            out.append(esc)
        elif esc == "n":
            out.append("\n")
        elif esc == "t":
            out.append("\t")
        elif esc == "r":
            out.append("\r")
        elif esc == "x":
            code, i = _take_hex(s, i, 2)
            out.append(_chr_code(code))
        elif esc == "u":
            code, i = _take_hex(s, i, 4)
            if 0xD800 <= code <= 0xDBFF:
                if i + 2 > n or s[i : i + 2] != "\\u":
                    raise CelParseError("CEL string literal has a lone high surrogate escape")
                i += 2
                low, i = _take_hex(s, i, 4)
                if not (0xDC00 <= low <= 0xDFFF):
                    raise CelParseError("CEL string literal has an invalid surrogate pair escape")
                out.append(_chr_code(0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00)))
            else:
                out.append(_chr_code(code))
        elif esc == "U":
            code, i = _take_hex(s, i, 8)
            out.append(_chr_code(code))
        else:
            out.append("\\")
            out.append(esc)
    raise CelParseError("policy condition has an unterminated string literal")


def _take_hex(s: str, i: int, count: int) -> tuple[int, int]:
    if i + count > len(s):
        raise CelParseError(f"CEL string literal escape needs {count} hex digits")
    chunk = s[i : i + count]
    try:
        return int(chunk, 16), i + count
    except ValueError as exc:
        raise CelParseError(f"CEL string literal escape needs {count} hex digits") from exc


def _chr_code(code: int) -> str:
    if code > 0x10FFFF or (0xD800 <= code <= 0xDFFF):
        raise CelParseError(f"CEL string literal escape U+{code:04X} is not a character")
    return chr(code)


# ---------------------------------------------------------------------------
# Exact Rust-regex subset -> SMT-LIB 2.6 RegEx compiler
# ---------------------------------------------------------------------------

_NON_NL_DOT = '(re.diff re.allchar (str.to_re "\\u{a}"))'
_DIGIT_RE = '(re.range "0" "9")'
_WORD_RE = '(re.union (re.range "0" "9") (re.range "A" "Z") (re.range "a" "z") (str.to_re "_"))'
_NON_WORD_RE = f"(re.diff re.allchar {_WORD_RE})"
_SPACE_RE = '(re.union (str.to_re " ") (str.to_re "\\u{9}") (str.to_re "\\u{a}") (str.to_re "\\u{d}") (str.to_re "\\u{b}") (str.to_re "\\u{c}"))'


def _ssn_smt_regex() -> str:
    d3 = f"(re.++ {_DIGIT_RE} {_DIGIT_RE} {_DIGIT_RE})"
    d2 = f"(re.++ {_DIGIT_RE} {_DIGIT_RE})"
    d4 = f"(re.++ {_DIGIT_RE} {_DIGIT_RE} {_DIGIT_RE} {_DIGIT_RE})"
    # Restrict boundary chars to ASCII non-word so witnesses are also non-\w in Unicode regex engines.
    ascii_non_word = f'(re.diff (re.range "\\u{{0}}" "\\u{{7f}}") {_WORD_RE})'
    before = f"(re.opt (re.++ (re.* re.allchar) {ascii_non_word}))"
    after = f"(re.opt (re.++ {ascii_non_word} (re.* re.allchar)))"
    return f'(re.++ {before} {d3} (str.to_re "-") {d2} (str.to_re "-") {d4} {after})'


@dataclass(frozen=True)
class _AnchoredBranch:
    """Represents a regex sublanguage with optional start/end string anchors."""

    start_anchored: bool
    end_anchored: bool
    smt_re: str
    nullable: bool


def _unquote_smt_to_re(expr: str) -> str | None:
    """If `expr` is `(str.to_re "...")`, decode its inner Python string; else None."""
    prefix = '(str.to_re "'
    if not (expr.startswith(prefix) and expr.endswith('")')):
        return None
    raw = expr[len(prefix) : -2]
    out: list[str] = []
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        if ch == '"' and i + 1 < n and raw[i + 1] == '"':
            out.append('"')
            i += 2
        elif ch == "\\" and i + 3 < n and raw[i + 1] == "u" and raw[i + 2] == "{":
            end = raw.find("}", i + 3)
            if end == -1:
                return None
            out.append(chr(int(raw[i + 3 : end], 16)))
            i = end + 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _flatten_re_concat(expr: str) -> list[str]:
    if not (expr.startswith("(re.++ ") and expr.endswith(")")):
        return [expr]
    body = expr[len("(re.++ ") : -1]
    parts: list[str] = []
    depth = 0
    in_str = False
    start = 0
    i = 0
    n = len(body)
    while i < n:
        ch = body[i]
        if in_str:
            if ch == '"':
                if i + 1 < n and body[i + 1] == '"':
                    i += 2
                    continue
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif ch == " " and depth == 0:
                tok = body[start:i].strip()
                if tok:
                    parts.extend(_flatten_re_concat(tok))
                start = i + 1
        i += 1
    tail = body[start:].strip()
    if tail:
        parts.extend(_flatten_re_concat(tail))
    return parts


def _re_concat_raw(a: str, b: str) -> str:
    empty = '(str.to_re "")'
    if a == empty:
        return b
    if b == empty:
        return a
    items = _flatten_re_concat(a) + _flatten_re_concat(b)
    merged: list[str] = []
    for item in items:
        if item == empty:
            continue
        if merged:
            prev_s = _unquote_smt_to_re(merged[-1])
            cur_s = _unquote_smt_to_re(item)
            if prev_s is not None and cur_s is not None:
                merged[-1] = f"(str.to_re {smt_str(prev_s + cur_s)})"
                continue
            # `(re.* re.allchar) ++ (re.* <any>)` simplifies to `(re.* re.allchar)`.
            if merged[-1] == "(re.* re.allchar)" and item.startswith("(re.* "):
                continue
            if item == "(re.* re.allchar)" and merged[-1].startswith("(re.* "):
                merged[-1] = "(re.* re.allchar)"
                continue
        merged.append(item)
    if not merged:
        return empty
    if len(merged) == 1:
        return merged[0]
    return "(re.++ " + " ".join(merged) + ")"


def _re_union_raw(parts: Sequence[str]) -> str:
    unique: list[str] = []
    seen = set()
    for p in parts:
        if p not in seen:
            seen.add(p)
            unique.append(p)
    if not unique:
        return "re.none"
    if len(unique) == 1:
        return unique[0]
    return "(re.union " + " ".join(unique) + ")"


class _RegexParser:
    def __init__(self, pattern: str) -> None:
        self.p = pattern
        self.i = 0
        self.n = len(pattern)

    def parse(self) -> list[_AnchoredBranch]:
        branches = self._parse_alt()
        if self.i != self.n:
            raise RegexSmtError(f"unexpected regex token at position {self.i}: {self.p!r}")
        return branches

    def _parse_alt(self) -> list[_AnchoredBranch]:
        out = self._parse_seq()
        while self.i < self.n and self.p[self.i] == "|":
            self.i += 1
            out.extend(self._parse_seq())
        return out

    def _parse_seq(self) -> list[_AnchoredBranch]:
        cur = [_AnchoredBranch(False, False, '(str.to_re "")', True)]
        while self.i < self.n and self.p[self.i] not in (")", "|"):
            atom = self._parse_quantified()
            cur = _concat_branches(cur, atom)
        return cur

    def _parse_quantified(self) -> list[_AnchoredBranch]:
        atom = self._parse_atom()
        if self.i >= self.n:
            return atom
        q = self.p[self.i]
        if q in ("*", "+", "?"):
            self.i += 1
            # Non-greedy '?' modifier has identical match existence semantics for regex::is_match.
            if self.i < self.n and self.p[self.i] == "?":
                self.i += 1
            if any(b.start_anchored or b.end_anchored for b in atom):
                raise RegexSmtError(f"anchored expression under quantifier in {self.p!r}")
            inner = _re_union_raw([b.smt_re for b in atom])
            if q == "*":
                return [_AnchoredBranch(False, False, f"(re.* {inner})", True)]
            if q == "+":
                nullable = all(b.nullable for b in atom)
                return [_AnchoredBranch(False, False, f"(re.+ {inner})", nullable)]
            return [_AnchoredBranch(False, False, f"(re.opt {inner})", True)]
        if q == "{":
            m = re.match(r"\{(\d+)(?:,(\d*))?\}\??", self.p[self.i :])
            if m:
                self.i += len(m.group(0))
                if any(b.start_anchored or b.end_anchored for b in atom):
                    raise RegexSmtError(f"anchored expression under repetition in {self.p!r}")
                lo = int(m.group(1))
                hi_s = m.group(2)
                inner = _re_union_raw([b.smt_re for b in atom])
                if hi_s is None:
                    expr = f"((_ re.loop {lo} {lo}) {inner})"
                    return [_AnchoredBranch(False, False, expr, lo == 0 or all(b.nullable for b in atom))]
                if hi_s == "":
                    parts = [inner] * lo + [f"(re.* {inner})"]
                    expr = parts[0] if len(parts) == 1 else "(re.++ " + " ".join(parts) + ")"
                    return [_AnchoredBranch(False, False, expr, lo == 0 or all(b.nullable for b in atom))]
                hi = int(hi_s)
                if hi < lo:
                    raise RegexSmtError(f"invalid repetition {{{lo},{hi}}} in {self.p!r}")
                expr = f"((_ re.loop {lo} {hi}) {inner})"
                return [_AnchoredBranch(False, False, expr, lo == 0 or all(b.nullable for b in atom))]
        return atom

    def _parse_atom(self) -> list[_AnchoredBranch]:
        ch = self.p[self.i]
        if ch == "^":
            self.i += 1
            return [_AnchoredBranch(True, False, '(str.to_re "")', True)]
        if ch == "$":
            self.i += 1
            return [_AnchoredBranch(False, True, '(str.to_re "")', True)]
        if ch == ".":
            self.i += 1
            return [_AnchoredBranch(False, False, _NON_NL_DOT, False)]
        if ch == "(":
            self.i += 1
            if self.p[self.i : self.i + 2] == "?:":
                self.i += 2
            elif self.p[self.i : self.i + 1] == "?":
                raise RegexSmtError(f"unsupported regex group modifier at {self.i} in {self.p!r}")
            inner = self._parse_alt()
            if self.i >= self.n or self.p[self.i] != ")":
                raise RegexSmtError(f"unclosed '(' in regex {self.p!r}")
            self.i += 1
            return inner
        if ch == "[":
            return [_AnchoredBranch(False, False, self._parse_char_class(), False)]
        if ch == "\\":
            return [self._parse_escape()]
        self.i += 1
        return [_AnchoredBranch(False, False, f"(str.to_re {smt_str(ch)})", False)]

    def _parse_escape(self) -> _AnchoredBranch:
        self.i += 1
        if self.i >= self.n:
            raise RegexSmtError(f"trailing backslash in regex {self.p!r}")
        esc = self.p[self.i]
        self.i += 1
        if esc == "d":
            return _AnchoredBranch(False, False, _DIGIT_RE, False)
        if esc == "D":
            return _AnchoredBranch(False, False, f"(re.diff re.allchar {_DIGIT_RE})", False)
        if esc == "w":
            return _AnchoredBranch(False, False, _WORD_RE, False)
        if esc == "W":
            return _AnchoredBranch(False, False, _NON_WORD_RE, False)
        if esc == "s":
            return _AnchoredBranch(False, False, _SPACE_RE, False)
        if esc == "S":
            return _AnchoredBranch(False, False, f"(re.diff re.allchar {_SPACE_RE})", False)
        if esc == "n":
            return _AnchoredBranch(False, False, '(str.to_re "\\u{a}")', False)
        if esc == "r":
            return _AnchoredBranch(False, False, '(str.to_re "\\u{d}")', False)
        if esc == "t":
            return _AnchoredBranch(False, False, '(str.to_re "\\u{9}")', False)
        if esc in ("b", "B", "A", "z", "Z"):
            raise RegexSmtError(f"unsupported boundary escape \\{esc} in regex {self.p!r}")
        return _AnchoredBranch(False, False, f"(str.to_re {smt_str(esc)})", False)

    def _parse_char_class(self) -> str:
        self.i += 1  # consume '['
        negated = False
        if self.i < self.n and self.p[self.i] == "^":
            negated = True
            self.i += 1
        parts: list[str] = []
        first = True
        while self.i < self.n:
            ch = self.p[self.i]
            if ch == "]" and not first:
                self.i += 1
                union = _re_union_raw(parts)
                return f"(re.diff re.allchar {union})" if negated else union
            first = False
            item_ch, item_re = self._read_class_item()
            if (
                item_ch is not None
                and self.i + 1 < self.n
                and self.p[self.i] == "-"
                and self.p[self.i + 1] != "]"
            ):
                self.i += 1  # consume '-'
                end_ch, _ = self._read_class_item()
                if end_ch is None or ord(item_ch) > ord(end_ch):
                    raise RegexSmtError(f"invalid character range in {self.p!r}")
                parts.append(f"(re.range {smt_str(item_ch)} {smt_str(end_ch)})")
            else:
                parts.append(item_re)
        raise RegexSmtError(f"unclosed '[' in regex {self.p!r}")

    def _read_class_item(self) -> tuple[str | None, str]:
        ch = self.p[self.i]
        if ch != "\\":
            self.i += 1
            return (ch, f"(str.to_re {smt_str(ch)})")
        self.i += 1
        if self.i >= self.n:
            raise RegexSmtError(f"trailing backslash in char class {self.p!r}")
        esc = self.p[self.i]
        self.i += 1
        if esc == "d":
            return (None, _DIGIT_RE)
        if esc == "w":
            return (None, _WORD_RE)
        if esc == "s":
            return (None, _SPACE_RE)
        if esc == "n":
            return ("\n", '(str.to_re "\\u{a}")')
        if esc == "r":
            return ("\r", '(str.to_re "\\u{d}")')
        if esc == "t":
            return ("\t", '(str.to_re "\\u{9}")')
        return (esc, f"(str.to_re {smt_str(esc)})")


def _concat_branches(left: Sequence[_AnchoredBranch], right: Sequence[_AnchoredBranch]) -> list[_AnchoredBranch]:
    out: list[_AnchoredBranch] = []
    for a in left:
        for b in right:
            if a.end_anchored and not b.nullable:
                # '$' followed by non-nullable pattern can never match.
                continue
            if b.start_anchored and not a.nullable:
                # non-nullable pattern followed by '^' can never match.
                continue
            if a.end_anchored and b.nullable:
                # If 'b' can only contribute empty string after '$', keep a's regex and end anchor.
                out.append(
                    _AnchoredBranch(
                        a.start_anchored or b.start_anchored,
                        True,
                        a.smt_re,
                        a.nullable and b.nullable,
                    )
                )
            elif b.start_anchored and a.nullable:
                out.append(
                    _AnchoredBranch(
                        True,
                        a.end_anchored or b.end_anchored,
                        b.smt_re,
                        a.nullable and b.nullable,
                    )
                )
            else:
                out.append(
                    _AnchoredBranch(
                        a.start_anchored,
                        b.end_anchored,
                        _re_concat_raw(a.smt_re, b.smt_re),
                        a.nullable and b.nullable,
                    )
                )
    return out


def regex_to_smt_branches(pattern: str) -> list[str]:
    """Compile a Rust regex (subset) into simplified top-level SMT-LIB 2.6 RegEx branches."""
    branches = _RegexParser(pattern).parse()
    if not branches:
        return ["re.none"]
    any_prefix = "(re.* re.allchar)"
    smt_branches: list[str] = []
    seen: set[str] = set()
    for b in branches:
        cur = b.smt_re
        if not b.start_anchored:
            cur = _re_concat_raw(any_prefix, cur)
        if not b.end_anchored:
            cur = _re_concat_raw(cur, any_prefix)
        if cur not in seen:
            seen.add(cur)
            smt_branches.append(cur)
    return smt_branches


def regex_to_smt(pattern: str) -> str:
    """Compile a Rust regex (subset without lookaround/backrefs) into an exact SMT-LIB 2.6 RegEx."""
    return _re_union_raw(regex_to_smt_branches(pattern))
