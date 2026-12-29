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

"""Direct Z3 4.16.0 (QF_S) formal verifier for Capsem C-01:
  - Exact 3-state Option<PolicySubjectValue> encoding:
      (p_f: Bool, s_f: Bool, v_f: String) with invariant (=> s_f p_f)
      * !p_f          => None (field absent)
      * p_f && !s_f   => Some(PolicySubjectValue::Present) (JSON null/array/object)
      * p_f && s_f    => Some(PolicySubjectValue::String(v_f)) / Bool
  - Live Bug B1a witness (SAT) on missing field (`None`) for minimal & tests.rs:58 rules.
  - Monotone impossibility proof (UNSAT) in current condition.rs without unary `!`.
  - Live Bug B1b witness (SAT) refuting naive `(!has(f) || f != v)` on `Some(Present)` (JSON null).
  - Universal soundness proof (UNSAT) of exact `!(f == v)` repair across ALL 3 states.
  - CEL AST vs. DNF distribution equivalence proof (UNSAT) over QF_S string methods.
  - Track 2 (RT4) dead-rule shadowing, subsumption, and MUC latency benchmarks.
"""

from __future__ import annotations

import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time


def find_z3_binary() -> str:
    env_z3 = os.environ.get("Z3_BIN")
    if env_z3 and pathlib.Path(env_z3).is_file():
        return env_z3
    candidates = [
        pathlib.Path.home() / ".cache/fv-tools/verus/verus-x86-linux/z3",
    ]
    for c in candidates:
        if c.is_file():
            return str(c)
    which_z3 = shutil.which("z3")
    if which_z3:
        return which_z3
    raise FileNotFoundError(
        "Z3 binary not found; set Z3_BIN or install ~/.cache/fv-tools/verus/verus-x86-linux/z3"
    )


def run_z3(z3_bin: str, smt2: str, timeout_s: float = 30.0) -> tuple[str, float, str]:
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
    if proc.returncode != 0 and "unsat" not in proc.stdout and "sat" not in proc.stdout:
        raise RuntimeError(f"z3 failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    status = lines[0] if lines else "unknown"
    return status, elapsed_ms, proc.stdout


def parse_model_values(z3_stdout: str) -> dict[str, str]:
    values: dict[str, str] = {}
    pattern = re.compile(
        r"\(define-fun\s+([A-Za-z0-9_.\-]+)\s+\(\)\s+(?:Bool|String|Int)\s+(.*?)\)",
        re.DOTALL,
    )
    for m in pattern.finditer(z3_stdout):
        values[m.group(1)] = " ".join(m.group(2).split())
    return values


def smt_str(s: str) -> str:
    return '"' + s.replace('"', '""') + '"'


def field_decls_3state(fields: list[str]) -> str:
    """Declare 3-state PolicySubjectValue per field:
    p_f = is_some(), s_f = as_string().is_some(), v_f = string value; s_f => p_f."""
    lines = []
    for f in fields:
        sym = f.replace(".", "_")
        lines.append(f"(declare-const p_{sym} Bool)")
        lines.append(f"(declare-const s_{sym} Bool)")
        lines.append(f"(declare-const v_{sym} String)")
        lines.append(f"(assert (=> s_{sym} p_{sym}))")
    return "\n".join(lines)


def cel_has(field: str) -> str:
    return f"p_{field.replace('.', '_')}"


def cel_eq(field: str, val: str) -> str:
    sym = field.replace(".", "_")
    return f"(and s_{sym} (= v_{sym} {smt_str(val)}))"


def cel_neq_buggy(field: str, val: str) -> str:
    """Live condition.rs:267-278 `!=`: false on both None and Some(Present)."""
    sym = field.replace(".", "_")
    return f"(and s_{sym} (not (= v_{sym} {smt_str(val)})))"


def cel_not_eq_exact(field: str, val: str) -> str:
    """Exact repaired `!(f == val)`: true on None, Some(Present), and Some(Str != val)."""
    return f"(not {cel_eq(field, val)})"


def cel_contains(field: str, sub: str) -> str:
    sym = field.replace(".", "_")
    return f"(and s_{sym} (str.contains v_{sym} {smt_str(sub)}))"


def cel_startswith(field: str, prefix: str) -> str:
    sym = field.replace(".", "_")
    return f"(and s_{sym} (str.prefixof {smt_str(prefix)} v_{sym}))"


def cel_endswith(field: str, suffix: str) -> str:
    sym = field.replace(".", "_")
    return f"(and s_{sym} (str.suffixof {smt_str(suffix)} v_{sym}))"


def sigma_selection(spec: dict[str, list[str]]) -> str:
    conj = []
    for field, vals in spec.items():
        if len(vals) == 1:
            conj.append(cel_eq(field, vals[0]))
        else:
            conj.append("(or " + " ".join(cel_eq(field, v) for v in vals) + ")")
    return conj[0] if len(conj) == 1 else "(and " + " ".join(conj) + ")"


def sigma_neg_buggy(spec: dict[str, list[str]]) -> str:
    """Live sigma.rs:103-114, 200-219: fails on None (B1a) and Present (B1b)."""
    disj = []
    for field, vals in spec.items():
        if len(vals) == 1:
            disj.append(cel_neq_buggy(field, vals[0]))
        else:
            disj.append("(and " + " ".join(cel_neq_buggy(field, v) for v in vals) + ")")
    return disj[0] if len(disj) == 1 else "(or " + " ".join(disj) + ")"


def sigma_neg_nothas(spec: dict[str, list[str]]) -> str:
    """Naive `(!has(f) || (f != v1 && ...))`: fixes None (B1a), FAILS on Present (B1b)."""
    disj = []
    for field, vals in spec.items():
        if len(vals) == 1:
            neq = cel_neq_buggy(field, vals[0])
        else:
            neq = "(and " + " ".join(cel_neq_buggy(field, v) for v in vals) + ")"
        disj.append(f"(or (not {cel_has(field)}) {neq})")
    return disj[0] if len(disj) == 1 else "(or " + " ".join(disj) + ")"


def sigma_neg_fixed(spec: dict[str, list[str]]) -> str:
    """Exact repair `(!(f == v1) && !(f == v2) && ...)`: universally sound across all 3 states."""
    disj = []
    for field, vals in spec.items():
        if len(vals) == 1:
            disj.append(cel_not_eq_exact(field, vals[0]))
        else:
            disj.append("(and " + " ".join(cel_not_eq_exact(field, v) for v in vals) + ")")
    return disj[0] if len(disj) == 1 else "(or " + " ".join(disj) + ")"


def verify_sigma_b1(z3_bin: str) -> dict:
    # 1. Minimal rule: guard={tcp.port: 443}, sel={http.method: GET}
    f1 = ["tcp.port", "http.method"]
    g1 = {"tcp.port": ["443"]}
    s1 = {"http.method": ["GET"]}
    ideal1 = f"(and {sigma_selection(g1)} (not {sigma_selection(s1)}))"
    buggy1 = f"(and {sigma_selection(g1)} {sigma_neg_buggy(s1)})"
    nothas1 = f"(and {sigma_selection(g1)} {sigma_neg_nothas(s1)})"
    fixed1 = f"(and {sigma_selection(g1)} {sigma_neg_fixed(s1)})"

    # B1a witness (force missing field p_http_method = false)
    st_b1a, ms_b1a, out_b1a = run_z3(
        z3_bin,
        f"(set-logic QF_S)\n{field_decls_3state(f1)}\n"
        f"(assert (not p_http_method))\n"
        f"(assert (distinct {ideal1} {buggy1}))\n(check-sat)\n(get-model)\n",
    )
    assert st_b1a == "sat", f"Expected SAT B1a witness, got {st_b1a}"

    # B1b witness against naive `!has(f) || f != v` (auto-synthesizes p=true, s=false!)
    st_b1b, ms_b1b, out_b1b = run_z3(
        z3_bin,
        f"(set-logic QF_S)\n{field_decls_3state(f1)}\n"
        f"(assert (distinct {ideal1} {nothas1}))\n(check-sat)\n(get-model)\n",
    )
    assert st_b1b == "sat", f"Expected SAT B1b witness refuting !has||!=, got {st_b1b}"
    model_b1b = parse_model_values(out_b1b)
    assert model_b1b.get("p_http_method") == "true" and model_b1b.get("s_http_method") == "false", (
        f"Expected Present-state witness (p=true, s=false), got {model_b1b}"
    )

    # Universal soundness of exact `!(f == v)` repair on minimal rule (UNSAT)
    st_fix1, ms_fix1, _ = run_z3(
        z3_bin,
        f"(set-logic QF_S)\n{field_decls_3state(f1)}\n"
        f"(assert (distinct {ideal1} {fixed1}))\n(check-sat)\n",
    )
    assert st_fix1 == "unsat", f"Expected UNSAT for exact repair on minimal rule, got {st_fix1}"

    # 2. Live security_rule_profile/tests.rs:58 rule
    f2 = ["tcp.port", "http.host", "http.method"]
    g2 = {"tcp.port": ["443"]}
    s2 = {"http.host": ["approved.example"], "http.method": ["GET", "POST"]}
    ideal2 = f"(and {sigma_selection(g2)} (not {sigma_selection(s2)}))"
    buggy2 = f"(and {sigma_selection(g2)} {sigma_neg_buggy(s2)})"
    nothas2 = f"(and {sigma_selection(g2)} {sigma_neg_nothas(s2)})"
    fixed2 = f"(and {sigma_selection(g2)} {sigma_neg_fixed(s2)})"

    st_t58_buggy, ms_t58_buggy, out_t58_buggy = run_z3(
        z3_bin,
        f"(set-logic QF_S)\n{field_decls_3state(f2)}\n"
        f"(assert (distinct {ideal2} {buggy2}))\n(check-sat)\n(get-model)\n",
    )
    assert st_t58_buggy == "sat"

    st_t58_nothas, ms_t58_nothas, out_t58_nothas = run_z3(
        z3_bin,
        f"(set-logic QF_S)\n{field_decls_3state(f2)}\n"
        f"(assert (distinct {ideal2} {nothas2}))\n(check-sat)\n(get-model)\n",
    )
    assert st_t58_nothas == "sat"

    st_t58_fixed, ms_t58_fixed, _ = run_z3(
        z3_bin,
        f"(set-logic QF_S)\n{field_decls_3state(f2)}\n"
        f"(assert (distinct {ideal2} {fixed2}))\n(check-sat)\n",
    )
    assert st_t58_fixed == "unsat"

    # 3. Monotone impossibility in current condition.rs (without unary `!`)
    smt_imp = f"""(set-logic QF_S)
{field_decls_3state(["http.method"])}
(declare-const a_pii Bool)
(assert (=> (not s_http_method) (not a_pii)))
(assert (not p_http_method))
(assert (or {cel_has("http.method")}
            {cel_eq("http.method", "GET")}
            {cel_neq_buggy("http.method", "GET")}
            {cel_contains("http.method", "G")}
            {cel_startswith("http.method", "G")}
            {cel_endswith("http.method", "T")}
            a_pii))
(check-sat)
"""
    st_imp, ms_imp, _ = run_z3(z3_bin, smt_imp)
    assert st_imp == "unsat"

    return {
        "minimal_b1a_missing_witness": {
            "status": st_b1a,
            "latency_ms": round(ms_b1a, 2),
            "model": parse_model_values(out_b1a),
        },
        "minimal_b1b_present_refutes_nothas": {
            "status": st_b1b,
            "latency_ms": round(ms_b1b, 2),
            "model": model_b1b,
        },
        "minimal_exact_fix_3state": {
            "status": st_fix1,
            "latency_ms": round(ms_fix1, 2),
        },
        "tests_rs_58_buggy_witness": {
            "status": st_t58_buggy,
            "latency_ms": round(ms_t58_buggy, 2),
            "model": parse_model_values(out_t58_buggy),
        },
        "tests_rs_58_nothas_refuted": {
            "status": st_t58_nothas,
            "latency_ms": round(ms_t58_nothas, 2),
            "model": parse_model_values(out_t58_nothas),
        },
        "tests_rs_58_exact_fix_3state": {
            "status": st_t58_fixed,
            "latency_ms": round(ms_t58_fixed, 2),
        },
        "current_condition_rs_monotone_impossibility": {
            "status": st_imp,
            "latency_ms": round(ms_imp, 2),
        },
    }


def verify_cel_dnf_qfs(z3_bin: str) -> dict:
    """Verify AST vs. DNF equivalence in QF_S over rich string-method formulas,
    plus mutant M1 kill (swapping &&/|| precedence yields SAT counterexample)."""
    fields = ["http.host", "http.path", "http.method", "tcp.port"]
    a = cel_endswith("http.host", ".example.com")
    b = cel_startswith("http.path", "/api/v1/")
    c = cel_contains("http.path", "admin")
    d = cel_not_eq_exact("http.method", "GET")
    e = cel_eq("tcp.port", "443")

    ast = f"(and (or {a} {b}) (or {c} (and {d} {e})))"
    dnf = (
        f"(or (and {a} {c}) (and {a} {d} {e}) "
        f"(and {b} {c}) (and {b} {d} {e}))"
    )
    st_eq, ms_eq, _ = run_z3(
        z3_bin,
        f"(set-logic QF_S)\n{field_decls_3state(fields)}\n"
        f"(assert (distinct {ast} {dnf}))\n(check-sat)\n",
    )
    assert st_eq == "unsat", f"AST vs DNF QF_S mismatch: {st_eq}"

    # Mutant M1 in QF_S: swapping &&/|| precedence (`a || b && c` parsed as `(a || b) && c`)
    prec_good = f"(or {a} (and {b} {e}))"
    prec_m1 = f"(and (or {a} {b}) {e})"
    st_m1, ms_m1, out_m1 = run_z3(
        z3_bin,
        f"(set-logic QF_S)\n{field_decls_3state(fields)}\n"
        f"(assert (distinct {prec_good} {prec_m1}))\n(check-sat)\n(get-model)\n",
    )
    assert st_m1 == "sat", "Expected M1 precedence swap to be caught by Z3"

    return {
        "ast_vs_dnf_string_methods_equiv": {
            "status": st_eq,
            "latency_ms": round(ms_eq, 2),
        },
        "mutant_M1_precedence_swap_killed": {
            "status": st_m1,
            "latency_ms": round(ms_m1, 2),
            "witness": parse_model_values(out_m1),
        },
    }


def benchmark_rt4_queries(z3_bin: str) -> dict:
    """Shadowing, subsumption, and MUC benchmarks over 3-state QF_S rules."""
    fields = ["http.host", "http.method", "http.path", "tcp.port", "process.command"]
    decls = field_decls_3state(fields)
    results = {}

    def rule_expr(i: int) -> tuple[str, str]:
        host = f"svc-{i % 7}.corp.internal"
        pref = f"/v{(i % 3) + 1}/api/"
        port = "443" if i % 2 == 0 else "8443"
        method = ["GET", "POST", "DELETE", "PUT"][i % 4]
        if i % 4 == 0:
            expr = f"(and {cel_eq('http.host', host)} {cel_eq('http.method', method)})"
        elif i % 4 == 1:
            expr = f"(and {cel_endswith('http.host', '.corp.internal')} {cel_startswith('http.path', pref)} {cel_eq('tcp.port', port)})"
        elif i % 4 == 2:
            expr = f"(and {cel_contains('process.command', 'curl')} {cel_not_eq_exact('http.method', 'GET')})"
        else:
            expr = f"(and {cel_eq('http.host', host)} {cel_eq('tcp.port', port)})"
        act = ["block", "ask", "allow"][i % 3]
        return act, expr

    for n in (10, 20, 50):
        rules = [rule_expr(i) for i in range(n)]
        lines = ["(set-logic QF_S)", decls]
        for i, (_, ex) in enumerate(rules):
            lines.append(f"(define-fun R_{i} () Bool {ex})")
        for k in range(n):
            lines.append("(push)")
            if k == 0:
                lines.append(f"(assert R_{k})")
            else:
                earlier = " ".join(f"R_{j}" for j in range(k))
                lines.append(f"(assert (and R_{k} (not (or {earlier}))))")
            lines.append("(check-sat)")
            lines.append("(pop)")
        _, shadow_ms, shadow_out = run_z3(z3_bin, "\n".join(lines), timeout_s=60.0)
        statuses = [ln.strip() for ln in shadow_out.splitlines() if ln.strip() in ("sat", "unsat", "unknown")]
        dead = [i for i, s in enumerate(statuses) if s == "unsat"]

        corp = f"(and {cel_endswith('http.host', '.corp.internal')} {cel_eq('tcp.port', '443')})"
        user = f"(and {cel_eq('http.host', 'svc-1.corp.internal')} {cel_eq('tcp.port', '443')} {cel_eq('http.method', 'GET')})"
        sub_st, sub_ms, _ = run_z3(z3_bin, f"(set-logic QF_S)\n{decls}\n(assert (and {user} (not {corp})))\n(check-sat)\n")
        assert sub_st == "unsat"

        muc_lines = ["(set-option :produce-unsat-cores true)", "(set-logic QF_S)", decls]
        for i, (act, ex) in enumerate(rules[: min(n, 20)]):
            muc_lines.append(f"(assert (! {ex} :named rule_{i}_{act}))")
        muc_lines.append(f"(assert (! (not {cel_eq('http.host', 'svc-0.corp.internal')}) :named corp_deny_svc0))")
        muc_lines.append("(check-sat)")
        muc_lines.append("(get-unsat-core)")
        muc_st, muc_ms, muc_out = run_z3(z3_bin, "\n".join(muc_lines))
        assert muc_st == "unsat"
        core = next((ln.strip() for ln in muc_out.splitlines() if ln.strip().startswith("(")), "")
        results[f"n_{n}"] = {
            "n_rules": n,
            "shadow_total_ms": round(shadow_ms, 2),
            "per_rule_ms": round(shadow_ms / n, 2),
            "dead_rules": dead,
            "subsumption_ms": round(sub_ms, 2),
            "muc_ms": round(muc_ms, 2),
            "muc_core": core,
        }
    return results


def main() -> int:
    z3_bin = find_z3_binary()
    ver = subprocess.run([z3_bin, "--version"], stdout=subprocess.PIPE, text=True, check=True).stdout.strip()
    summary = {
        "z3_binary": z3_bin,
        "z3_version": ver,
        "sigma_b1_3state": verify_sigma_b1(z3_bin),
        "cel_dnf_qfs": verify_cel_dnf_qfs(z3_bin),
        "rt4_benchmarks": benchmark_rt4_queries(z3_bin),
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
