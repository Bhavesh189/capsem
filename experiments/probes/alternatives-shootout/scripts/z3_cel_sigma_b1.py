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

"""Direct Z3 4.16.0 (QF_S) solver for Capsem's 3-valued CEL + Sigma compiler.

Covers:
  1. Synthesizing minimal counterexamples exposing Live Bug B1 in
     crates/capsem-config/src/security_rule_profile/sigma.rs + condition.rs
     (Sigma `not <selection>` missing-field Kleene bypass).
  2. Proving monotone positive impossibility in current condition.rs (without `!`).
  3. Verifying (`UNSAT`) the repaired encoding `(!has(f) || f != v)` across all
     partial field valuations (single-field, sequence, and multi-field rules).
  4. Benchmarking dead-rule shadowing, policy subsumption, overlap, and minimal
     UNSAT core (MUC) latency across 10-, 20-, and 50-rule policies for Yale Track 2.
"""

from __future__ import annotations

import json
import os
import pathlib
import re
import shutil
import statistics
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
    escaped = s.replace('"', '""')
    return f'"{escaped}"'


def field_decls(fields: list[str]) -> str:
    decls = []
    for f in fields:
        sym = f.replace(".", "_")
        decls.append(f"(declare-const p_{sym} Bool)")
        decls.append(f"(declare-const v_{sym} String)")
    return "\n".join(decls)


def cel_eq(field: str, val: str) -> str:
    sym = field.replace(".", "_")
    return f"(and p_{sym} (= v_{sym} {smt_str(val)}))"


def cel_neq_buggy(field: str, val: str) -> str:
    """Actual condition.rs:267-278 behavior: returns false when field is None."""
    sym = field.replace(".", "_")
    return f"(and p_{sym} (not (= v_{sym} {smt_str(val)})))"


def cel_neq_fixed(field: str, val: str) -> str:
    """Repaired `(!has(f) || f != val)` behavior for Sigma negation."""
    sym = field.replace(".", "_")
    return f"(or (not p_{sym}) (not (= v_{sym} {smt_str(val)})))"


def cel_has(field: str) -> str:
    sym = field.replace(".", "_")
    return f"p_{sym}"


def cel_contains(field: str, sub: str) -> str:
    sym = field.replace(".", "_")
    return f"(and p_{sym} (str.contains v_{sym} {smt_str(sub)}))"


def cel_startswith(field: str, prefix: str) -> str:
    sym = field.replace(".", "_")
    return f"(and p_{sym} (str.prefixof {smt_str(prefix)} v_{sym}))"


def cel_endswith(field: str, suffix: str) -> str:
    sym = field.replace(".", "_")
    return f"(and p_{sym} (str.suffixof {smt_str(suffix)} v_{sym}))"


def sigma_selection(spec: dict[str, list[str]]) -> str:
    """Exact 2-valued Sigma semantics over partial fields: Option<String>."""
    conj = []
    for field, vals in spec.items():
        if len(vals) == 1:
            conj.append(cel_eq(field, vals[0]))
        else:
            conj.append("(or " + " ".join(cel_eq(field, v) for v in vals) + ")")
    return conj[0] if len(conj) == 1 else "(and " + " ".join(conj) + ")"


def sigma_neg_buggy(spec: dict[str, list[str]]) -> str:
    """Actual sigma.rs:103-114, 200-219 negated selection compilation."""
    disj = []
    for field, vals in spec.items():
        if len(vals) == 1:
            disj.append(cel_neq_buggy(field, vals[0]))
        else:
            disj.append("(and " + " ".join(cel_neq_buggy(field, v) for v in vals) + ")")
    return disj[0] if len(disj) == 1 else "(or " + " ".join(disj) + ")"


def sigma_neg_fixed(spec: dict[str, list[str]]) -> str:
    """Repaired Sigma negation: (!has(f) || (f != v1 && ...)) per selection field."""
    disj = []
    for field, vals in spec.items():
        sym = field.replace(".", "_")
        if len(vals) == 1:
            disj.append(cel_neq_fixed(field, vals[0]))
        else:
            all_neq = "(and " + " ".join(cel_neq_buggy(field, v) for v in vals) + ")"
            disj.append(f"(or (not p_{sym}) {all_neq})")
    return disj[0] if len(disj) == 1 else "(or " + " ".join(disj) + ")"


def check_b1_probes(z3_bin: str) -> dict:
    # Probe 1: Minimal single-field B1 counterexample
    fields_1 = ["tcp.port", "http.method"]
    guard_1 = {"tcp.port": ["443"]}
    sel_1 = {"http.method": ["GET"]}
    ideal_1 = f"(and {sigma_selection(guard_1)} (not {sigma_selection(sel_1)}))"
    buggy_1 = f"(and {sigma_selection(guard_1)} {sigma_neg_buggy(sel_1)})"
    fixed_1 = f"(and {sigma_selection(guard_1)} {sigma_neg_fixed(sel_1)})"

    smt_b1_min = f"""(set-logic QF_S)
{field_decls(fields_1)}
(assert (distinct {ideal_1} {buggy_1}))
(check-sat)
(get-model)
"""
    st1, ms1, out1 = run_z3(z3_bin, smt_b1_min)
    assert st1 == "sat", f"Expected SAT witness for minimal B1, got {st1}: {out1}"
    model1 = parse_model_values(out1)

    smt_fix_min = f"""(set-logic QF_S)
{field_decls(fields_1)}
(assert (distinct {ideal_1} {fixed_1}))
(check-sat)
"""
    st1_fix, ms1_fix, out1_fix = run_z3(z3_bin, smt_fix_min)
    assert st1_fix == "unsat", f"Expected UNSAT for repaired minimal rule, got {st1_fix}: {out1_fix}"

    # Probe 2: Live security_rule_profile/tests.rs:58 rule
    fields_2 = ["tcp.port", "http.host", "http.method"]
    guard_2 = {"tcp.port": ["443"]}
    sel_2 = {"http.host": ["approved.example"], "http.method": ["GET", "POST"]}
    ideal_2 = f"(and {sigma_selection(guard_2)} (not {sigma_selection(sel_2)}))"
    buggy_2 = f"(and {sigma_selection(guard_2)} {sigma_neg_buggy(sel_2)})"
    fixed_2 = f"(and {sigma_selection(guard_2)} {sigma_neg_fixed(sel_2)})"

    smt_b1_test = f"""(set-logic QF_S)
{field_decls(fields_2)}
(assert (distinct {ideal_2} {buggy_2}))
(check-sat)
(get-model)
"""
    st2, ms2, out2 = run_z3(z3_bin, smt_b1_test)
    assert st2 == "sat", f"Expected SAT witness for tests.rs:58 rule, got {st2}: {out2}"
    model2 = parse_model_values(out2)

    smt_fix_test = f"""(set-logic QF_S)
{field_decls(fields_2)}
(assert (distinct {ideal_2} {fixed_2}))
(check-sat)
"""
    st2_fix, ms2_fix, out2_fix = run_z3(z3_bin, smt_fix_test)
    assert st2_fix == "unsat", f"Expected UNSAT for repaired tests.rs:58 rule, got {st2_fix}: {out2_fix}"

    # Probe 3: Impossibility proof in current condition.rs (without unary negation `!`)
    # Any positive boolean combination of condition.rs atoms over field `f` evaluates
    # to `false` when `p_f == false`, because every current ConditionAtom yields `false`
    # on None and DNF (`||` of `&&`) is monotone.
    smt_impossibility = """(set-logic QF_S)
(declare-const p_http_method Bool)
(declare-const v_http_method String)
(declare-const a_has Bool)
(declare-const a_eq Bool)
(declare-const a_neq Bool)
(declare-const a_contains Bool)
(declare-const a_starts Bool)
(declare-const a_ends Bool)
(declare-const a_pii Bool)
(assert (= a_has p_http_method))
(assert (= a_eq (and p_http_method (= v_http_method "GET"))))
(assert (= a_neq (and p_http_method (not (= v_http_method "GET")))))
(assert (= a_contains (and p_http_method (str.contains v_http_method "GET"))))
(assert (= a_starts (and p_http_method (str.prefixof "G" v_http_method))))
(assert (= a_ends (and p_http_method (str.suffixof "T" v_http_method))))
(assert (=> (not p_http_method) (not a_pii)))
; Any disjunction of conjunctions of a_* must be false when p_http_method is false:
(assert (not p_http_method))
(assert (or a_has a_eq a_neq a_contains a_starts a_ends a_pii))
(check-sat)
"""
    st3, ms3, out3 = run_z3(z3_bin, smt_impossibility)
    assert st3 == "unsat", f"Expected UNSAT for monotone impossibility, got {st3}: {out3}"

    return {
        "minimal_b1_witness": {
            "status": st1,
            "latency_ms": round(ms1, 2),
            "model": model1,
        },
        "minimal_b1_repaired": {
            "status": st1_fix,
            "latency_ms": round(ms1_fix, 2),
        },
        "tests_rs_58_b1_witness": {
            "status": st2,
            "latency_ms": round(ms2, 2),
            "model": model2,
        },
        "tests_rs_58_b1_repaired": {
            "status": st2_fix,
            "latency_ms": round(ms2_fix, 2),
        },
        "current_condition_rs_monotone_impossibility": {
            "status": st3,
            "latency_ms": round(ms3, 2),
        },
    }


def make_synthetic_rule_expr(idx: int) -> tuple[str, str]:
    """Generate realistic Capsem CEL rule expressions over shared event fields."""
    host = f"svc-{idx % 7}.corp.internal"
    path_prefix = f"/v{(idx % 3) + 1}/api/"
    port = str(443 if idx % 2 == 0 else 8443)
    method = ["GET", "POST", "DELETE", "PUT"][idx % 4]
    if idx % 5 == 0:
        # Deliberately shadowed by earlier identical-host exact rule when idx >= 10
        expr = f"(and {cel_eq('http.host', host)} {cel_eq('http.method', method)})"
    elif idx % 5 == 1:
        expr = (
            f"(and {cel_endswith('http.host', '.corp.internal')} "
            f"{cel_startswith('http.path', path_prefix)} {cel_eq('tcp.port', port)})"
        )
    elif idx % 5 == 2:
        expr = (
            f"(and {cel_contains('process.command', 'curl')} "
            f"{cel_neq_buggy('http.method', 'GET')})"
        )
    elif idx % 5 == 3:
        expr = f"(and {cel_has('file.export.path')} {cel_contains('file.export.path', '.env')})"
    else:
        expr = f"(and {cel_eq('http.host', host)} {cel_eq('tcp.port', port)})"
    action = "block" if idx % 3 == 0 else ("ask" if idx % 3 == 1 else "allow")
    return action, expr


def benchmark_policy_queries(z3_bin: str) -> dict:
    fields = [
        "http.host",
        "http.method",
        "http.path",
        "tcp.port",
        "process.command",
        "file.export.path",
    ]
    decls = field_decls(fields)
    results = {}

    for n_rules in (10, 20, 50):
        rules = [make_synthetic_rule_expr(i) for i in range(n_rules)]

        # 1. Dead-rule / priority-shadowing check for all rules R_0 .. R_{n-1}
        # Combined incremental push/pop SMT-LIB script
        dead_smt = [f"(set-logic QF_S)", decls]
        for i, (_, expr) in enumerate(rules):
            dead_smt.append(f"(define-fun R_{i} () Bool {expr})")
        for k in range(n_rules):
            dead_smt.append("(push)")
            if k == 0:
                dead_smt.append(f"(assert R_{k})")
            else:
                earlier = " ".join(f"R_{j}" for j in range(k))
                dead_smt.append(f"(assert (and R_{k} (not (or {earlier}))))")
            dead_smt.append("(check-sat)")
            dead_smt.append("(pop)")
        _, total_dead_ms, out_dead = run_z3(z3_bin, "\n".join(dead_smt), timeout_s=60.0)
        statuses = [ln.strip() for ln in out_dead.splitlines() if ln.strip() in ("sat", "unsat", "unknown")]
        dead_indices = [i for i, s in enumerate(statuses) if s == "unsat"]

        # 2. Subsumption check: does corp rule `http.host.endsWith(".corp.internal") && tcp.port == "443"`
        # subsume user allow rule `http.host == "svc-1.corp.internal" && tcp.port == "443" && http.method == "GET"`?
        corp = f"(and {cel_endswith('http.host', '.corp.internal')} {cel_eq('tcp.port', '443')})"
        user = (
            f"(and {cel_eq('http.host', 'svc-1.corp.internal')} "
            f"{cel_eq('tcp.port', '443')} {cel_eq('http.method', 'GET')})"
        )
        sub_smt = f"(set-logic QF_S)\n{decls}\n(assert (and {user} (not {corp})))\n(check-sat)\n"
        sub_st, sub_ms, _ = run_z3(z3_bin, sub_smt)
        assert sub_st == "unsat"

        # 3. Conflict overlap check across Allow vs Block rules + Minimal UNSAT Core (MUC)
        muc_smt = [
            "(set-option :produce-unsat-cores true)",
            "(set-logic QF_S)",
            decls,
        ]
        for i, (act, expr) in enumerate(rules[: min(n_rules, 20)]):
            muc_smt.append(f"(assert (! {expr} :named rule_{i}_{act}))")
        # Conjoin an incompatible corp lock constraint to extract minimal unsat core
        muc_smt.append(f'(assert (! (not {cel_eq("http.host", "svc-0.corp.internal")}) :named corp_deny_svc0))')
        muc_smt.append("(check-sat)")
        muc_smt.append("(get-unsat-core)")
        muc_st, muc_ms, muc_out = run_z3(z3_bin, "\n".join(muc_smt))
        core_line = ""
        for ln in muc_out.splitlines():
            if ln.strip().startswith("("):
                core_line = ln.strip()
        results[f"n_{n_rules}"] = {
            "n_rules": n_rules,
            "all_rules_shadow_check_total_ms": round(total_dead_ms, 2),
            "per_rule_avg_ms": round(total_dead_ms / n_rules, 2),
            "dead_rule_indices": dead_indices,
            "subsumption_query_ms": round(sub_ms, 2),
            "muc_status": muc_st,
            "muc_query_ms": round(muc_ms, 2),
            "muc_core": core_line,
        }
    return results


def main() -> int:
    z3_bin = find_z3_binary()
    ver_proc = subprocess.run([z3_bin, "--version"], stdout=subprocess.PIPE, text=True, check=True)
    z3_version = ver_proc.stdout.strip()

    b1 = check_b1_probes(z3_bin)
    bench = benchmark_policy_queries(z3_bin)

    summary = {
        "z3_binary": z3_bin,
        "z3_version": z3_version,
        "b1_probes": b1,
        "rt4_policy_benchmarks": bench,
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
