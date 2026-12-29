#!/usr/bin/env bash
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

# End-to-end verification gate for the Capsem Z3 static policy linter pilot:
#   1. Python syntax check & full unit/negative-control/live-profile unittest suite (0 skipped)
#   2. Live Capsem upstream-main profile scan + latency & findings report
#   3. Live Rust capsem-config witness parity test against unmodified Capsem source
#   4. External-safety hygiene check across pilots/z3-policy-linter
#
# Usage:
#   ./scripts/check.sh
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

for d in "$HOME/.cargo/bin" "$HOME/.local/bin"; do
  if [ -d "$d" ] && [[ ":$PATH:" != *":$d:"* ]]; then
    export PATH="$d:$PATH"
  fi
done
if [ -d "$HOME/.cache/fv-tools/verus/verus-x86-linux" ] && ! command -v z3 >/dev/null 2>&1; then
  export PATH="$PATH:$HOME/.cache/fv-tools/verus/verus-x86-linux"
fi

require_cmd() {
  if ! command -v "$1" >/dev/null 2>&1; then
    echo "ERROR: required command '$1' not found in PATH" >&2
    exit 1
  fi
}

require_cmd python3
require_cmd z3
require_cmd cargo

CAPSEM_ROOT="${CAPSEM_ROOT:-}"
if [ -z "$CAPSEM_ROOT" ]; then
  for cand in \
    "$ROOT/../../../capsem" \
    "$ROOT/../../../../capsem" \
    "$ROOT/../../../../../capsem" \
    "$HOME/.cache/fv-tools/capsem-unmodified-head" \
    "$HOME/capsem"; do
    if [ -d "$cand/crates/capsem-config" ]; then
      CAPSEM_ROOT="$(cd "$cand" && pwd)"
      break
    fi
  done
fi
if [ -z "$CAPSEM_ROOT" ] || [ ! -d "$CAPSEM_ROOT/crates/capsem-config" ]; then
  echo "ERROR: Could not locate Capsem checkout; set CAPSEM_ROOT=/path/to/capsem" >&2
  exit 1
fi

CAPSEM_REF="${CAPSEM_REF:-}"
if [ -z "$CAPSEM_REF" ]; then
  if git -C "$CAPSEM_ROOT" rev-parse --verify upstream-main >/dev/null 2>&1; then
    CAPSEM_REF="upstream-main"
  else
    CAPSEM_REF="HEAD"
  fi
fi

CACHE_BASE="${HOME}/.cache/fv-tools/z3-policy-linter-cache"
mkdir -p "$CACHE_BASE"
DETACHED_WT=""
cleanup() {
  if [ -n "$DETACHED_WT" ] && [ -d "$DETACHED_WT" ]; then
    git -C "$CAPSEM_ROOT" worktree remove --force "$DETACHED_WT" >/dev/null 2>&1 || rm -rf "$DETACHED_WT"
    git -C "$CAPSEM_ROOT" worktree prune >/dev/null 2>&1 || true
  fi
}
trap cleanup EXIT

CAPSEM_SRC="$CAPSEM_ROOT"
if [ -e "$CAPSEM_ROOT/.git" ]; then
  DETACHED_WT="$CACHE_BASE/capsem-wt"
  if [ -d "$DETACHED_WT" ]; then
    git -C "$CAPSEM_ROOT" worktree remove --force "$DETACHED_WT" >/dev/null 2>&1 || rm -rf "$DETACHED_WT"
    git -C "$CAPSEM_ROOT" worktree prune >/dev/null 2>&1 || true
  fi
  git -C "$CAPSEM_ROOT" worktree add --detach --quiet "$DETACHED_WT" "$CAPSEM_REF"
  CAPSEM_SRC="$DETACHED_WT"
fi
echo "Using CAPSEM_SRC=$CAPSEM_SRC ($CAPSEM_REF @ $(git -C "$CAPSEM_SRC" rev-parse --short=12 HEAD))"
echo "Using Z3=$(z3 --version)"

export PYTHONPATH="$ROOT${PYTHONPATH:+:$PYTHONPATH}"
export CAPSEM_ROOT="$CAPSEM_SRC"
export CAPSEM_REF="HEAD"

echo "=== [1/4] Python compilation & full unit/negative-control/profile test suite ==="
python3 -m py_compile \
  "$ROOT/z3_policy_linter/__init__.py" \
  "$ROOT/z3_policy_linter/cel.py" \
  "$ROOT/z3_policy_linter/smt.py" \
  "$ROOT/z3_policy_linter/model.py" \
  "$ROOT/z3_policy_linter/linter.py" \
  "$ROOT/z3_policy_linter/cli.py" \
  "$ROOT/tests/test_cel_semantics.py" \
  "$ROOT/tests/test_linter_controls.py" \
  "$ROOT/tests/test_capsem_profiles.py"

TEST_LOG="$CACHE_BASE/unittest.log"
python3 -m unittest discover -s "$ROOT/tests" -v 2>&1 | tee "$TEST_LOG"
if grep -Eqi '(skipped|SKIP)' "$TEST_LOG" || ! grep -Eq '^OK$' "$TEST_LOG"; then
  echo "FAIL: expected all unit tests to pass with 0 skipped" >&2
  exit 1
fi

echo "=== [2/4] Live Capsem upstream-main profile scan ==="
SCAN_JSON="$CACHE_BASE/capsem_scan.json"
python3 -m z3_policy_linter.cli --capsem-root "$CAPSEM_SRC" --capsem-ref HEAD
python3 -m z3_policy_linter.cli --capsem-root "$CAPSEM_SRC" --capsem-ref HEAD --json > "$SCAN_JSON"

echo "=== [3/4] Rust capsem-config differential witness parity ==="
WITNESS_JSON="$CACHE_BASE/witness_bundle.json"
python3 - "$CAPSEM_SRC" "$WITNESS_JSON" <<'PY'
import json
import pathlib
import sys

from z3_policy_linter.cel import compile_condition
from z3_policy_linter.linter import lint_settings_and_rules
from z3_policy_linter.model import RuleSource, SecurityRuleProfile
from z3_policy_linter.smt import (
    field_decls_3state,
    find_z3_binary,
    model_to_policy_event,
    parse_z3_model,
    run_z3_smt2,
)

capsem_src = pathlib.Path(sys.argv[1])
out_path = pathlib.Path(sys.argv[2])
z3 = find_z3_binary()

builtin_toml = (capsem_src / "crates/capsem-config/src/default_provider_rules.toml").read_text(encoding="utf-8")
builtin_prof = SecurityRuleProfile.from_toml_str(builtin_toml)

rule_witnesses = []
for raw in builtin_prof.extract_raw_rules(RuleSource.BUILTIN_DEFAULT):
    cond = compile_condition(raw.condition_raw)
    smt2 = (
        "(set-logic QF_S)\n"
        + field_decls_3state(cond.fields)
        + f"\n(assert {cond.to_smt()})\n(check-sat)\n(get-model)\n"
    )
    res = run_z3_smt2(z3, smt2)
    assert res.status == "sat", f"Expected SAT for {raw.rule_id}"
    ev = model_to_policy_event(parse_z3_model(res.stdout), cond.fields)
    rule_witnesses.append({"rule_id": raw.rule_id, "condition": raw.condition_raw, "event": ev})

enf_toml = (capsem_src / "tests/fixtures/config/security-rule-profile/enforcement.toml").read_text(encoding="utf-8")
c_rogue = compile_condition('model.provider == "openai" && http.host != "api.openai.com"')
res_rogue = run_z3_smt2(
    z3,
    "(set-logic QF_S)\n"
    + field_decls_3state(c_rogue.fields)
    + f"\n(assert {c_rogue.to_smt()})\n(check-sat)\n(get-model)\n",
)
assert res_rogue.status == "sat"
rogue_event = model_to_policy_event(parse_z3_model(res_rogue.stdout), c_rogue.fields)

det_yaml = (capsem_src / "tests/fixtures/config/security-rule-profile/detection.yaml").read_text(encoding="utf-8")
det_rep = lint_settings_and_rules(sigma_yaml=det_yaml)
sigma_f = next(f for f in det_rep.findings if f.code == "SIGMA_NEGATION_FAIL_OPEN")
assert sigma_f.witness_event is not None

parse_cases = []
for cond_str, expected in [
    ('http.host == "api.openai.com"', True),
    ('http.host.matches("(^|.*\\\\.)evil\\\\.example$")', True),
    ('file.export.content.contains_pii()', True),
    ('has(mcp.tool_call.name) && mcp.tool_call.name != "drop"', True),
    ('!has(http.host)', False),
    ('http.unknown == "x"', False),
    ('unknown.root == "x"', False),
]:
    ok = True
    try:
        compile_condition(cond_str)
    except Exception:
        ok = False
    assert ok == expected, f"Python parse mismatch for {cond_str}"
    parse_cases.append({"condition": cond_str, "should_compile": expected})

bundle = {
    "rule_witnesses": rule_witnesses,
    "enforcement_shadow_witness": {
        "fixture_toml": enf_toml,
        "event": rogue_event,
        "expected_winning_rule_id": "profiles.rules.ai_openai_model_api",
        "shadowed_rule_id": "profiles.rules.ai_openai_rogue_endpoint",
    },
    "sigma_fail_open_witness": sigma_f.witness_event,
    "parse_parity_cases": parse_cases,
}
out_path.write_text(json.dumps(bundle, indent=2), encoding="utf-8")
print(f"Wrote {len(rule_witnesses)} rule witnesses + shadow/sigma/parse parity cases to {out_path}")
PY

WORK_RUST="$CACHE_BASE/rust-diff-work"
rm -rf "$WORK_RUST"
mkdir -p "$WORK_RUST/src" "$WORK_RUST/tests"
cp "$ROOT/rust-differential/src/lib.rs" "$WORK_RUST/src/lib.rs"
cp "$ROOT/rust-differential/tests/witness_parity.rs" "$WORK_RUST/tests/witness_parity.rs"
cat > "$WORK_RUST/Cargo.toml" <<EOF
[package]
name = "z3-policy-linter-differential"
version = "0.1.0"
edition = "2021"
publish = false

[dependencies]
capsem-config = { path = "$CAPSEM_SRC/crates/capsem-config" }
serde = { version = "1", features = ["derive"] }
serde_json = "1"
EOF
if [ -f "$CAPSEM_SRC/Cargo.lock" ]; then
  cp "$CAPSEM_SRC/Cargo.lock" "$WORK_RUST/Cargo.lock"
fi

CARGO_LOG="$CACHE_BASE/cargo_diff.log"
CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$CACHE_BASE/target}" \
CAPSEM_SRC="$CAPSEM_SRC" \
Z3_WITNESSES_JSON="$WITNESS_JSON" \
  cargo test --offline --manifest-path "$WORK_RUST/Cargo.toml" -- --nocapture 2>&1 | tee "$CARGO_LOG"
if grep -Eq '[1-9][0-9]* ignored' "$CARGO_LOG" || ! grep -Eq 'test result: ok\. [1-9][0-9]* passed; 0 failed; 0 ignored' "$CARGO_LOG"; then
  echo "FAIL: Rust differential parity test failed or skipped tests" >&2
  exit 1
fi

echo "=== [4/4] External-safety hygiene check ==="
python3 - "$ROOT" <<'PY'
import pathlib, re, sys

root = pathlib.Path(sys.argv[1])
terms = [
    "bd" + "-[a-z0-9]+",
    "Re" + "fs:",
    "Con" + "versation:",
    "side" + "car://",
    "cap" + "sem-dev",
    "~/" + "Repos",
    "goo" + "gle3",
    "//" + "depot",
    r"\b" + "g" + "o/",
    "con" + "v:",
    "ptho" + "loniat",
]
pat = re.compile("(" + "|".join(terms) + ")")
hits = []
for p in sorted(root.rglob("*")):
    if not p.is_file():
        continue
    if "__pycache__" in p.parts or p.suffix == ".pyc":
        continue
    txt = p.read_text(encoding="utf-8", errors="ignore")
    for lineno, line in enumerate(txt.splitlines(), 1):
        m = pat.search(line)
        if m:
            hits.append(f"{p.relative_to(root)}:{lineno}: matched {m.group(1)!r}")
if hits:
    print("FAIL: external-safety hygiene violations:", file=sys.stderr)
    for h in hits:
        print("  -", h, file=sys.stderr)
    sys.exit(1)
print("OK: 0 external-safety hygiene findings")
PY

echo "ALL CHECKS PASSED."
