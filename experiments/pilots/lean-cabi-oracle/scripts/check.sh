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

# End-to-end reproducible verification & benchmark gate for the Compiled C-ABI
# Lean 4 Oracle (Tier A/B) and Capsem Policy-Field Drift Codegen (Tier C).
#
# Stages:
#   [1/6] Tier C byte-for-byte zero-drift codegen check + 3 negative drift mutants
#   [2/6] Anti-cheat Lean 4 proof gates, dual-toolchain builds (v4.36.0 + v4.33.1),
#         `#guard_msgs` axiom audits & external `leanexport` + `nanoda_bin` replay
#   [3/6] Native C-ABI library build (`libcapsem_lean_cabi.so` & `.a`) + baseline
#         subprocess oracles (`lean_oracle`, `cel_oracle`) for benchmarking
#   [4/6] Zero production Capsem Cargo.toml / Cargo.lock diff verification
#   [5/6] Live Rust `extern "C"` FFI differential proptest! (30,000 RuleDecision +
#         11,000 CEL/Sigma + Tier A exhaustive + Tier C 113-field reflection +
#         5 mutant kills + head-to-head subprocess vs. C-ABI benchmark, --release)
#   [6/6] Secondary `v4.33.1` C-ABI shared-library link & symbol check
#
# Keeps all build caches on disk under `~/.cache/fv-pilots/lean-cabi-oracle/`
# and leaves the sibling `capsem` tree untouched.
set -euo pipefail
exec </dev/null

PILOT_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
REPO_ROOT="$(cd "$PILOT_ROOT/../.." && pwd -P)"
GATE_PY="$REPO_ROOT/scripts/check_lean_proof_gates.py"

for d in "$HOME/.elan/bin" "$HOME/.cargo/bin" "$HOME/.local/bin"; do
  if [ -d "$d" ] && [[ ":$PATH:" != *":$d:"* ]]; then
    export PATH="$d:$PATH"
  fi
done

for cmd in elan lake lean cc ar cargo rustc python3 git; do
  if ! command -v "$cmd" >/dev/null 2>&1; then
    echo "ERROR: required command '$cmd' not found in PATH" >&2
    exit 1
  fi
done

CACHE_BASE="${LEAN_CABI_CACHE_BASE:-$HOME/.cache/fv-pilots/lean-cabi-oracle}"
CABI_BUILD_DIR="$CACHE_BASE/build-v436"
CABI_BUILD_V433_DIR="$CACHE_BASE/build-v433"
WORK_BRIDGE="$CACHE_BASE/rust-bridge-work"
CARGO_TARGET="${LEAN_CABI_CARGO_TARGET_DIR:-$CACHE_BASE/cargo-target}"
mkdir -p "$CACHE_BASE" "$CABI_BUILD_DIR" "$CABI_BUILD_V433_DIR" "$CARGO_TARGET"

CAPSEM_REPO="${CAPSEM_REPO:-${CAPSEM_ROOT:-}}"
if [ -z "$CAPSEM_REPO" ]; then
  for cand in \
    "$REPO_ROOT/../capsem" \
    "$REPO_ROOT/../../capsem" \
    "$REPO_ROOT/../../../capsem" \
    "$HOME/capsem"; do
    if [ -d "$cand/.git" ] && [ -d "$cand/crates/capsem-config" ]; then
      CAPSEM_REPO="$(cd "$cand" && pwd -P)"
      break
    fi
  done
fi
if [ -z "$CAPSEM_REPO" ] || [ ! -d "$CAPSEM_REPO/crates/capsem-config" ]; then
  echo "ERROR: could not locate Capsem repository; set CAPSEM_ROOT=/path/to/capsem" >&2
  exit 1
fi

UPSTREAM_REF="${LEAN_CABI_CAPSEM_REF:-upstream-main}"
if ! git -C "$CAPSEM_REPO" rev-parse --verify "$UPSTREAM_REF" >/dev/null 2>&1; then
  UPSTREAM_REF="HEAD"
fi

TMP_DIR="$(mktemp -d)"
DETACHED_WT=""
cleanup() {
  rm -rf "$TMP_DIR"
  if [ -n "$DETACHED_WT" ] && [ -d "$DETACHED_WT" ]; then
    git -C "$CAPSEM_REPO" worktree remove --force "$DETACHED_WT" >/dev/null 2>&1 || rm -rf "$DETACHED_WT"
    git -C "$CAPSEM_REPO" worktree prune >/dev/null 2>&1 || true
  fi
}
trap cleanup EXIT

# Use a clean detached worktree at upstream-main so Capsem root is never mutated.
DETACHED_WT="$CACHE_BASE/capsem-wt"
if [ -d "$DETACHED_WT" ]; then
  git -C "$CAPSEM_REPO" worktree remove --force "$DETACHED_WT" >/dev/null 2>&1 || rm -rf "$DETACHED_WT"
  git -C "$CAPSEM_REPO" worktree prune >/dev/null 2>&1 || true
fi
git -C "$CAPSEM_REPO" worktree add --detach --quiet "$DETACHED_WT" "$UPSTREAM_REF"
CAPSEM_COMMIT="$(git -C "$DETACHED_WT" rev-parse --short=9 HEAD)"

assert_zero_skipped_cargo() {
  local logfile="$1" label="$2"
  if grep -Eq '[1-9][0-9]* ignored' "$logfile"; then
    echo "FAIL [$label]: non-zero ignored/skipped Rust tests detected!" >&2
    grep -E 'test result:' "$logfile" >&2
    exit 1
  fi
  if ! grep -Eq 'test result: ok\. [1-9][0-9]* passed; 0 failed; 0 ignored' "$logfile"; then
    echo "FAIL [$label]: expected >=1 passing tests with 0 failed and 0 ignored!" >&2
    tail -n 25 "$logfile" >&2
    exit 1
  fi
}

T_START="$(python3 -c 'import time; print(time.perf_counter())')"

echo "========================================================================"
echo "Pilot: Compiled C-ABI Lean 4 Oracle (Tier A/B) + Policy-Field Codegen (Tier C)"
echo "Pilot Root:  $PILOT_ROOT"
echo "Capsem Ref:  $CAPSEM_REPO ($UPSTREAM_REF @ $CAPSEM_COMMIT)"
echo "Rustc/Cargo: $(rustc --version) / $(cargo --version)"
echo "========================================================================"

echo ""
echo "=== [1/6] Tier C Policy-Field Codegen Zero-Drift + 3 Negative Drift Mutants ==="
python3 "$PILOT_ROOT/scripts/codegen_policy_fields.py" \
  --capsem-root "$DETACHED_WT" \
  --output "$PILOT_ROOT/LeanCabiOracle/Generated/PolicyFields.lean" \
  --check

# Negative drift controls in isolated temp copy of capsem-config sources
MUT_CAPSEM="$TMP_DIR/mut-capsem"
mkdir -p "$MUT_CAPSEM/crates/capsem-config/src"
cp "$DETACHED_WT/crates/capsem-config/src/lib.rs" "$MUT_CAPSEM/crates/capsem-config/src/lib.rs"
cp "$DETACHED_WT/crates/capsem-config/src/security_rule_profile.rs" "$MUT_CAPSEM/crates/capsem-config/src/security_rule_profile.rs"
cp "$DETACHED_WT/crates/capsem-config/src/condition.rs" "$MUT_CAPSEM/crates/capsem-config/src/condition.rs"

run_drift_mutant() {
  local label="$1" py_patch="$2"
  cp "$DETACHED_WT/crates/capsem-config/src/lib.rs" "$MUT_CAPSEM/crates/capsem-config/src/lib.rs"
  cp "$DETACHED_WT/crates/capsem-config/src/condition.rs" "$MUT_CAPSEM/crates/capsem-config/src/condition.rs"
  python3 -c "$py_patch" "$MUT_CAPSEM"
  if python3 "$PILOT_ROOT/scripts/codegen_policy_fields.py" \
      --capsem-root "$MUT_CAPSEM" \
      --output "$PILOT_ROOT/LeanCabiOracle/Generated/PolicyFields.lean" \
      --check >/dev/null 2>&1; then
    echo "FAIL [$label]: drift mutant was NOT caught by codegen_policy_fields.py --check!" >&2
    exit 1
  fi
  echo "  PASS [$label]: negative drift mutant rejected (exit non-zero)"
}

run_drift_mutant "D1-added-field" \
  'import pathlib, sys; p = pathlib.Path(sys.argv[1]) / "crates/capsem-config/src/lib.rs"; s = p.read_text(); assert "\"udp.valid\"," in s; p.write_text(s.replace("\"udp.valid\",", "\"udp.valid\",\n    \"z.new_field\",", 1))'
run_drift_mutant "D2-renamed-field" \
  'import pathlib, sys; p = pathlib.Path(sys.argv[1]) / "crates/capsem-config/src/lib.rs"; s = p.read_text(); assert "\"http.host\"," in s; p.write_text(s.replace("\"http.host\",", "\"http.hostname\",", 1))'
run_drift_mutant "D3-changed-complexity-const" \
  'import pathlib, sys; p = pathlib.Path(sys.argv[1]) / "crates/capsem-config/src/condition.rs"; s = p.read_text(); assert "const MAX_COMPILED_CLAUSES: usize = 1024;" in s; p.write_text(s.replace("const MAX_COMPILED_CLAUSES: usize = 1024;", "const MAX_COMPILED_CLAUSES: usize = 2048;", 1))'
echo "OK [1/6]: Tier C codegen matched byte-for-byte + 3/3 drift mutants rejected"

echo ""
echo "=== [2/6] Lean 4 Proof Gates, Dual-Toolchain Builds (v4.36.0 + v4.33.1) & Nanoda Replay ==="
CABI_THEOREMS="Capsem.LeanCabiOracle.Proofs.policyCelField_count_eq,Capsem.LeanCabiOracle.Proofs.policyCelField_names_strictly_sorted,Capsem.LeanCabiOracle.Proofs.policyCelField_str_roundtrip,Capsem.LeanCabiOracle.Proofs.policyCelField_tag_roundtrip,Capsem.LeanCabiOracle.Proofs.policyCelField_all_known,Capsem.LeanCabiOracle.Proofs.knownEventType_count_eq,Capsem.LeanCabiOracle.Proofs.knownEventType_str_roundtrip,Capsem.LeanCabiOracle.Proofs.knownEventType_tag_roundtrip,Capsem.LeanCabiOracle.Proofs.knownEventType_bijection_with_spec,Capsem.LeanCabiOracle.Proofs.generatedRuleAction_count_eq,Capsem.LeanCabiOracle.Proofs.generatedRuleAction_bijection_with_spec,Capsem.LeanCabiOracle.Proofs.generatedComplexityBounds_match_spec,Capsem.LeanCabiOracle.Proofs.scalarCodec_decisionKind_roundtrip,Capsem.LeanCabiOracle.Proofs.scalarCodec_enforcementAction_roundtrip,Capsem.LeanCabiOracle.Proofs.scalarCodec_ruleAction_roundtrip,Capsem.LeanCabiOracle.Proofs.scalarCabi_decisionMerge_sound,Capsem.LeanCabiOracle.Proofs.scalarCabi_requestedDecisionForRule_sound,Capsem.LeanCabiOracle.Proofs.scalarCabi_decisionStageForRule_sound,Capsem.LeanCabiOracle.Proofs.scalarCabi_applyEventDecision_sound,Capsem.LeanCabiOracle.Proofs.scalarCabi_defaultDenyEventTypes_exact,Capsem.LeanCabiOracle.Proofs.scalarCabi_conjoinComplexity_sound,Capsem.LeanCabiOracle.Proofs.scalarCabi_disjoinComplexity_sound,Capsem.LeanCabiOracle.Audit.cabi_schema_preconditions_inhabited,Capsem.LeanCabiOracle.Audit.cabi_scalar_codec_preconditions_inhabited"

python3 "$GATE_PY" scan \
  --root "$REPO_ROOT" \
  --module-dir pilots/lean-cabi-oracle/LeanCabiOracle \
  --module-dir pilots/lean-cabi-oracle/LeanCabiOracle.lean \
  --guard-file pilots/lean-cabi-oracle/LeanCabiOracle/Audit.lean

python3 "$GATE_PY" nonvac \
  --root "$REPO_ROOT" \
  --required "cabi_schema_preconditions_inhabited,cabi_scalar_codec_preconditions_inhabited" \
  pilots/lean-cabi-oracle/LeanCabiOracle/Audit.lean

for tc in leanprover/lean4:v4.36.0 leanprover/lean4:v4.33.1; do
  tc_slug="$(echo "$tc" | tr ':/' '__')"
  tc_work="$TMP_DIR/$tc_slug"
  mkdir -p "$tc_work/pilots"
  python3 - "$REPO_ROOT" "$tc_work" <<'PY'
import pathlib, shutil, sys
src, dst = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
ignore = shutil.ignore_patterns(".lake", "target", "build", ".git", ".jj", "rust-slice", "rust-bridge", "verus-slice", "patches", "aeneas-lean", "lake-manifest.json")
for rel in ("starter-rule-decision", "pilots/cel-dnf-sigma", "pilots/lean-cabi-oracle"):
    shutil.copytree(src / rel, dst / rel, ignore=ignore)
PY
  t0="$(python3 -c 'import time; print(time.perf_counter())')"
  (cd "$tc_work/pilots/lean-cabi-oracle" && ELAN_TOOLCHAIN="$tc" lake build)
  dt="$(python3 -c 'import sys, time; print(f"{time.perf_counter() - float(sys.argv[1]):.2f}s")' "$t0")"
  echo "  PASS build LeanCabiOracle ($tc) in $dt"
  python3 "$GATE_PY" axioms \
    --pkg-dir "$tc_work/pilots/lean-cabi-oracle" \
    --audit-file "LeanCabiOracle/Audit.lean" \
    --allowed "propext,Classical.choice,Quot.sound" \
    --expected "$CABI_THEOREMS" \
    --toolchain "$tc"
  if [[ "$tc" == *v4.36* ]]; then
    V436_WORK="$tc_work"
  fi
done

TC_PREFIX="$(ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean --print-prefix)"
if [ -x "$TC_PREFIX/bin/leanexport" ] && [ -x "$TC_PREFIX/bin/nanoda_bin" ]; then
  EXP_FILE="$TMP_DIR/LeanCabiOracle.ndjson"
  CFG_FILE="$TMP_DIR/LeanCabiOracle_nanoda.json"
  IFS=',' read -r -a DECL_ARGS <<< "$CABI_THEOREMS"
  COMP_PRIMS=(
    Quot Quot.mk Quot.lift Quot.ind
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
    String.ofList Char.ofNat List eagerReduce
    Nat String String.mk Char optParam autoParam semiOutParam outParam
  )
  LEAN_ABORT_ON_PANIC=1 \
  LEAN_PATH="$V436_WORK/starter-rule-decision/.lake/build/lib/lean:$V436_WORK/pilots/cel-dnf-sigma/.lake/build/lib/lean:$V436_WORK/pilots/lean-cabi-oracle/.lake/build/lib/lean" \
    "$TC_PREFIX/bin/leanexport" "LeanCabiOracle" -- "${DECL_ARGS[@]}" propext Classical.choice Quot.sound "${COMP_PRIMS[@]}" > "$EXP_FILE"
  python3 - "$EXP_FILE" "$CFG_FILE" "${DECL_ARGS[0]}" <<'PY'
import json, sys
exp_file, cfg_file, first_decl = sys.argv[1:]
cfg = {
    "export_file_path": exp_file,
    "use_stdin": False,
    "num_threads": 4,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "pp_declars": [first_decl],
    "pp_to_stdout": True,
    "print_success_message": True,
}
open(cfg_file, "w").write(json.dumps(cfg, indent=2) + "\n")
PY
  N_OUT="$("$TC_PREFIX/bin/nanoda_bin" "$CFG_FILE")"
  N_SUM="$(echo "$N_OUT" | grep -E "Checked [0-9]+ declarations" || true)"
  if ! echo "$N_SUM" | grep -q "with no errors"; then
    echo "FAIL [nanoda_bin]: $N_OUT" >&2
    exit 1
  fi
  echo "  PASS [LeanCabiOracle]: leanexport + nanoda_bin ($N_SUM)"
else
  echo "ERROR: leanexport/nanoda_bin missing from $TC_PREFIX/bin" >&2
  exit 1
fi

echo ""
echo "=== [3/6] Build Native C-ABI Shared/Static Library & Baseline Subprocess Oracles ==="
"$PILOT_ROOT/scripts/build_cabi_lib.sh" \
  --out-dir "$CABI_BUILD_DIR" \
  --toolchain leanprover/lean4:v4.36.0

(cd "$REPO_ROOT/probes/alternatives-shootout/lean-oracle" && ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lake build)
(cd "$REPO_ROOT/pilots/cel-dnf-sigma" && ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lake build cel_oracle)
LEAN_ORACLE_BIN="$REPO_ROOT/probes/alternatives-shootout/lean-oracle/.lake/build/bin/lean_oracle"
CEL_ORACLE_BIN="$REPO_ROOT/pilots/cel-dnf-sigma/.lake/build/bin/cel_oracle"
test -x "$LEAN_ORACLE_BIN"
test -x "$CEL_ORACLE_BIN"

echo ""
echo "=== [4/6] Zero Production Capsem Cargo.toml / Cargo.lock Diff Check ==="
if ! git -C "$DETACHED_WT" diff --quiet -- Cargo.toml Cargo.lock crates/capsem-config/Cargo.toml crates/capsem-core/Cargo.toml; then
  echo "FAIL: production Capsem manifest was modified!" >&2
  exit 1
fi
echo "OK [4/6]: 0 lines changed in production Capsem Cargo.toml / Cargo.lock"

echo ""
echo "=== [5/6] Live Rust extern \"C\" FFI Differential Proptest! (30k + 11k) & Head-to-Head Benchmark ==="
rm -rf "$WORK_BRIDGE"
mkdir -p "$WORK_BRIDGE/src" "$WORK_BRIDGE/tests"
cp "$PILOT_ROOT/rust-bridge/build.rs" "$WORK_BRIDGE/build.rs"
cp "$PILOT_ROOT/rust-bridge/src/lib.rs" "$WORK_BRIDGE/src/lib.rs"
cp "$PILOT_ROOT/rust-bridge/tests/cabi_differential_and_bench.rs" "$WORK_BRIDGE/tests/cabi_differential_and_bench.rs"
cat > "$WORK_BRIDGE/Cargo.toml" <<EOF
[package]
name = "capsem-lean-cabi-bridge"
version = "0.1.0"
edition = "2021"
publish = false

[dependencies]
capsem-config = { path = "$DETACHED_WT/crates/capsem-config" }
capsem-core = { path = "$DETACHED_WT/crates/capsem-core" }
capsem-logger = { path = "$DETACHED_WT/crates/capsem-logger" }
capsem-proto = { path = "$DETACHED_WT/crates/capsem-proto" }
serde_json = "1"
uuid = { version = "1", features = ["v4"] }

[dev-dependencies]
proptest = "1"

[patch.crates-io]
vte = { path = "$DETACHED_WT/third_party/rust/vte" }
EOF
if [ -f "$DETACHED_WT/Cargo.lock" ]; then
  cp "$DETACHED_WT/Cargo.lock" "$WORK_BRIDGE/Cargo.lock"
fi

CARGO_TARGET_DIR="$CARGO_TARGET" \
CAPSEM_LEAN_CABI_LIB_DIR="$CABI_BUILD_DIR" \
  cargo clippy --manifest-path "$WORK_BRIDGE/Cargo.toml" --all-targets -- -D warnings

BOUNDARY_CMD="EVAL_BOUNDARY"
if grep -q "fn escalate_enforcement_for_plugin" "$DETACHED_WT/crates/capsem-core/src/security_engine/rule_decision.rs"; then
  BOUNDARY_CMD="EVAL_BOUNDARY_ESCALATED"
fi

CARGO_TARGET_DIR="$CARGO_TARGET" \
CAPSEM_LEAN_CABI_LIB_DIR="$CABI_BUILD_DIR" \
CAPSEM_BOUNDARY_CMD="$BOUNDARY_CMD" \
LEAN_ORACLE_BIN="$LEAN_ORACLE_BIN" \
CEL_ORACLE_BIN="$CEL_ORACLE_BIN" \
PROPTEST_CASES="${PROPTEST_CASES:-10000}" \
SIGMA_PROPTEST_CASES="${SIGMA_PROPTEST_CASES:-1000}" \
  cargo test --release --manifest-path "$WORK_BRIDGE/Cargo.toml" -- --nocapture --test-threads=1 \
  | tee "$TMP_DIR/rust_cabi_test.log"
assert_zero_skipped_cargo "$TMP_DIR/rust_cabi_test.log" "capsem-lean-cabi-bridge"

echo ""
echo "=== [6/6] Secondary Lean v4.33.1 C-ABI Library Link & Symbol Verification ==="
"$TMP_DIR/leanprover_lean4_v4.33.1/pilots/lean-cabi-oracle/scripts/build_cabi_lib.sh" \
  --out-dir "$CABI_BUILD_V433_DIR" \
  --toolchain leanprover/lean4:v4.33.1
NM_V433="$(nm -D "$CABI_BUILD_V433_DIR/libcapsem_lean_cabi.so")"
grep -q " T capsem_cabi_decision_merge$" <<< "$NM_V433"
grep -q " T capsem_cabi_oracle_cel$" <<< "$NM_V433"
grep -q " T capsem_cabi_policy_field_count$" <<< "$NM_V433"
echo "OK [6/6]: v4.33.1 libcapsem_lean_cabi.so linked cleanly with all C-ABI symbols exported"

TOTAL_DT="$(python3 -c 'import sys, time; print(f"{time.perf_counter() - float(sys.argv[1]):.2f}s")' "$T_START")"
echo ""
echo "ALL LEAN C-ABI ORACLE & POLICY-FIELD CODEGEN CHECKS PASSED in $TOTAL_DT."
