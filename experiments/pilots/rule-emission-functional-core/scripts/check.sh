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

# End-to-end reproducible verification gate for the `rule-emission-functional-core`
# zero-dependency Verus + Kani + proptest! pilot.
#
# Stages:
#   [1/6] Zero-dep manifest check + plain `cargo test` & `cargo clippy -- -D warnings`
#   [2/6] Mechanical 0-LoC Verus TCB & Kani domain-assume audit
#   [3/6] Full Verus 0.2026.11.21 SMT verification (--no-cheating) + 5/5 mutant kills
#   [4/6] Kani 0.68.0 bounded model checking (2 harnesses, 7 cover! checks) + 5/5 mutant kills
#   [5/6] Live proptest! differential grounding against unmodified Capsem upstream-main
#   [6/6] Detached Capsem patch: 0 Cargo.toml/Cargo.lock diff, plain Cargo + patched grounding,
#         Citadel guards, and live `cargo verus focus -- --no-cheating` on capsem-core
#
# Safe over non-interactive SSH (`exec </dev/null`), leaves sibling `capsem` untouched,
# and keeps all Cargo build caches on disk under `~/.cache/fv-pilots/rule-emission-functional-core/`.
set -euo pipefail
exec </dev/null

if [[ -n "${BASH_SOURCE[0]:-}" && -f "${BASH_SOURCE[0]}" ]]; then
  ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
else
  ROOT="$HOME/.cache/fv-pilots/rule-emission-functional-core"
fi
PARENT_ROOT="$(cd "$ROOT/../../.." 2>/dev/null && pwd -P || dirname "$ROOT")"

export PATH="$HOME/.cache/fv-tools/kani/bin:$HOME/.local/bin:$HOME/.cargo/bin:$PATH"
export KANI_HOME="${KANI_HOME:-$HOME/.cache/fv-tools/kani/kani-home}"

VERUS_DIR="${VERUS_DIR:-$HOME/.cache/fv-tools/verus/verus-x86-linux}"
VERUS_BIN="${VERUS_BIN:-$VERUS_DIR/verus}"
CARGO_VERUS_BIN="${CARGO_VERUS_BIN:-$VERUS_DIR/cargo-verus}"
if [[ ! -x "$VERUS_BIN" ]]; then
  VERUS_BIN="$(command -v verus || true)"
  [[ -n "$VERUS_BIN" ]] && VERUS_DIR="$(dirname "$VERUS_BIN")"
fi
if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found (expected ~/.cache/fv-tools/verus/verus-x86-linux/verus)" >&2
  exit 1
fi
if [[ ! -x "$CARGO_VERUS_BIN" && -f "$CARGO_VERUS_BIN" ]]; then
  chmod +x "$CARGO_VERUS_BIN"
fi
if [[ ! -x "$CARGO_VERUS_BIN" ]]; then
  echo "ERROR: cargo-verus binary not found at $CARGO_VERUS_BIN" >&2
  exit 1
fi
if ! command -v cargo-kani >/dev/null 2>&1; then
  echo "ERROR: cargo-kani not found (expected ~/.cache/fv-tools/kani/bin/cargo-kani)" >&2
  exit 1
fi

CACHE_BASE="${REFC_CACHE_BASE:-$HOME/.cache/fv-pilots/rule-emission-functional-core/cache}"
CONTRACTS_TARGET_DIR="$CACHE_BASE/contracts-target"
KANI_TARGET_DIR="$CACHE_BASE/kani-target"
GROUNDING_TARGET_DIR="$CACHE_BASE/grounding-target"
PATCHED_CACHE_AUTH="$CACHE_BASE/patched-capsem-authority"
PATCHED_TARGET_DIR="$PATCHED_CACHE_AUTH/cache/target/cargo"
VERUS_LIVE_TARGET_DIR="$CACHE_BASE/verus-live-target"
mkdir -p "$CONTRACTS_TARGET_DIR" "$KANI_TARGET_DIR" "$GROUNDING_TARGET_DIR" "$PATCHED_TARGET_DIR" "$VERUS_LIVE_TARGET_DIR"

CAPSEM_REPO="${CAPSEM_REPO:-${CAPSEM_ROOT:-}}"
if [[ -z "$CAPSEM_REPO" ]]; then
  for cand in "$PARENT_ROOT/capsem" "$PARENT_ROOT/../capsem" "$HOME/capsem" "$HOME/Repos/capsem"; do
    if [[ -d "$cand/.git" ]]; then
      CAPSEM_REPO="$(cd "$cand" && pwd -P)"
      break
    fi
  done
fi
CAPSEM_REPO="${CAPSEM_REPO:-$PARENT_ROOT/capsem}"
PATCH_FILE="$ROOT/patches/01-zero-dep-verus-rule-emission.patch"
UPSTREAM_REF="${REFC_CAPSEM_REF:-upstream-main}"
if ! git -C "$CAPSEM_REPO" rev-parse --verify "$UPSTREAM_REF" >/dev/null 2>&1; then
  UPSTREAM_REF="HEAD"
fi

TMP_DIR="$(mktemp -d)"
DETACHED_WT=""
cleanup() {
  rm -rf "$TMP_DIR"
  if [[ -n "$DETACHED_WT" && -d "$DETACHED_WT" ]]; then
    git -C "$CAPSEM_REPO" worktree remove --force "$DETACHED_WT" >/dev/null 2>&1 || rm -rf "$DETACHED_WT"
    git -C "$CAPSEM_REPO" worktree prune >/dev/null 2>&1 || true
  fi
}
trap cleanup EXIT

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

START_EPOCH="$(date +%s)"

echo "========================================================================"
echo "Pilot: Zero-Dep Functional Core (plan_rule_rows + boundary shell)"
echo "Pilot Root:  $ROOT"
echo "Capsem Repo: $CAPSEM_REPO ($UPSTREAM_REF)"
echo "Verus:       $("$VERUS_BIN" --version | tr '\n' ' ')"
echo "Kani:        $(cargo-kani --version | tr '\n' ' ')"
echo "Rustc/Cargo: $(rustc --version) / $(cargo --version)"
echo "========================================================================"

echo ""
echo "=== [1/6] Zero-Dependency Plain Cargo Build, Unit Tests & Clippy (-D warnings) ==="
CARGO_TARGET_DIR="$CONTRACTS_TARGET_DIR" \
  cargo test --manifest-path "$ROOT/crates/rule-emission-contracts/Cargo.toml" </dev/null \
  | tee "$TMP_DIR/contracts_test.log"
assert_zero_skipped_cargo "$TMP_DIR/contracts_test.log" "rule-emission-contracts"

CARGO_TARGET_DIR="$CONTRACTS_TARGET_DIR" \
  cargo clippy --manifest-path "$ROOT/crates/rule-emission-contracts/Cargo.toml" \
  --all-targets -- -D warnings </dev/null
echo "OK [1/6]: plain cargo test + cargo clippy -- -D warnings passed with 0 Verus deps"

echo ""
echo "=== [2/6] Mechanical 0-LoC Verus TCB & Kani Domain-Assume Audit ==="
python3 "$ROOT/scripts/audit_tcb.py" "$ROOT" </dev/null

echo ""
echo "=== [3/6] Verus 0.2026.11.21 SMT Verification (--no-cheating) & 5 Mutant Kills ==="
"$VERUS_BIN" --crate-type=lib --no-cheating --triggers-mode silent --time \
  "$ROOT/crates/rule-emission-contracts/src/lib.rs" </dev/null | tee "$TMP_DIR/verus_main.log"
grep -Eq "verification results:: [1-9][0-9]* verified, 0 errors" "$TMP_DIR/verus_main.log"

MUTANTS=(
  mutant_allow_post_downgrade
  mutant_emit_ask_on_block_override
  mutant_emit_ask_on_as_arrived
  mutant_post_before_rules
  mutant_supplemental_on_primary_fail
)
VERUS_MUTANTS_KILLED=0
for mut in "${MUTANTS[@]}"; do
  set +e
  "$VERUS_BIN" --crate-type=lib --no-cheating --triggers-mode silent \
    --cfg "$mut" "$ROOT/crates/rule-emission-contracts/src/lib.rs" >"$TMP_DIR/verus_${mut}.log" 2>&1
  MRC=$?
  set -e
  if [[ "$MRC" -eq 0 ]]; then
    echo "FAIL: Verus did NOT kill mutant $mut!" >&2
    cat "$TMP_DIR/verus_${mut}.log" >&2
    exit 1
  fi
  VERUS_MUTANTS_KILLED=$((VERUS_MUTANTS_KILLED + 1))
  echo "  killed Verus mutant [$VERUS_MUTANTS_KILLED/${#MUTANTS[@]}]: $mut"
done

echo ""
echo "=== [4/6] Kani 0.68.0 Bounded Model Checking (cover! non-vacuity) & 5 Mutant Kills ==="
CARGO_TARGET_DIR="$KANI_TARGET_DIR" \
  cargo kani --manifest-path "$ROOT/kani-harnesses/Cargo.toml" </dev/null | tee "$TMP_DIR/kani_main.log"
grep -Eq "VERIFICATION:- SUCCESSFUL" "$TMP_DIR/kani_main.log"
if grep -Eq "Status: UNSATISFIABLE" "$TMP_DIR/kani_main.log"; then
  echo "FAIL: Kani cover! property reported UNSATISFIABLE!" >&2
  exit 1
fi
grep -Eq "\*\* [1-9][0-9]* of [1-9][0-9]* cover properties satisfied" "$TMP_DIR/kani_main.log"

KANI_MUTANTS_KILLED=0
for mut in "${MUTANTS[@]}"; do
  set +e
  RUSTFLAGS="--cfg $mut" CARGO_TARGET_DIR="$KANI_TARGET_DIR" \
    cargo kani --manifest-path "$ROOT/kani-harnesses/Cargo.toml" >"$TMP_DIR/kani_${mut}.log" 2>&1
  KRC=$?
  set -e
  if [[ "$KRC" -eq 0 ]]; then
    echo "FAIL: Kani did NOT kill mutant $mut!" >&2
    tail -n 40 "$TMP_DIR/kani_${mut}.log" >&2
    exit 1
  fi
  KANI_MUTANTS_KILLED=$((KANI_MUTANTS_KILLED + 1))
  echo "  killed Kani mutant [$KANI_MUTANTS_KILLED/${#MUTANTS[@]}]: $mut"
done

DETACHED_WT="$CACHE_BASE/capsem-wt-$$"
git -C "$CAPSEM_REPO" worktree add --force --detach "$DETACHED_WT" "$UPSTREAM_REF" >/dev/null 2>&1

echo ""
echo "=== [5/6] Live proptest! Differential Grounding vs. Unmodified Capsem ($UPSTREAM_REF) ==="
GROUNDING_WORK="$CACHE_BASE/grounding-work"
mkdir -p "$GROUNDING_WORK/src" "$GROUNDING_WORK/tests"
rm -rf "$GROUNDING_WORK/proptest-regressions"
cp "$ROOT/rust-grounding/src/lib.rs" "$GROUNDING_WORK/src/lib.rs"
cp "$ROOT/rust-grounding/tests/differential_grounding.rs" "$GROUNDING_WORK/tests/differential_grounding.rs"
cp "$ROOT/rust-grounding/tests/patched_grounding.rs" "$GROUNDING_WORK/tests/patched_grounding.rs"
sed \
  -e "s|../../../../capsem|$DETACHED_WT|g" \
  -e "s|../crates/rule-emission-contracts|$ROOT/crates/rule-emission-contracts|g" \
  "$ROOT/rust-grounding/Cargo.toml" >"$GROUNDING_WORK/Cargo.toml"

CARGO_TARGET_DIR="$GROUNDING_TARGET_DIR" \
  cargo test --manifest-path "$GROUNDING_WORK/Cargo.toml" --test differential_grounding -- --nocapture </dev/null \
  | tee "$TMP_DIR/grounding_unpatched.log"
assert_zero_skipped_cargo "$TMP_DIR/grounding_unpatched.log" "grounding-unpatched"

echo ""
echo "=== [6/6] Patched Capsem: 0 Cargo.toml/Cargo.lock Diff, Grounding, Citadel & Live cargo-verus ==="
git -C "$DETACHED_WT" apply --check "$PATCH_FILE"
git -C "$DETACHED_WT" apply "$PATCH_FILE"
echo "OK: patch applies cleanly to $UPSTREAM_REF ($(git -C "$DETACHED_WT" rev-parse --short HEAD))"

MANIFEST_DIFF="$(git -C "$DETACHED_WT" diff Cargo.toml 'crates/*/Cargo.toml' Cargo.lock)"
if [[ -n "$MANIFEST_DIFF" ]]; then
  echo "FAIL [zero-manifest-diff]: patch modified Cargo.toml or Cargo.lock!" >&2
  echo "$MANIFEST_DIFF" >&2
  exit 1
fi

CARGO_TARGET_DIR="$GROUNDING_TARGET_DIR" \
  cargo test --manifest-path "$GROUNDING_WORK/Cargo.toml" --features patched-capsem -- --nocapture </dev/null \
  | tee "$TMP_DIR/grounding_patched.log"
assert_zero_skipped_cargo "$TMP_DIR/grounding_patched.log" "grounding-patched"

(
  cd "$DETACHED_WT"
  CAPSEM_CACHE_AUTHORITY="$PATCHED_CACHE_AUTH" \
    CARGO_TARGET_DIR="$PATCHED_TARGET_DIR" \
    cargo test --locked -p capsem-core --lib security_engine::tests::
) </dev/null | tee "$TMP_DIR/capsem_core_test.log"
assert_zero_skipped_cargo "$TMP_DIR/capsem_core_test.log" "capsem-core-security-engine"

(
  cd "$DETACHED_WT"
  CAPSEM_CACHE_AUTHORITY="$PATCHED_CACHE_AUTH" \
    CARGO_TARGET_DIR="$PATCHED_TARGET_DIR" \
    cargo test --locked -p capsem-core --lib security_engine::rule_emission::tests::
) </dev/null | tee "$TMP_DIR/capsem_rule_emission_test.log"
assert_zero_skipped_cargo "$TMP_DIR/capsem_rule_emission_test.log" "capsem-core-rule-emission"

(
  cd "$DETACHED_WT"
  uv run --project "$DETACHED_WT/build_system" pytest \
    tests/citadel/test_cargo_lock_is_deliberate.py \
    tests/citadel/test_shape_boundaries.py \
    -v
) </dev/null | tee "$TMP_DIR/citadel.log"
if grep -Eqi '[1-9][0-9]* skipped' "$TMP_DIR/citadel.log"; then
  echo "FAIL [citadel]: skipped tests detected!" >&2
  exit 1
fi
grep -Eq '[1-9][0-9]* passed' "$TMP_DIR/citadel.log"

VERUS_TOOLCHAIN="$("$VERUS_BIN" --version | awk '/Toolchain:/ {print $2}')"
export PATH="$VERUS_DIR:$PATH"
printf '\n[package.metadata.verus]\nverify = true\n' >>"$DETACHED_WT/crates/capsem-core/Cargo.toml"
RUSTUP_TOOLCHAIN="$VERUS_TOOLCHAIN" \
  CARGO_TARGET_DIR="$VERUS_LIVE_TARGET_DIR" \
  cargo verus focus --manifest-path "$DETACHED_WT/Cargo.toml" --locked -p capsem-core -- \
  -A deprecated \
  --extern "vstd=$VERUS_DIR/libvstd.rlib" \
  --extern "verus_builtin=$VERUS_DIR/libverus_builtin.rlib" \
  --extern "verus_builtin_macros=$VERUS_DIR/libverus_builtin_macros.so" \
  -L "dependency=$VERUS_DIR" \
  --import "vstd=$VERUS_DIR/vstd.vir" \
  --no-cheating </dev/null | tee "$TMP_DIR/verus_live_core.log"
grep -Eq "verification results:: [1-9][0-9]* verified, 0 errors" "$TMP_DIR/verus_live_core.log"
git -C "$DETACHED_WT" checkout -- crates/capsem-core/Cargo.toml

LOCK_DIFF="$(git -C "$DETACHED_WT" diff Cargo.toml 'crates/*/Cargo.toml' Cargo.lock)"
if [[ -n "$LOCK_DIFF" ]]; then
  echo "FAIL [lockfile]: Cargo.toml or Cargo.lock modified after cargo-verus!" >&2
  exit 1
fi

END_EPOCH="$(date +%s)"
ELAPSED="$((END_EPOCH - START_EPOCH))"

echo ""
echo "========================================================================"
echo "ALL RULE-EMISSION FUNCTIONAL CORE PILOT GATES PASSED in ${ELAPSED}s!"
echo "  1. Plain Cargo:    contracts unit tests + clippy -D warnings (0 deps)"
echo "  2. TCB Audit:      0-LoC Verus TCB, 0 unsafe, 0 deps"
echo "  3. Verus Crate:    $(grep -E 'verification results::' "$TMP_DIR/verus_main.log" | xargs) + ${VERUS_MUTANTS_KILLED}/${#MUTANTS[@]} mutants killed"
echo "  4. Kani BMC:       2/2 harnesses (cover! SATISFIED) + ${KANI_MUTANTS_KILLED}/${#MUTANTS[@]} mutants killed"
echo "  5. Grounding:      proptest! vs unmodified Capsem passed (0 skipped)"
echo "  6. Live Capsem:    0 Cargo.toml/Cargo.lock diff; cargo-verus ($(grep -E 'verification results::' "$TMP_DIR/verus_live_core.log" | xargs))"
echo "========================================================================"
