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

# End-to-end reproducible verification for the Capsem Ledger Pilot
# (`capsem-ledger` & `capsem_proto::ledger_control`):
#   1. Zero-TCB & proof hygiene audit (`0` external_body, `0` assume, `0` unsafe)
#   2. Verus 0.2026.11.21 unbounded verification (path/gen, codec, admission)
#   3. Kani 0.68.0 bounded model checking (4 harnesses with `kani::cover!` non-vacuity)
#   4. Seeded semantic mutant gate (6 Verus + 5 Kani = 11 mutants killed)
#   5. Live Cargo + `proptest!` differential grounding (9,216 random cases + 7 SHA-256 pins)
#   6. Unmodified upstream `capsem-ledger` & `capsem-proto` ledger tests (`0` skipped)
#
# Safe over non-interactive SSH (`exec </dev/null`), leaves sibling `capsem`
# untouched, and keeps all Cargo target directories on disk (never `/tmp`).
set -euo pipefail
exec </dev/null

if [[ -n "${BASH_SOURCE[0]:-}" && -f "${BASH_SOURCE[0]}" ]]; then
  ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
else
  ROOT="$HOME/.cache/fv-pilots/capsem-ledger"
fi
REPO_ROOT="$(cd "$ROOT/../.." && pwd -P)"
PARENT_ROOT="$(cd "$ROOT/../../.." 2>/dev/null && pwd -P || dirname "$ROOT")"

export PATH="$HOME/.cache/fv-tools/kani/bin:$HOME/.local/bin:$HOME/.cargo/bin:$PATH"
export KANI_HOME="${KANI_HOME:-$HOME/.cache/fv-tools/kani/kani-home}"

VERUS_BIN="${VERUS_BIN:-$HOME/.cache/fv-tools/verus/verus-x86-linux/verus}"
if [[ ! -x "$VERUS_BIN" ]]; then
  VERUS_BIN="$(command -v verus || true)"
fi
if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found (expected ~/.cache/fv-tools/verus/verus-x86-linux/verus)" >&2
  exit 1
fi
if ! command -v cargo-kani >/dev/null 2>&1; then
  echo "ERROR: cargo-kani not found (expected ~/.cache/fv-tools/kani/bin/cargo-kani)" >&2
  exit 1
fi

# Keep all Cargo build directories on disk (never `/tmp` tmpfs).
CACHE_BASE="${LEDGER_PILOT_CACHE_BASE:-$HOME/.cache/fv-pilots/capsem-ledger/cache}"
GROUNDING_TARGET_DIR="${CARGO_TARGET_DIR:-$CACHE_BASE/grounding-target}"
UPSTREAM_TARGET_DIR="$CACHE_BASE/upstream-target"
KANI_TARGET_BASE="$CACHE_BASE/kani"
mkdir -p "$GROUNDING_TARGET_DIR" "$UPSTREAM_TARGET_DIR" "$KANI_TARGET_BASE"

CAPSEM_REPO="${CAPSEM_REPO:-${CAPSEM_ROOT:-}}"
if [[ -z "$CAPSEM_REPO" ]]; then
  for cand in "$PARENT_ROOT/capsem" "$PARENT_ROOT/../capsem" "$HOME/capsem"; do
    if [[ -d "$cand/.git" ]]; then
      CAPSEM_REPO="$(cd "$cand" && pwd -P)"
      break
    fi
  done
fi
CAPSEM_REPO="${CAPSEM_REPO:-$PARENT_ROOT/capsem}"
UPSTREAM_COMMIT="c1018eacbcfb1d"

TMP_LOG_DIR="$(mktemp -d)"
DETACHED_WT=""
cleanup() {
  rm -rf "$TMP_LOG_DIR"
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
echo "Capsem Ledger Pilot: capsem-ledger & capsem_proto::ledger_control"
echo "Pilot Root:  $ROOT"
echo "Capsem Repo: $CAPSEM_REPO"
echo "Verus:       $("$VERUS_BIN" --version | tr '\n' ' ')"
echo "Kani:        $(cargo-kani --version | tr '\n' ' ')"
echo "Rustc/Cargo: $(rustc --version) / $(cargo --version)"
echo "========================================================================"

echo ""
echo "=== [1/6] Zero-TCB & Proof Hygiene Audit ==="
(cd "$REPO_ROOT/scripts" && python3 -B -m unittest -v test_audit_tcb) </dev/null
python3 -B "$ROOT/scripts/audit_tcb.py" "$ROOT" </dev/null

echo ""
echo "=== [2/6] Verus 0.2026.11.21 Unbounded Verification ==="
"$VERUS_BIN" --triggers-mode silent --time "$ROOT/verus/main.rs" </dev/null | tee "$TMP_LOG_DIR/verus_main.log"
if ! grep -Eq "verification results:: [1-9][0-9]* verified, 0 errors" "$TMP_LOG_DIR/verus_main.log"; then
  echo "FAIL: Verus main verification did not report 0 errors!" >&2
  exit 1
fi
VERUS_SUMMARY="$(grep -E "verification results::" "$TMP_LOG_DIR/verus_main.log" | head -n 1 | xargs)"

echo ""
echo "=== [3/6] Kani 0.68.0 Harnesses (with kani::cover! Non-Vacuity) ==="
CARGO_TARGET_DIR="$KANI_TARGET_BASE/unit" \
  cargo test --manifest-path "$ROOT/kani-harnesses/Cargo.toml" </dev/null | tee "$TMP_LOG_DIR/kani_unit.log"
assert_zero_skipped_cargo "$TMP_LOG_DIR/kani_unit.log" "kani-harnesses-unit"

KANI_HARNESSES=(
  kani_session_directory_guards
  kani_parse_generation_guards
  kani_ledger_control_request_roundtrip_and_bounds
  kani_ledger_control_event_roundtrip_and_reserved
  kani_client_limit_64_and_replay_transitions
)
KANI_PIDS=()
for h in "${KANI_HARNESSES[@]}"; do
  (
    cd "$ROOT/kani-harnesses"
    CARGO_TARGET_DIR="$KANI_TARGET_BASE/$h" \
      cargo kani --harness "$h" --output-format regular
  ) </dev/null >"$TMP_LOG_DIR/kani_${h}.log" 2>&1 &
  KANI_PIDS+=($!)
done

TOTAL_COVERS=0
for i in "${!KANI_HARNESSES[@]}"; do
  h="${KANI_HARNESSES[$i]}"
  if ! wait "${KANI_PIDS[$i]}"; then
    echo "FAIL Kani [$h]:" >&2
    tail -n 35 "$TMP_LOG_DIR/kani_${h}.log" >&2
    exit 1
  fi
  if grep -q "Status: UNSATISFIABLE" "$TMP_LOG_DIR/kani_${h}.log"; then
    echo "FAIL Kani [$h]: UNSATISFIABLE kani::cover! detected!" >&2
    exit 1
  fi
  sat="$(grep -c "Status: SATISFIED" "$TMP_LOG_DIR/kani_${h}.log" || true)"
  if [[ "$sat" -lt 1 ]]; then
    echo "FAIL Kani [$h]: expected >=1 SATISFIED kani::cover! witness" >&2
    exit 1
  fi
  TOTAL_COVERS=$((TOTAL_COVERS + sat))
  vtime="$(grep -E "Verification Time:" "$TMP_LOG_DIR/kani_${h}.log" | tail -n 1 || true)"
  echo "OK Kani [$h]: ${sat} kani::cover! SATISFIED, 0 UNSATISFIABLE | ${vtime}"
done

echo ""
echo "=== [4/6] Two-Phase Verus (6) & Kani (5) Seeded Semantic Mutant Gate ==="
VERUS_MUTANTS=(
  "M1_allow_relative_path:mutant_allow_relative_path:Allow relative database path in session_directory"
  "M2_allow_root_parent:mutant_allow_root_parent:Allow root / parent in session_directory"
  "M3_allow_uppercase_hex:mutant_allow_uppercase_hex:Allow uppercase hex in parse_generation"
  "M4_skip_zero_gen_check:mutant_skip_zero_gen_check:Skip zero-generation check in control decoder"
  "M5_allow_duplicate_client:mutant_allow_duplicate_client:Skip duplicate client_id check on attach"
  "M6_allow_over_capacity:mutant_allow_over_capacity:Allow active_ids > client_limit via > instead of >="
)

VERUS_KILLED=0
for entry in "${VERUS_MUTANTS[@]}"; do
  IFS=":" read -r m_id m_flag m_desc <<<"$entry"
  log="$TMP_LOG_DIR/${m_id}.log"
  if "$VERUS_BIN" --triggers-mode silent --cfg "$m_flag" "$ROOT/verus/main.rs" </dev/null >"$log" 2>&1; then
    echo "FAIL [$m_id]: Verus mutant ($m_flag) unexpectedly PASSED!" >&2
    exit 1
  fi
  if ! grep -Eq "verification results:: [0-9]+ verified, [1-9][0-9]* errors" "$log"; then
    echo "FAIL [$m_id]: mutant ($m_flag) failed to compile rather than failing SMT verification:" >&2
    cat "$log" >&2
    exit 1
  fi
  res_line="$(grep -E "verification results::" "$log" | head -n 1 | xargs)"
  echo "KILLED Verus [$m_id] ($m_desc): $res_line"
  VERUS_KILLED=$((VERUS_KILLED + 1))
done

KANI_MUTANTS=(
  "KM1:mutant_allow_relative_path:kani_session_directory_guards"
  "KM2:mutant_allow_wrong_filename:kani_session_directory_guards"
  "KM3:mutant_skip_reserved_bytes:kani_ledger_control_event_roundtrip_and_reserved"
  "KM4:mutant_allow_zero_client_id:kani_ledger_control_request_roundtrip_and_bounds"
  "KM5:mutant_allow_duplicate_after_exit:kani_client_limit_64_and_replay_transitions"
)
KM_PIDS=()
for entry in "${KANI_MUTANTS[@]}"; do
  IFS=":" read -r km_id km_flag km_harness <<<"$entry"
  (
    cd "$ROOT/kani-harnesses"
    CARGO_TARGET_DIR="$KANI_TARGET_BASE/mut-${km_id}" \
      RUSTFLAGS="--cfg ${km_flag}" \
      cargo kani --harness "$km_harness" --output-format regular
  ) </dev/null >"$TMP_LOG_DIR/${km_id}.log" 2>&1 &
  KM_PIDS+=($!)
done

KANI_KILLED=0
for i in "${!KANI_MUTANTS[@]}"; do
  IFS=":" read -r km_id km_flag km_harness <<<"${KANI_MUTANTS[$i]}"
  if wait "${KM_PIDS[$i]}"; then
    echo "FAIL [$km_id]: Kani mutant ($km_flag) unexpectedly PASSED $km_harness!" >&2
    exit 1
  fi
  grep -q "VERIFICATION:- FAILED" "$TMP_LOG_DIR/${km_id}.log"
  echo "KILLED Kani  [$km_id] ($km_flag on $km_harness)"
  KANI_KILLED=$((KANI_KILLED + 1))
done

if [[ ! -d "$CAPSEM_REPO/.git" ]]; then
  echo "ERROR: capsem repository not found at $CAPSEM_REPO" >&2
  exit 1
fi

DETACHED_WT="${LEDGER_PILOT_WORKTREE_DIR:-$CACHE_BASE/worktree-ledger}"
git -C "$CAPSEM_REPO" worktree remove --force "$DETACHED_WT" >/dev/null 2>&1 || rm -rf "$DETACHED_WT"
git -C "$CAPSEM_REPO" worktree prune >/dev/null 2>&1 || true
git -C "$CAPSEM_REPO" worktree add --force --detach "$DETACHED_WT" "$UPSTREAM_COMMIT" >/dev/null 2>&1

echo ""
echo "=== [5/6] Live Cargo + proptest! Differential Grounding (12,288 cases + 7 SHA-256 pins, 0 skipped) ==="
GROUNDING_WORK="$CACHE_BASE/grounding-work"
mkdir -p "$GROUNDING_WORK/src"
rm -rf "$GROUNDING_WORK/proptest-regressions"
cp "$ROOT/rust-grounding/src/lib.rs" "$GROUNDING_WORK/src/lib.rs"
sed -e "s|../../../../capsem|$DETACHED_WT|g" \
    -e "s|../kani-harnesses|$ROOT/kani-harnesses|g" \
    "$ROOT/rust-grounding/Cargo.toml" >"$GROUNDING_WORK/Cargo.toml"
CAPSEM_AUDIT_ROOT="$DETACHED_WT" \
  CARGO_TARGET_DIR="$GROUNDING_TARGET_DIR" \
  cargo test --manifest-path "$GROUNDING_WORK/Cargo.toml" -- --nocapture </dev/null \
  | tee "$TMP_LOG_DIR/grounding.log"
assert_zero_skipped_cargo "$TMP_LOG_DIR/grounding.log" "rust-grounding"

echo ""
echo "=== [6/6] Unmodified Upstream capsem-ledger & capsem-proto Tests (0 skipped) ==="
CARGO_TARGET_DIR="$UPSTREAM_TARGET_DIR" \
  cargo test --manifest-path "$DETACHED_WT/Cargo.toml" --locked -p capsem-ledger </dev/null \
  | tee "$TMP_LOG_DIR/upstream_ledger.log"
assert_zero_skipped_cargo "$TMP_LOG_DIR/upstream_ledger.log" "capsem-ledger"

CARGO_TARGET_DIR="$UPSTREAM_TARGET_DIR" \
  cargo test --manifest-path "$DETACHED_WT/Cargo.toml" --locked -p capsem-proto ledger </dev/null \
  | tee "$TMP_LOG_DIR/upstream_proto_ledger.log"
assert_zero_skipped_cargo "$TMP_LOG_DIR/upstream_proto_ledger.log" "capsem-proto-ledger"

ELAPSED="$(( $(date +%s) - START_EPOCH ))"
echo ""
echo "========================================================================"
echo "ALL 6 STAGES PASSED in ${ELAPSED}s (0 skipped tests, 0-LoC Verus TCB)"
echo "  Verus:   ${VERUS_SUMMARY}"
echo "  Kani:    ${#KANI_HARNESSES[@]}/${#KANI_HARNESSES[@]} harnesses (${TOTAL_COVERS} kani::cover! SATISFIED, 0 UNSATISFIABLE)"
echo "  Mutants: ${VERUS_KILLED}/${#VERUS_MUTANTS[@]} Verus + ${KANI_KILLED}/${#KANI_MUTANTS[@]} Kani killed"
echo "========================================================================"
