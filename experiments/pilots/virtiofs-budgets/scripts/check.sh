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

# End-to-end reproducible verification for the Capsem v0.8.0 VirtioFS
# `SpaceGate` & Memory-Budget Pilot (`pilots/virtiofs-budgets`):
#   1. Zero-TCB & proof hygiene audit (`0` external_body, `0` assume, `0` unsafe, `0` kani::assume)
#   2. Verus 0.2026.11.21 unbounded verification (`SpaceGate`, `DirListing`, `InodeTable`)
#   3. Kani 0.68.0 bounded model checking (6 harnesses with `kani::cover!` non-vacuity)
#   4. Seeded semantic mutant gate (11 Verus + 7 Kani = 18 mutants killed)
#   5. Live Cargo + `proptest!` differential grounding against upstream-main (`6d4508018aad`)
#   6. Unmodified upstream `capsem-core` VirtioFS space, host_disk & memory-budget tests (`0` skipped)
#
# Safe over non-interactive SSH (`exec </dev/null`), leaves sibling `capsem`
# untouched, and keeps all Cargo target directories on disk (never `/tmp`).
set -euo pipefail
exec </dev/null

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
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
CACHE_BASE="${VIRTIOFS_BUDGETS_CACHE_BASE:-$HOME/.cache/fv-pilots/virtiofs-budgets-cache}"
GROUNDING_TARGET_DIR="${CARGO_TARGET_DIR:-$CACHE_BASE/grounding-target}"
UPSTREAM_CACHE_AUTH="${VIRTIOFS_BUDGETS_UPSTREAM_CACHE_AUTH:-$CACHE_BASE/upstream-authority}"
UPSTREAM_TARGET_DIR="$UPSTREAM_CACHE_AUTH/cache/target/cargo"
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
CAPSEM_REPO="${CAPSEM_REPO:-$HOME/capsem}"
UPSTREAM_COMMIT="6d4508018aad"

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
echo "Capsem v0.8.0 VirtioFS Budgets & SpaceGate Pilot (Phase 1 + Phase 2)"
echo "Pilot Root:  $ROOT"
echo "Capsem Repo: $CAPSEM_REPO"
echo "Verus:       $("$VERUS_BIN" --version | tr '\n' ' ')"
echo "Kani:        $(cargo-kani --version | tr '\n' ' ')"
echo "Rustc/Cargo: $(rustc --version) / $(cargo --version)"
echo "========================================================================"

echo ""
echo "=== [1/6] Zero-TCB & Proof Hygiene Audit ==="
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
echo "=== [3/6] Kani 0.68.0 Harnesses (6 Harnesses with kani::cover! Non-Vacuity) ==="
CARGO_TARGET_DIR="$KANI_TARGET_BASE/unit" \
  cargo test --manifest-path "$ROOT/kani-harnesses/Cargo.toml" </dev/null | tee "$TMP_LOG_DIR/kani_unit.log"
assert_zero_skipped_cargo "$TMP_LOG_DIR/kani_unit.log" "kani-harnesses-unit"

KANI_HARNESSES=(
  kani_disk_reserve_bounds_and_monotonicity
  kani_space_gate_transitions_and_saturation
  kani_space_gate_statfs_withholding_and_alignment
  kani_dir_listing_push_budget_and_iter_from
  kani_dir_handle_table_budget_conservation_and_restore
  kani_inode_table_bijection_budget_and_rename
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
echo "=== [4/6] Two-Phase Verus (11) & Kani (7) Seeded Semantic Mutant Gate ==="
VERUS_MUTANTS=(
  "M1_sg_drop_recheck_bytes:mutant_sg_drop_recheck_bytes:Drop RECHECK_BYTES (64 MiB) write-flood trigger"
  "M2_sg_flip_floor_cmp:mutant_sg_flip_floor_cmp:Flip < to <= on write_floor boundary"
  "M3_sg_reset_written_zero:mutant_sg_reset_written_zero:Reset written=0 instead of written=bytes on recheck"
  "M4_sg_omit_statfs_withheld:mutant_sg_omit_statfs_withheld:Omit withheld subtraction in do_statfs"
  "M5_sg_fail_closed_on_err:mutant_sg_fail_closed_on_err:Fail closed instead of fail-open when space() errors"
  "M6_dl_mutate_on_enomem:mutant_dl_mutate_on_enomem:Mutate DirListing::names before checking budget (breaks ENOMEM atomicity)"
  "M7_dl_leak_on_release:mutant_dl_leak_on_release:Leak dir_bytes on RELEASEDIR"
  "M8_dl_ignore_max_cap:mutant_dl_ignore_max_cap:Ignore MAX_DIR_LISTING_BYTES cap in DirListing::push"
  "M9_it_orphan_by_path:mutant_it_orphan_by_path_on_forget:Leave stale by_path entry on InodeTable::remove"
  "M10_it_allow_forget_root:mutant_it_allow_forget_root:Allow forget() to evict root inode 1"
  "M11_it_skip_rename_inv:mutant_it_skip_rename_invalidate_dest:Skip invalidate_file(new_path) on file rename overwrite"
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
  "KM1:mutant_sg_drop_recheck_bytes:kani_space_gate_transitions_and_saturation"
  "KM2:mutant_sg_flip_floor_cmp:kani_space_gate_transitions_and_saturation"
  "KM3:mutant_sg_reset_written_zero:kani_space_gate_transitions_and_saturation"
  "KM4:mutant_sg_omit_statfs_withheld:kani_space_gate_statfs_withholding_and_alignment"
  "KM5:mutant_dl_mutate_on_enomem:kani_dir_listing_push_budget_and_iter_from"
  "KM6:mutant_dl_leak_on_release:kani_dir_handle_table_budget_conservation_and_restore"
  "KM7:mutant_it_orphan_by_path_on_forget:kani_inode_table_bijection_budget_and_rename"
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

DETACHED_WT="${VIRTIOFS_BUDGETS_WORKTREE_DIR:-$CACHE_BASE/worktree-capsem}"
git -C "$CAPSEM_REPO" worktree remove --force "$DETACHED_WT" >/dev/null 2>&1 || rm -rf "$DETACHED_WT"
git -C "$CAPSEM_REPO" worktree prune >/dev/null 2>&1 || true
git -C "$CAPSEM_REPO" worktree add --force --detach "$DETACHED_WT" "$UPSTREAM_COMMIT" >/dev/null 2>&1

echo ""
echo "=== [5/6] Live Cargo + proptest! Differential Grounding (20,480 cases + 12 SHA-256 pins, 0 skipped) ==="
GROUNDING_WORK="$CACHE_BASE/grounding-work"
mkdir -p "$GROUNDING_WORK/src" "$GROUNDING_WORK/tests"
rm -rf "$GROUNDING_WORK/proptest-regressions"
cp "$ROOT/rust-grounding/src/lib.rs" "$GROUNDING_WORK/src/lib.rs"
cp "$ROOT/rust-grounding/tests/grounding.rs" "$GROUNDING_WORK/tests/grounding.rs"
sed -i "s|../../../../../capsem|$DETACHED_WT|g" "$GROUNDING_WORK/src/lib.rs"
sed -e "s|../../../../capsem|$DETACHED_WT|g" \
    -e "s|../kani-harnesses|$ROOT/kani-harnesses|g" \
    "$ROOT/rust-grounding/Cargo.toml" >"$GROUNDING_WORK/Cargo.toml"
CAPSEM_AUDIT_ROOT="$DETACHED_WT" \
  CARGO_TARGET_DIR="$GROUNDING_TARGET_DIR" \
  cargo test --manifest-path "$GROUNDING_WORK/Cargo.toml" --test grounding -- --nocapture </dev/null \
  | tee "$TMP_LOG_DIR/grounding.log"
assert_zero_skipped_cargo "$TMP_LOG_DIR/grounding.log" "rust-grounding"

echo ""
echo "=== [6/6] Unmodified Upstream capsem-core SpaceGate, HostDisk & Budget Tests (0 skipped) ==="
run_upstream_test() {
  local label="$1" filter="$2"
  local log="$TMP_LOG_DIR/upstream_${label}.log"
  (
    cd "$DETACHED_WT"
    CAPSEM_CACHE_AUTHORITY="$UPSTREAM_CACHE_AUTH" \
      CARGO_TARGET_DIR="$UPSTREAM_TARGET_DIR" \
      cargo test --locked -p capsem-core --lib "$filter" </dev/null
  ) | tee "$log"
  assert_zero_skipped_cargo "$log" "$label"
}

run_upstream_test "space_tests" "hypervisor::kvm::virtio_fs::space_tests"
run_upstream_test "host_disk" "host_disk"
run_upstream_test "dir_listing" "hypervisor::fuse::dir_listing::tests"
run_upstream_test "file_handles" "hypervisor::fuse::file_handles::tests"
run_upstream_test "inode_table" "hypervisor::fuse::inode_table::tests"
run_upstream_test "budget_tests" "hypervisor::kvm::virtio_fs::budget_tests"

ELAPSED="$(( $(date +%s) - START_EPOCH ))"
echo ""
echo "========================================================================"
echo "ALL 6 STAGES PASSED in ${ELAPSED}s (0 skipped tests, 0-LoC Verus TCB)"
echo "  Verus:   ${VERUS_SUMMARY}"
echo "  Kani:    ${#KANI_HARNESSES[@]}/${#KANI_HARNESSES[@]} harnesses (${TOTAL_COVERS} kani::cover! SATISFIED, 0 UNSATISFIABLE)"
echo "  Mutants: ${VERUS_KILLED}/${#VERUS_MUTANTS[@]} Verus + ${KANI_KILLED}/${#KANI_MUTANTS[@]} Kani killed"
echo "========================================================================"
