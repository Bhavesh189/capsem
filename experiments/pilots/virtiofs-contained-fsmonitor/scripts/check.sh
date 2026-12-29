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

# End-to-end reproducible verification, TCB hygiene audit, 7-mutant anti-vacuity gate,
# live `proptest!` differential grounding, and detached-worktree `03-virtiofs-contained-dir.patch`
# + Citadel guard suite for Full Pilot C-08.
#
# Designed to run cleanly while leaving any sibling `capsem` checkout and
# shared host Cargo target cache completely untouched.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
REPO_ROOT="$(cd "$ROOT/../.." && pwd -P)"
PARENT_ROOT="$(cd "$ROOT/../../.." && pwd -P)"

export PATH="$HOME/.local/bin:$HOME/.cargo/bin:$PATH"
VERUS_BIN="${VERUS_BIN:-$HOME/.cache/fv-tools/verus/verus-x86-linux/verus}"
if [[ ! -x "$VERUS_BIN" ]]; then
  VERUS_BIN="$(command -v verus || true)"
fi
if [[ -z "$VERUS_BIN" || ! -x "$VERUS_BIN" ]]; then
  echo "ERROR: verus binary not found (expected ~/.cache/fv-tools/verus/verus-x86-linux/verus)" >&2
  exit 1
fi

# Keep Cargo build directories on disk (not `/tmp` tmpfs).
CACHE_BASE="${C08_CACHE_BASE:-$HOME/.cache/fv-tools/c08-pilot-cache}"
GROUNDING_TARGET_DIR="${CARGO_TARGET_DIR:-$CACHE_BASE/grounding-target}"
PATCHED_CACHE_AUTH="$CACHE_BASE/patched-capsem-authority"
PATCHED_TARGET_DIR="$PATCHED_CACHE_AUTH/cache/target/cargo"
mkdir -p "$GROUNDING_TARGET_DIR" "$PATCHED_TARGET_DIR"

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

PATCH_FILE="${C08_PATCH_FILE:-$REPO_ROOT/probes/type-system-frontier/patches/03-virtiofs-contained-dir.patch}"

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

START_EPOCH="$(date +%s)"

echo "========================================================================"
echo "Pilot C-08: VirtioFS ContainedDir, FuseProcessor (B4) & FsMonitor CORE"
echo "Pilot Root:  $ROOT"
echo "Capsem Repo: $CAPSEM_REPO"
echo "Verus:       $("$VERUS_BIN" --version | tr '\n' ' ')"
echo "Rustc/Cargo: $(rustc --version) / $(cargo --version)"
echo "========================================================================"

echo ""
echo "=== [1/5] TCB & Spec/Proof Hygiene Audit (syscall_tcb.rs <= 80 LoC, 0 assume/external_body outside TCB) ==="
python3 -B "$ROOT/scripts/audit_tcb.py" "$ROOT" </dev/null

echo ""
echo "=== [2/5] Verus 0.2026.11.21 Full C-08 Verification (Slices 8A + 8B + 8C + 8D) ==="
"$VERUS_BIN" --triggers-mode silent --time "$ROOT/verus/main.rs" | tee "$TMP_LOG_DIR/verus_main.log"
if ! grep -Eq "verification results:: [1-9][0-9]* verified, 0 errors" "$TMP_LOG_DIR/verus_main.log"; then
  echo "FAIL: Verus main verification did not report 0 errors!" >&2
  exit 1
fi

echo ""
echo "=== [3/5] Two-Phase Seeded Semantic Mutant Gate (9 Mutants Must Compile & Fail Verus Proof) ==="
MUTANTS=(
  "M1_drop_nofollow:mutant_drop_nofollow:Drop O_NOFOLLOW in ContainedDir descent/open"
  "M2_allow_dotdot_escape:mutant_allow_dotdot_escape:Allow '..' traversal above containment root"
  "M3_allow_trailing_slash:mutant_allow_trailing_slash_file:Allow trailing '/' symlink O_NOFOLLOW bypass"
  "M4_cross_root_rename_hardlink:mutant_allow_cross_root_rename_hardlink:Allow cross-root rename_to / hard_link escape"
  "M5_skip_defer_overflow_rewind:mutant_skip_defer_overflow_rewind:Drop FsMonitor defer_overflow baseline rewind"
  "M6_omit_ctime_check:mutant_omit_ctime_check:Omit ctime from SnapshotEntry equality (touch -r bypass)"
  "M7_overlay_skip_remove_symlink:mutant_overlay_skip_remove_symlink:Accept symlink in adopt_system_overlay without removal"
  "M8_statfs_leak_host_free:mutant_statfs_leak_host_free:Leak host statvfs f_bfree/f_ffree in VirtioFS do_statfs"
  "M9_statfs_ro_nonzero_free:mutant_statfs_ro_nonzero_free:Report non-zero free blocks/inodes on read-only VirtioFS share"
)

KILLED_COUNT=0
for entry in "${MUTANTS[@]}"; do
  IFS=":" read -r m_id m_flag m_desc <<<"$entry"
  log="$TMP_LOG_DIR/${m_id}.log"
  if "$VERUS_BIN" --triggers-mode silent --cfg "$m_flag" "$ROOT/verus/main.rs" >"$log" 2>&1; then
    echo "FAIL [$m_id]: semantic mutant ($m_flag) unexpectedly PASSED Verus!" >&2
    exit 1
  fi
  # Ensure mutant compiled cleanly through rustc/VIR and failed strictly on SMT verification (`verification results:: ... errors`), not a syntax/type error!
  if ! grep -Eq "verification results:: [0-9]+ verified, [1-9][0-9]* errors" "$log"; then
    echo "FAIL [$m_id]: mutant ($m_flag) failed to compile (stillborn syntax/type error instead of verification failure):" >&2
    cat "$log" >&2
    exit 1
  fi
  res_line="$(grep -E "verification results::" "$log" | head -n 1 | xargs)"
  err_line="$(grep -E "^error:" "$log" | head -n 1 || true)"
  echo "KILLED [$m_id] ($m_flag — $m_desc): $res_line | $err_line"
  KILLED_COUNT=$((KILLED_COUNT + 1))
done
echo "OK: $KILLED_COUNT/${#MUTANTS[@]} seeded semantic mutants killed (>= 4 required)"

assert_zero_skipped_cargo() {
  local logfile="$1" label="$2"
  if grep -Eq '[1-9][0-9]* ignored' "$logfile"; then
    echo "FAIL [$label]: non-zero ignored/skipped Rust tests detected!" >&2
    grep -E 'test result:' "$logfile" >&2
    exit 1
  fi
  if ! grep -Eq 'test result: ok\. [1-9][0-9]* passed; 0 failed; 0 ignored' "$logfile"; then
    echo "FAIL [$label]: expected >=1 passing tests with 0 failed and 0 ignored!" >&2
    tail -n 20 "$logfile" >&2
    exit 1
  fi
}

if [[ ! -d "$CAPSEM_REPO/.git" ]]; then
  echo "ERROR: capsem repository not found at $CAPSEM_REPO" >&2
  exit 1
fi
if [[ ! -f "$PATCH_FILE" ]]; then
  echo "ERROR: patch file not found at $PATCH_FILE" >&2
  exit 1
fi

# Deterministic worktree path (cleaned up on EXIT) so Capsem's `rustc-workspace-wrapper.sh`
# checkout-path hash reuses warm Cargo units on repeat runs (<30s warm vs ~350s cold).
DETACHED_WT="${C08_WORKTREE_DIR:-$CACHE_BASE/worktree-c08}"
git -C "$CAPSEM_REPO" worktree remove --force "$DETACHED_WT" >/dev/null 2>&1 || rm -rf "$DETACHED_WT"
git -C "$CAPSEM_REPO" worktree prune >/dev/null 2>&1 || true
git -C "$CAPSEM_REPO" worktree add --force --detach "$DETACHED_WT" c1018eacbcfb1d >/dev/null 2>&1

echo ""
echo "=== [4/5] Live Cargo + proptest! Differential Grounding Suite against upstream-main (c1018eacbcfb, 0 skipped) ==="
mkdir -p "$TMP_LOG_DIR/rust-grounding/src"
cp "$ROOT/rust-grounding/src/lib.rs" "$TMP_LOG_DIR/rust-grounding/src/lib.rs"
sed "s|../../../../capsem|$DETACHED_WT|g" "$ROOT/rust-grounding/Cargo.toml" >"$TMP_LOG_DIR/rust-grounding/Cargo.toml"
CAPSEM_AUDIT_ROOT="$DETACHED_WT" \
  CARGO_TARGET_DIR="$GROUNDING_TARGET_DIR" \
  cargo test --manifest-path "$TMP_LOG_DIR/rust-grounding/Cargo.toml" -- --nocapture \
  | tee "$TMP_LOG_DIR/grounding.log"
assert_zero_skipped_cargo "$TMP_LOG_DIR/grounding.log" "rust-grounding"

echo ""
echo "=== [5/5] Detached Worktree Verification of 03-virtiofs-contained-dir.patch + 4 Citadel Guards (0 skipped) ==="
git -C "$DETACHED_WT" apply "$PATCH_FILE"
echo "OK: Applied $(basename "$PATCH_FILE") cleanly onto detached worktree at c1018eacbcfb1d"

run_patched_cargo_test() {
  local label="$1"
  shift
  local log="$TMP_LOG_DIR/patched_${label}.log"
  (
    cd "$DETACHED_WT"
    CAPSEM_CACHE_AUTHORITY="$PATCHED_CACHE_AUTH" \
      CARGO_TARGET_DIR="$PATCHED_TARGET_DIR" \
      cargo test --locked "$@"
  ) | tee "$log"
  assert_zero_skipped_cargo "$log" "$label"
}

run_patched_cargo_test "capsem_foundation_contained" -p capsem-foundation --lib unix::contained
run_patched_cargo_test "capsem_core_overlay" -p capsem-core --lib session::overlay
run_patched_cargo_test "capsem_core_fs_monitor" -p capsem-core --lib fs_monitor
run_patched_cargo_test "capsem_core_fuse" -p capsem-core --lib hypervisor::fuse
run_patched_cargo_test "capsem_core_virtio_fs" -p capsem-core --lib hypervisor::kvm::virtio_fs

CITADEL_LOG="$TMP_LOG_DIR/citadel.log"
(
  cd "$DETACHED_WT"
  uv run --project "$DETACHED_WT/build_system" pytest \
    tests/citadel/test_guest_share_never_by_path.py \
    tests/citadel/test_system_overlay_outside_share.py \
    tests/citadel/test_fs_monitor_has_no_exclusions.py \
    tests/citadel/test_unix_boundary.py \
    -v
) | tee "$CITADEL_LOG"

if grep -Eqi '[1-9][0-9]* skipped' "$CITADEL_LOG"; then
  echo "FAIL [citadel]: skipped tests detected in Citadel run!" >&2
  exit 1
fi
grep -Eq '[1-9][0-9]* passed' "$CITADEL_LOG"

END_EPOCH="$(date +%s)"
ELAPSED="$((END_EPOCH - START_EPOCH))"

echo ""
echo "========================================================================"
echo "ALL PILOT C-08 VERIFICATION GATES PASSED in ${ELAPSED}s!"
echo "  1. TCB Audit:      verus/syscall_tcb.rs <= 80 LoC; 0 assume/external_body in spec & proofs"
echo "  2. Verus Triad:    $(grep -E 'verification results::' "$TMP_LOG_DIR/verus_main.log" | xargs)"
echo "  3. Mutant Gate:    ${KILLED_COUNT}/${#MUTANTS[@]} seeded semantic mutants killed (>= 4 required)"
echo "  4. Differential:   proptest! ContainedDir + FsMonitor 100k flood + B4 + SHA-256 pins (0 skipped)"
echo "  5. Patched Capsem: 03-virtiofs-contained-dir.patch + 4 Citadel guards green (0 skipped)"
echo "========================================================================"
