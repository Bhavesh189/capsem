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

# End-to-end reproducible verification, TCB hygiene audit, Verus 0.2026.11.21 proofs,
# Kani 0.68.0 bounded model checking (`kani::cover!` non-vacuity + auto B3/B3d catch),
# 8-mutant Verus + 4-mutant Kani + 4 live source-re-injected Capsem mutant gates,
# 1,600-case `proptest!` differential grounding against unmodified `upstream-main`, and
# detached-worktree `01-credential-broker-b3-query-redaction.patch` + Citadel verification
# for Full Pilot C-04.
#
# Safe over non-interactive SSH (`exec </dev/null` prevents stdin hangs) and leaves
# the sibling `capsem` checkout and any shared host Cargo target cache untouched.
set -euo pipefail
exec </dev/null

if [[ -n "${BASH_SOURCE[0]:-}" && -f "${BASH_SOURCE[0]}" ]]; then
  ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
else
  ROOT="$HOME/.cache/fv-pilots/credential-broker-grants"
fi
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

# Keep Cargo build directories on disk (not `/tmp` tmpfs).
CACHE_BASE="${C04_CACHE_BASE:-$HOME/.cache/fv-pilots/credential-broker-grants/cache}"
GROUNDING_TARGET_DIR="${CARGO_TARGET_DIR:-$CACHE_BASE/grounding-target}"
PATCHED_CACHE_AUTH="$CACHE_BASE/patched-capsem-authority"
PATCHED_TARGET_DIR="$PATCHED_CACHE_AUTH/cache/target/cargo"
KANI_TARGET_BASE="$CACHE_BASE/kani"
mkdir -p "$GROUNDING_TARGET_DIR" "$PATCHED_TARGET_DIR" "$KANI_TARGET_BASE"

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
PATCH_FILE="${C04_PATCH_FILE:-$ROOT/patches/01-credential-broker-b3-query-redaction.patch}"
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
echo "Pilot C-04: Credential Broker, Query Redaction (B3) & GrantAuthority"
echo "Pilot Root:  $ROOT"
echo "Capsem Repo: $CAPSEM_REPO"
echo "Verus:       $("$VERUS_BIN" --version | tr '\n' ' ')"
echo "Kani:        $(cargo-kani --version | tr '\n' ' ')"
echo "Rustc/Cargo: $(rustc --version) / $(cargo --version)"
echo "========================================================================"

echo ""
echo "=== [1/6] TCB & Spec/Proof Hygiene Audit (crypto_tcb.rs <= 80 LoC, 0 assume/external_body outside TCB) ==="
python3 "$ROOT/scripts/audit_tcb.py" "$ROOT" </dev/null

echo ""
echo "=== [2/6] Verus 0.2026.11.21 Full C-04 Verification (Slices 4A + 4B + 4C) ==="
"$VERUS_BIN" --triggers-mode silent --time "$ROOT/verus/main.rs" </dev/null | tee "$TMP_LOG_DIR/verus_main.log"
if ! grep -Eq "verification results:: [1-9][0-9]* verified, 0 errors" "$TMP_LOG_DIR/verus_main.log"; then
  echo "FAIL: Verus main verification did not report 0 errors!" >&2
  exit 1
fi

echo ""
echo "=== [3/6] Kani 0.68.0 Harnesses (kani::cover! Non-Vacuity) + Automatic B3/B3d Bug Catch ==="
CARGO_TARGET_DIR="$KANI_TARGET_BASE/unit" \
  cargo test --manifest-path "$ROOT/kani-harnesses/Cargo.toml" </dev/null | tee "$TMP_LOG_DIR/kani_unit.log"
assert_zero_skipped_cargo "$TMP_LOG_DIR/kani_unit.log" "kani-harnesses-unit"

KANI_HARNESSES=(
  kani_grant_authority_and_admission_invariants
  kani_host_is_or_under_non_spoofing
  kani_broker_provider_bound_injection
  kani_b3_span_redactor_complete
  kani_b3_production_len12_all_four_vectors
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

(
  cd "$ROOT/kani-harnesses"
  CARGO_TARGET_DIR="$KANI_TARGET_BASE/auto-b3" \
    RUSTFLAGS="--cfg check_unfixed_b3" \
    cargo kani --harness kani_b3_unfixed_redaction_fails_automatically --output-format regular
) </dev/null >"$TMP_LOG_DIR/kani_auto_b3.log" 2>&1 &
AUTO_B3_PID=$!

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

if wait "$AUTO_B3_PID"; then
  echo "FAIL [kani_b3_unfixed_redaction_fails_automatically]: unfixed B3 unexpectedly passed Kani!" >&2
  exit 1
fi
grep -q "Live Bug B3/B3d" "$TMP_LOG_DIR/kani_auto_b3.log"
echo "OK Kani [kani_b3_unfixed_redaction_fails_automatically]: CBMC autonomously caught unfixed B3/B3d"

echo ""
echo "=== [4/6] Two-Phase Verus (8) & Kani (4) Seeded Semantic Mutant Gate ==="
VERUS_MUTANTS=(
  "M1_ignore_runtime_id:mutant_grant_ignore_runtime_id:Ignore runtime UUID in GrantAuthority::admits"
  "M2_skip_generation_check:mutant_grant_skip_generation_check:Omit OAuth generation check in consent_current"
  "M3_skip_lock2_recheck:mutant_grant_skip_lock2_recheck:Skip Lock-2 re-validation after async token refresh"
  "M4_rebind_keep_old_handle:mutant_rebind_keep_old_handle:Retain old handle on GrantAuthority::rebind"
  "M5_admission_single_or_id:mutant_admission_single_snapshot_or_id_only:Ignore applied snapshot / check capability ID only"
  "M6_host_allow_nodot:mutant_host_allow_nodot_suffix:Allow non-dot suffix spoofing in host_is_or_under"
  "M7_all_provider_fallback:mutant_broker_all_provider_fallback:Allow all-provider fallback when provider_hint is None"
  "M8_b3_skip_plus_decode:mutant_b3_unfixed_encoder_only:Skip '+'-as-space decode in query redactor"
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
  "KM1:mutant_grant_ignore_runtime_id:kani_grant_authority_and_admission_invariants"
  "KM2:mutant_host_allow_nodot_suffix:kani_host_is_or_under_non_spoofing"
  "KM3:mutant_broker_all_provider_fallback:kani_broker_provider_bound_injection"
  "KM4:mutant_b3_unfixed_encoder_only:kani_b3_span_redactor_complete"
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
if [[ ! -f "$PATCH_FILE" ]]; then
  echo "ERROR: patch file not found at $PATCH_FILE" >&2
  exit 1
fi

DETACHED_WT="${C04_WORKTREE_DIR:-$CACHE_BASE/worktree-c04}"
git -C "$CAPSEM_REPO" worktree remove --force "$DETACHED_WT" >/dev/null 2>&1 || rm -rf "$DETACHED_WT"
git -C "$CAPSEM_REPO" worktree prune >/dev/null 2>&1 || true
git -C "$CAPSEM_REPO" worktree add --force --detach "$DETACHED_WT" "$UPSTREAM_COMMIT" >/dev/null 2>&1

echo ""
echo "=== [5/6] Live Cargo + proptest! Differential Grounding Suite (1,600 cases vs unmodified upstream-main, 0 skipped) ==="
GROUNDING_WORK="$CACHE_BASE/grounding-work"
mkdir -p "$GROUNDING_WORK/src"
rm -rf "$GROUNDING_WORK/proptest-regressions"
cp "$ROOT/rust-grounding/src/lib.rs" "$GROUNDING_WORK/src/lib.rs"
sed "s|../../../../capsem|$DETACHED_WT|g" "$ROOT/rust-grounding/Cargo.toml" >"$GROUNDING_WORK/Cargo.toml"
CAPSEM_AUDIT_ROOT="$DETACHED_WT" \
  CARGO_TARGET_DIR="$GROUNDING_TARGET_DIR" \
  cargo test --manifest-path "$GROUNDING_WORK/Cargo.toml" -- --nocapture </dev/null \
  | tee "$TMP_LOG_DIR/grounding.log"
assert_zero_skipped_cargo "$TMP_LOG_DIR/grounding.log" "rust-grounding"

echo ""
echo "=== [6/6] Detached Worktree Patch Check + Live Capsem Tests, 4 Source-Re-Injected Mutants & Citadel (0 skipped) ==="
git -C "$DETACHED_WT" apply --check "$PATCH_FILE"
git -C "$DETACHED_WT" apply "$PATCH_FILE"
echo "OK: git apply --check & git apply succeeded cleanly on detached worktree ($UPSTREAM_COMMIT)"

run_patched_cargo_test() {
  local label="$1"
  shift
  local log="$TMP_LOG_DIR/patched_${label}.log"
  (
    cd "$DETACHED_WT"
    CAPSEM_CACHE_AUTHORITY="$PATCHED_CACHE_AUTH" \
      CARGO_TARGET_DIR="$PATCHED_TARGET_DIR" \
      cargo test --locked "$@"
  ) </dev/null | tee "$log"
  assert_zero_skipped_cargo "$log" "$label"
}

run_patched_cargo_test "capsem_credentials_grants" -p capsem-credentials --lib grants
run_patched_cargo_test "capsem_core_credential_broker" -p capsem-core --lib credential_broker
run_patched_cargo_test "capsem_core_credential_grants" -p capsem-core --lib security_engine::tests::credential_grants

CITADEL_LOG="$TMP_LOG_DIR/citadel.log"
(
  cd "$DETACHED_WT"
  uv run --project "$DETACHED_WT/build_system" pytest \
    tests/citadel/test_stored_headers_are_redacted.py \
    -v
) </dev/null | tee "$CITADEL_LOG"
if grep -Eqi '[1-9][0-9]* skipped' "$CITADEL_LOG"; then
  echo "FAIL [citadel]: skipped tests detected!" >&2
  exit 1
fi
grep -Eq '[1-9][0-9]* passed' "$CITADEL_LOG"

echo "--- Re-injecting 4 semantic source mutants directly into live Capsem crates ---"
SOURCE_KILLED=0
check_live_source_mutant() {
  local sm_id="$1" file_rel="$2" py_mut="$3"
  shift 3
  cp "$DETACHED_WT/$file_rel" "$TMP_LOG_DIR/backup_$(basename "$file_rel")"
  python3 -c "$py_mut" "$DETACHED_WT/$file_rel" </dev/null
  local mlog="$TMP_LOG_DIR/live_${sm_id}.log"
  if (
    cd "$DETACHED_WT"
    CAPSEM_CACHE_AUTHORITY="$PATCHED_CACHE_AUTH" \
      CARGO_TARGET_DIR="$PATCHED_TARGET_DIR" \
      cargo test --locked "$@"
  ) </dev/null >"$mlog" 2>&1; then
    cp "$TMP_LOG_DIR/backup_$(basename "$file_rel")" "$DETACHED_WT/$file_rel"
    echo "FAIL [$sm_id]: live source-re-injected mutant unexpectedly PASSED cargo test!" >&2
    exit 1
  fi
  cp "$TMP_LOG_DIR/backup_$(basename "$file_rel")" "$DETACHED_WT/$file_rel"
  if ! grep -Eq "test result: FAILED\." "$mlog"; then
    echo "FAIL [$sm_id]: live source mutant failed to compile instead of failing tests:" >&2
    tail -n 25 "$mlog" >&2
    exit 1
  fi
  echo "KILLED Live Capsem Source Mutant [$sm_id] ($(grep -E 'test result: FAILED' "$mlog" | head -n 1 | xargs))"
  SOURCE_KILLED=$((SOURCE_KILLED + 1))
}

check_live_source_mutant "SM1_grants_ignore_runtime" "crates/capsem-credentials/src/grants.rs" \
  'import pathlib, sys; p=pathlib.Path(sys.argv[1]); s=p.read_text(); assert "grant.session == session" in s; p.write_text(s.replace("grant.session == session", "grant.session.session == session.session && grant.session.ownership == session.ownership", 1))' \
  -p capsem-credentials --lib grants

check_live_source_mutant "SM2_grants_skip_generation" "crates/capsem-credentials/src/grants.rs" \
  'import pathlib, sys; p=pathlib.Path(sys.argv[1]); s=p.read_text(); assert "a.generation == grant.generation && " in s; p.write_text(s.replace("a.generation == grant.generation && ", "", 1))' \
  -p capsem-credentials --lib grants

check_live_source_mutant "SM3_host_allow_nodot_spoof" "crates/capsem-core/src/credential_broker.rs" \
  'import pathlib, sys; p=pathlib.Path(sys.argv[1]); s=p.read_text(); old=".and_then(|prefix| prefix.strip_suffix(\x27.\x27))\n            .is_some_and(|prefix| !prefix.is_empty() && !prefix.ends_with(\x27.\x27))"; assert old in s; p.write_text(s.replace(old, ".is_some_and(|prefix| !prefix.is_empty())", 1))' \
  -p capsem-core --lib credential_broker::tests::host_binding

check_live_source_mutant "SM4_b3_skip_lowercase_and_plus" "crates/capsem-core/src/credential_broker.rs" \
  'import pathlib, sys; p=pathlib.Path(sys.argv[1]); s=p.read_text(); old="if bytes[pos] == b\x27+\x27 {\n        (b\x27 \x27, pos + 1)"; assert old in s; p.write_text(s.replace(old, "if false {\n        (b\x27 \x27, pos + 1)", 1))' \
  -p capsem-core --lib credential_broker::tests::b3_redaction

END_EPOCH="$(date +%s)"
ELAPSED="$((END_EPOCH - START_EPOCH))"

echo ""
echo "========================================================================"
echo "ALL PILOT C-04 VERIFICATION GATES PASSED in ${ELAPSED}s!"
echo "  1. TCB Audit:      verus/crypto_tcb.rs <= 80 LoC; 0 assume/external_body in spec & proofs"
echo "  2. Verus 0.2026:   $(grep -E 'verification results::' "$TMP_LOG_DIR/verus_main.log" | xargs)"
echo "  3. Kani 0.68.0:    5/5 harnesses VERIFIED (${TOTAL_COVERS} kani::cover! SATISFIED) + auto B3/B3d catch"
echo "  4. Mutant Gate:    ${VERUS_KILLED}/8 Verus + ${KANI_KILLED}/4 Kani + ${SOURCE_KILLED}/4 live source mutants killed"
echo "  5. Differential:   1,600 proptest! cases across live GrantAuthority, Admission & Broker (0 skipped)"
echo "  6. Patched Capsem: 01-credential-broker-b3-query-redaction.patch + Citadel green (0 skipped)"
echo "========================================================================"
