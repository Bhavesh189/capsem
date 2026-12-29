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

# Reproducible end-to-end verification, TCB audit, non-vacuity (`kani::cover!`),
# live bug catch (B3, B4), and seeded mutant kill gate for Track 3.
#
# Run on a Linux host with Verus 0.2026.11.21 and Kani 0.68.0 installed under
# `~/.cache/fv-tools/{verus,kani}` or on PATH).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPO_ROOT="$(cd "$ROOT/../.." && pwd)"
VERUS_BIN="${VERUS_BIN:-$HOME/.cache/fv-tools/verus/verus-x86-linux/verus}"
KANI_HOME_DIR="${KANI_HOME:-$HOME/.cache/fv-tools/kani/kani-home}"
KANI_BIN_DIR="${KANI_BIN_DIR:-$HOME/.cache/fv-tools/kani/bin}"
TARGET_BASE="${CARGO_TARGET_DIR:-$HOME/.cache/fv-tools/verus-kani-shootout-check-target}"

if [[ -d "$KANI_BIN_DIR" ]]; then
  export PATH="$KANI_BIN_DIR:$PATH"
fi
export KANI_HOME="$KANI_HOME_DIR"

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

TMP_LOG_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_LOG_DIR"' EXIT

mkdir -p "$TARGET_BASE"
JOBS_DNS="${KANI_DNS_JOBS:-5}"
JOBS_CRED="${KANI_CRED_JOBS:-3}"

echo "========================================================================"
echo "Track 3: Verus & Kani Empirical Shootout Gate"
echo "Root:  $ROOT"
echo "Verus: $("$VERUS_BIN" --version | tr '\n' ' ')"
echo "Kani:  $(cargo-kani --version | tr '\n' ' ')"
echo "========================================================================"

echo ""
echo "=== [1/6] TCB & Source Hygiene Audit (<= 80 LoC syscall TCB, 0 unapproved assume/external_body) ==="
python3 -B "$REPO_ROOT/scripts/audit_tcb.py" --pilot verus-kani-shootout "$ROOT" </dev/null

echo ""
echo "=== [2/6] Verus 0.2026.11.21 Proofs (ContainedDir/B4 + credential_broker/B3) + 4 Seeded Mutants ==="
"$VERUS_BIN" --triggers-mode silent --time "$ROOT/verus-contained/contained_proof.rs" | tee "$TMP_LOG_DIR/verus_b4.log"
grep -q "verification results:: 19 verified, 0 errors" "$TMP_LOG_DIR/verus_b4.log"

"$VERUS_BIN" --triggers-mode silent --time "$ROOT/credential-broker/verus-probe/credential_broker_verus.rs" | tee "$TMP_LOG_DIR/verus_b3.log"
grep -q "verification results:: 22 verified, 0 errors" "$TMP_LOG_DIR/verus_b3.log"

run_verus_mutant() {
  local name="$1" flag="$2" file="$3"
  local log="$TMP_LOG_DIR/$name.log"
  if "$VERUS_BIN" --triggers-mode silent --cfg "$flag" "$file" >"$log" 2>&1; then
    echo "FAIL: Verus mutant $name ($flag) unexpectedly PASSED!" >&2
    exit 1
  fi
  if ! grep -Eq "verification results:: [0-9]+ verified, [1-9][0-9]* errors" "$log"; then
    echo "FAIL: Verus mutant $name ($flag) failed without SMT verification errors (compile/CLI error?):" >&2
    cat "$log" >&2
    exit 1
  fi
  local summary
  summary="$(grep -E "verification results::" "$log" | head -n 1 || true)"
  echo "OK: KILLED Verus mutant $name ($flag) -> $summary"
}

run_verus_mutant "M1_contained_drop_nofollow" "mutant_drop_nofollow" "$ROOT/verus-contained/contained_proof.rs"
run_verus_mutant "M2_contained_skip_fstat" "mutant_skip_fstat_regular" "$ROOT/verus-contained/contained_proof.rs"
run_verus_mutant "M3_host_allow_nodot" "mutant_host_allow_nodot_suffix" "$ROOT/credential-broker/verus-probe/credential_broker_verus.rs"
run_verus_mutant "M4_b3_skip_plus" "mutant_b3_skip_plus_decode" "$ROOT/credential-broker/verus-probe/credential_broker_verus.rs"

echo ""
echo "=== [3/6] Cargo Equivalence & Unit Tests (0 skipped) ==="
CARGO_TARGET_DIR="$TARGET_BASE/cargo-dns" cargo test --manifest-path "$ROOT/kani-dns/Cargo.toml" --features hickory-probe
CARGO_TARGET_DIR="$TARGET_BASE/cargo-cred" cargo test --manifest-path "$ROOT/credential-broker/kani-probe/Cargo.toml"

assert_kani_cover_satisfied() {
  local logfile="$1" label="$2"
  if grep -q "Status: UNSATISFIABLE" "$logfile"; then
    echo "FAIL: $label had an UNSATISFIABLE kani::cover! check (vacuous harness!)" >&2
    grep -B 2 -A 2 "Status: UNSATISFIABLE" "$logfile" >&2
    exit 1
  fi
  local sat_count
  sat_count="$(grep -c "Status: SATISFIED" "$logfile" || true)"
  if [[ "$sat_count" -lt 1 ]]; then
    echo "FAIL: $label had 0 SATISFIED kani::cover! checks" >&2
    exit 1
  fi
  echo "OK: $label — $sat_count kani::cover! witness(es) SATISFIED, 0 UNSATISFIABLE"
}

echo ""
echo "=== [4/6] Kani 0.68.0 credential_broker (B3) Proofs + Automatic B3 Catcher + 2 Mutants ==="
CRED_HARNESSES=(
  kani_host_is_or_under_non_spoofing
  kani_b3_repaired_query_redaction_sound
  kani_b3_production_len12_witness_and_fix
)
CRED_PIDS=()
for h in "${CRED_HARNESSES[@]}"; do
  (
    cd "$ROOT/credential-broker/kani-probe"
    CARGO_TARGET_DIR="$TARGET_BASE/kani-cred-$h" \
      cargo kani --harness "$h" --output-format regular >"$TMP_LOG_DIR/$h.log" 2>&1
  ) &
  CRED_PIDS+=($!)
done
for i in "${!CRED_HARNESSES[@]}"; do
  h="${CRED_HARNESSES[$i]}"
  if ! wait "${CRED_PIDS[$i]}"; then
    echo "FAIL: Kani harness $h failed!" >&2
    tail -n 30 "$TMP_LOG_DIR/$h.log" >&2
    exit 1
  fi
  grep -q "VERIFICATION:- SUCCESSFUL" "$TMP_LOG_DIR/$h.log"
  assert_kani_cover_satisfied "$TMP_LOG_DIR/$h.log" "$h"
done

echo "--- Checking automatic Live Bug B3 discovery (--cfg check_unfixed_b3) ---"
if (
  cd "$ROOT/credential-broker/kani-probe"
  CARGO_TARGET_DIR="$TARGET_BASE/kani-cred-b3" \
    RUSTFLAGS="--cfg check_unfixed_b3" \
    cargo kani --harness kani_b3_unfixed_redaction_fails_automatically >"$TMP_LOG_DIR/kani_b3_catch.log" 2>&1
); then
  echo "FAIL: Unfixed B3 harness unexpectedly PASSED!" >&2
  exit 1
fi
grep -q "Live Bug B3" "$TMP_LOG_DIR/kani_b3_catch.log"
echo "OK: Kani automatically caught Live Bug B3 on unfixed redactor!"

run_kani_mutant() {
  local name="$1" crate_dir="$2" target_sub="$3" flag="$4" harness="$5"
  local log="$TMP_LOG_DIR/$name.log"
  if (
    cd "$crate_dir"
    CARGO_TARGET_DIR="$TARGET_BASE/$target_sub" \
      RUSTFLAGS="--cfg $flag" \
      cargo kani --harness "$harness" >"$log" 2>&1
  ); then
    echo "FAIL: Kani mutant $name ($flag) unexpectedly PASSED!" >&2
    exit 1
  fi
  if ! grep -q "VERIFICATION:- FAILED" "$log"; then
    echo "FAIL: Kani mutant $name ($flag) failed without VERIFICATION:- FAILED (compile/ICE/CLI error?):" >&2
    cat "$log" >&2
    exit 1
  fi
  local check_line
  check_line="$(grep -E "Failed Checks:" "$log" | head -n 1 || true)"
  echo "OK: KILLED Kani mutant $name ($flag) -> $check_line"
}

(
  run_kani_mutant "M5_kani_host_allow_nodot" "$ROOT/credential-broker/kani-probe" "kani-cred-m5" "mutant_host_allow_nodot_suffix" "kani_host_is_or_under_non_spoofing"
) &
PID_M5=$!
(
  run_kani_mutant "M6_kani_b3_skip_plus" "$ROOT/credential-broker/kani-probe" "kani-cred-m6" "mutant_b3_skip_plus_decode" "kani_b3_repaired_query_redaction_sound"
) &
PID_M6=$!
wait "$PID_M5"
wait "$PID_M6"

echo ""
echo "=== [5/6] Kani 0.68.0 DNS Fuzz-to-Formal Lift (4 Fuzz Targets + DomainMatcher) + 2 Mutants ==="
DNS_HARNESSES=(
  kani_domain_matcher_invariants
  kani_wire_parse_query_no_panic
  kani_wire_build_nxdomain
  kani_wire_build_servfail
  kani_wire_round_trip
)
DNS_PIDS=()
for h in "${DNS_HARNESSES[@]}"; do
  (
    cd "$ROOT/kani-dns"
    CARGO_TARGET_DIR="$TARGET_BASE/kani-dns-$h" \
      cargo kani --harness "$h" --output-format regular >"$TMP_LOG_DIR/$h.log" 2>&1
  ) &
  DNS_PIDS+=($!)
done
for i in "${!DNS_HARNESSES[@]}"; do
  h="${DNS_HARNESSES[$i]}"
  if ! wait "${DNS_PIDS[$i]}"; then
    echo "FAIL: Kani DNS harness $h failed!" >&2
    tail -n 30 "$TMP_LOG_DIR/$h.log" >&2
    exit 1
  fi
  grep -q "VERIFICATION:- SUCCESSFUL" "$TMP_LOG_DIR/$h.log"
  assert_kani_cover_satisfied "$TMP_LOG_DIR/$h.log" "$h"
done

# Run DNS mutants M7 & M8 in parallel (separate target dirs to avoid Cargo lock contention)
(
  run_kani_mutant "M7_kani_domain_wildcard_base" "$ROOT/kani-dns" "kani-dns-m7" "mutant_domain_wildcard_matches_base" "kani_domain_matcher_invariants"
) &
PID_M7=$!
(
  run_kani_mutant "M8_kani_dns_drop_ptr_guard" "$ROOT/kani-dns" "kani-dns-m8" "mutant_dns_drop_ptr_cycle_guard" "kani_wire_parse_query_no_panic"
) &
PID_M8=$!
wait "$PID_M7"
wait "$PID_M8"

echo ""
echo "=== [6/6] Empirical hickory-proto 0.26.3 Compatibility Probe (Reproducible Kani 0.68.0 ICE) ==="
if (
  cd "$ROOT/kani-dns"
  CARGO_TARGET_DIR="$TARGET_BASE/kani-hickory" \
    cargo kani --features hickory-probe --harness kani_hickory_parse_query_probe >"$TMP_LOG_DIR/kani_hickory.log" 2>&1
); then
  echo "INFO: hickory-proto 0.26.3 unexpectedly succeeded under Kani — update REPORT.md!"
else
  if grep -q "kani-compiler/src/intrinsics.rs:243:17" "$TMP_LOG_DIR/kani_hickory.log"; then
    echo "OK: Confirmed reproducible Kani 0.68.0 ICE on hickory-proto 0.26.3 (kani-compiler/src/intrinsics.rs:243:17)"
  else
    echo "INFO: hickory-proto 0.26.3 failed under Kani (see excerpt):"
    grep -E "error:|panicked at" "$TMP_LOG_DIR/kani_hickory.log" | head -n 5
  fi
fi

echo ""
echo "========================================================================"
echo "ALL TRACK 3 VERUS & KANI SHOOTOUT CHECKS PASSED!"
echo "  - Verus: 41/41 verified (19 ContainedDir/B4 + 22 credential_broker/B3), 4/4 mutants killed"
echo "  - Kani:  8/8 harnesses verified (5 DNS/DomainMatcher + 3 credential_broker), all kani::cover! SATISFIED"
echo "  - Live bugs caught: B3 (Kani symbolic + Verus witness), B4 (Verus TOCTOU counterexample)"
echo "  - Total seeded mutants killed in gate: 8/8 (>= 3 required), 0 skipped tests"
echo "========================================================================"
