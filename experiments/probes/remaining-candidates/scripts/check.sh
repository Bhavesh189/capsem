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

# Reproducible verification gate for probes on remaining Capsem
# pilot candidates C-05 delta, C-06 B2, C-07 B5 + c1018eacb source pin check.
#
# Run on an x86_64 Linux host with Verus/Kani (`~/.cache/fv-tools/{verus,kani}`)
# and isolated `~/.cache/fv-probes/remaining-candidates/` target/work directories.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS_BIN="${VERUS_BIN:-$HOME/.cache/fv-tools/verus/verus-x86-linux/verus}"
KANI_HOME_DIR="${KANI_HOME:-$HOME/.cache/fv-tools/kani/kani-home}"
KANI_BIN_DIR="${KANI_BIN_DIR:-$HOME/.cache/fv-tools/kani/bin}"
PROBE_CACHE="${PROBE_CACHE:-$HOME/.cache/fv-probes/remaining-candidates}"
TARGET_BASE="${CARGO_TARGET_DIR:-$PROBE_CACHE/target}"

if [[ -d "$KANI_BIN_DIR" ]]; then
  export PATH="$KANI_BIN_DIR:$PATH"
fi
if [[ -d "$HOME/.cargo/bin" && ":$PATH:" != *":$HOME/.cargo/bin:"* ]]; then
  export PATH="$HOME/.cargo/bin:$PATH"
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

CAPSEM_ROOT="${CAPSEM_ROOT:-}"
if [[ -z "$CAPSEM_ROOT" ]]; then
  for cand in \
    "$HOME/.cache/fv-tools/capsem-unmodified-head" \
    "$ROOT/../../../../capsem" \
    "$ROOT/../../../capsem" \
    "$HOME/capsem"; do
    if [[ -d "$cand/crates/capsem-core" ]]; then
      CAPSEM_ROOT="$(cd "$cand" && pwd)"
      break
    fi
  done
fi
if [[ -z "$CAPSEM_ROOT" || ! -d "$CAPSEM_ROOT/crates/capsem-core" ]]; then
  echo "ERROR: Could not locate Capsem c1018eacb tree; set CAPSEM_ROOT=/path/to/capsem" >&2
  exit 1
fi

TMP_LOG_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_LOG_DIR"' EXIT
mkdir -p "$TARGET_BASE"

echo "========================================================================"
echo "Remaining Capsem Pilot Candidate Probes"
echo "Root:        $ROOT"
echo "CAPSEM_ROOT: $CAPSEM_ROOT"
echo "TargetBase:  $TARGET_BASE"
echo "Verus:       $("$VERUS_BIN" --version | tr '\n' ' ')"
echo "Kani:        $(cargo-kani --version | tr '\n' ' ')"
echo "========================================================================"

echo ""
echo "=== [1/5] TCB & Source Hygiene Audit (0 assume/admit/external_body/unsafe) ==="
python3 - "$ROOT" <<'PY'
import pathlib, re, sys

root = pathlib.Path(sys.argv[1])
proof_files = [
    root / "c05-dns-egress" / "dns_egress_verus.rs",
    root / "c06-mitm-decompression" / "decompression_verus.rs",
    root / "c07-vsock-control" / "vsock_control_verus.rs",
]
forbidden = [
    (re.compile(r"\bassume\s*\("), "assume("),
    (re.compile(r"\badmit\s*\("), "admit("),
    (re.compile(r"external_body"), "external_body"),
    (re.compile(r"external_fn_specification"), "external_fn_specification"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"\b(todo|unimplemented)!\s*\("), "todo!/unimplemented!"),
]
bad = []
for f in proof_files:
    for lineno, line in enumerate(f.read_text().splitlines(), 1):
        code = line.split("//", 1)[0]
        for pat, label in forbidden:
            if pat.search(code):
                bad.append(f"{f.relative_to(root)}:{lineno}: forbidden `{label}`")
if bad:
    for b in bad:
        print("FAIL:", b, file=sys.stderr)
    sys.exit(1)
print(f"OK: 0 assume/admit/external_body/unsafe across {len(proof_files)} Verus proof modules")
PY

echo ""
echo "=== [2/5] Verus 0.2026.11.21 Proofs (C-05, C-06/B2, C-07/B5) + 9 Seeded Mutants ==="
run_verus_pass() {
  local name="$1" file="$2"
  "$VERUS_BIN" --triggers-mode silent --time "$file" </dev/null | tee "$TMP_LOG_DIR/$name.log"
  if ! grep -q "0 errors" "$TMP_LOG_DIR/$name.log"; then
    echo "FAIL: Verus $name reported errors" >&2
    exit 1
  fi
}

run_verus_pass "c05" "$ROOT/c05-dns-egress/dns_egress_verus.rs"
run_verus_pass "c06" "$ROOT/c06-mitm-decompression/decompression_verus.rs"
run_verus_pass "c07" "$ROOT/c07-vsock-control/vsock_control_verus.rs"

run_verus_mutant() {
  local name="$1" flag="$2" file="$3"
  local log="$TMP_LOG_DIR/$name.log"
  if "$VERUS_BIN" --triggers-mode silent --cfg "$flag" "$file" </dev/null >"$log" 2>&1; then
    echo "FAIL: Verus mutant $name ($flag) unexpectedly PASSED!" >&2
    exit 1
  fi
  if ! grep -Eq "verification results:: [0-9]+ verified, [1-9][0-9]* errors" "$log"; then
    echo "FAIL: Verus mutant $name ($flag) failed without SMT verification errors (compile/CLI error?):" >&2
    tail -n 30 "$log" >&2
    exit 1
  fi
  local summary
  summary="$(grep -E "verification results::" "$log" | head -n 1 || true)"
  echo "OK: KILLED Verus mutant $name ($flag) -> $summary"
}

run_verus_mutant "MV1_c05_cross_family" "mutant_c05_cross_family_redirect" "$ROOT/c05-dns-egress/dns_egress_verus.rs"
run_verus_mutant "MV2_c05_cache_before_sec" "mutant_c05_cache_before_security" "$ROOT/c05-dns-egress/dns_egress_verus.rs"
run_verus_mutant "MV3_c05_cache_servfail" "mutant_c05_cache_servfail" "$ROOT/c05-dns-egress/dns_egress_verus.rs"
run_verus_mutant "MV4_c06_unbounded_hdr" "mutant_c06_unbounded_header" "$ROOT/c06-mitm-decompression/decompression_verus.rs"
run_verus_mutant "MV5_c06_latch_stream_end" "mutant_c06_latch_stream_end" "$ROOT/c06-mitm-decompression/decompression_verus.rs"
run_verus_mutant "MV6_c06_cap_off_by_one" "mutant_c06_cap_off_by_one" "$ROOT/c06-mitm-decompression/decompression_verus.rs"
run_verus_mutant "MV7_c07_stopped_to_running" "mutant_c07_allow_stopped_to_running" "$ROOT/c07-vsock-control/vsock_control_verus.rs"
run_verus_mutant "MV8_c07_guest_file_handshake" "mutant_c07_guest_file_in_handshaking" "$ROOT/c07-vsock-control/vsock_control_verus.rs"
run_verus_mutant "MV9_c07_b5_keep_clear" "mutant_c07_b5_keep_clear" "$ROOT/c07-vsock-control/vsock_control_verus.rs"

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
echo "=== [3/5] Kani 0.68.0 Harnesses (C-05 Delta, C-06 Header/Cap, C-07 HostState) + 5 Mutants ==="
run_kani_job() {
  local crate_dir="$1" target_sub="$2" harness="$3"
  (
    cd "$crate_dir"
    CARGO_TARGET_DIR="$TARGET_BASE/$target_sub" \
      cargo kani --harness "$harness" --output-format regular </dev/null >"$TMP_LOG_DIR/$harness.log" 2>&1
  )
}

run_kani_job "$ROOT/c05-dns-egress/kani-egress" "kani-c05-redirect" "kani_c05_redirect_family_filter" &
P1=$!
run_kani_job "$ROOT/c05-dns-egress/kani-egress" "kani-c05-dot" "kani_c05_redirect_trailing_dot_equivalence" &
P2=$!
run_kani_job "$ROOT/c05-dns-egress/kani-egress" "kani-c05-wire" "kani_c05_guest_wire_is_answered_by" &
P3=$!
run_kani_job "$ROOT/c06-mitm-decompression/kani-probe" "kani-c06-hdr" "kani_c06_parse_gzip_header_no_panic" &
P4=$!
run_kani_job "$ROOT/c06-mitm-decompression/kani-probe" "kani-c06-cap" "kani_c06_cap_decoded_bounds" &
P5=$!
run_kani_job "$ROOT/c07-vsock-control/kani-host-state" "kani-c07-dag" "kani_c07_host_state_dag_and_sink" &
P6=$!
run_kani_job "$ROOT/c07-vsock-control/kani-host-state" "kani-c07-msg" "kani_c07_message_phase_isolation" &
P7=$!

KANI_HARNESSES=(
  kani_c05_redirect_family_filter
  kani_c05_redirect_trailing_dot_equivalence
  kani_c05_guest_wire_is_answered_by
  kani_c06_parse_gzip_header_no_panic
  kani_c06_cap_decoded_bounds
  kani_c07_host_state_dag_and_sink
  kani_c07_message_phase_isolation
)
KANI_PIDS=("$P1" "$P2" "$P3" "$P4" "$P5" "$P6" "$P7")
for i in "${!KANI_HARNESSES[@]}"; do
  h="${KANI_HARNESSES[$i]}"
  if ! wait "${KANI_PIDS[$i]}"; then
    echo "FAIL: Kani harness $h failed!" >&2
    tail -n 30 "$TMP_LOG_DIR/$h.log" >&2
    exit 1
  fi
  grep -q "VERIFICATION:- SUCCESSFUL" "$TMP_LOG_DIR/$h.log"
  assert_kani_cover_satisfied "$TMP_LOG_DIR/$h.log" "$h"
done

run_kani_mutant() {
  local name="$1" crate_dir="$2" target_sub="$3" flag="$4" harness="$5"
  local log="$TMP_LOG_DIR/$name.log"
  if (
    cd "$crate_dir"
    CARGO_TARGET_DIR="$TARGET_BASE/$target_sub" \
      RUSTFLAGS="--cfg $flag" \
      cargo kani --harness "$harness" </dev/null >"$log" 2>&1
  ); then
    echo "FAIL: Kani mutant $name ($flag) unexpectedly PASSED!" >&2
    exit 1
  fi
  if ! grep -q "VERIFICATION:- FAILED" "$log"; then
    echo "FAIL: Kani mutant $name ($flag) failed without VERIFICATION:- FAILED (compile/ICE/CLI error?):" >&2
    tail -n 30 "$log" >&2
    exit 1
  fi
  local check_line
  check_line="$(grep -E "Failed Checks:" "$log" | head -n 1 || true)"
  echo "OK: KILLED Kani mutant $name ($flag) -> $check_line"
}

run_kani_mutant "MK1_c05_cross_family" "$ROOT/c05-dns-egress/kani-egress" "kani-mk1" "mutant_c05_cross_family_redirect" "kani_c05_redirect_family_filter" &
PM1=$!
run_kani_mutant "MK2_c05_skip_qr" "$ROOT/c05-dns-egress/kani-egress" "kani-mk2" "mutant_c05_skip_qr_check" "kani_c05_guest_wire_is_answered_by" &
PM2=$!
run_kani_mutant "MK3_c06_fextra_oob" "$ROOT/c06-mitm-decompression/kani-probe" "kani-mk3" "mutant_c06_fextra_oob" "kani_c06_parse_gzip_header_no_panic" &
PM3=$!
run_kani_mutant "MK4_c06_cap_off_by_one" "$ROOT/c06-mitm-decompression/kani-probe" "kani-mk4" "mutant_c06_cap_off_by_one" "kani_c06_cap_decoded_bounds" &
PM4=$!
run_kani_mutant "MK5_c07_stopped_running" "$ROOT/c07-vsock-control/kani-host-state" "kani-mk5" "mutant_c07_allow_stopped_to_running" "kani_c07_host_state_dag_and_sink" &
PM5=$!
KANI_MUTANT_PIDS=("$PM1" "$PM2" "$PM3" "$PM4" "$PM5")
KANI_MUTANT_FAIL=0
for pid in "${KANI_MUTANT_PIDS[@]}"; do
  if ! wait "$pid"; then
    KANI_MUTANT_FAIL=1
  fi
done
if [[ "$KANI_MUTANT_FAIL" -ne 0 ]]; then
  exit 1
fi

echo ""
echo "=== [4/5] Cargo Unit Tests + Live capsem-core (c1018eacb) Bug & Differential Bridge (0 skipped) ==="
CARGO_TARGET_DIR="$TARGET_BASE/cargo-c05" cargo test --manifest-path "$ROOT/c05-dns-egress/kani-egress/Cargo.toml" </dev/null

WORK_BRIDGE="$PROBE_CACHE/live-bridge-work"
rm -rf "$WORK_BRIDGE"
mkdir -p "$WORK_BRIDGE/src" "$WORK_BRIDGE/tests"
cp "$ROOT/live-capsem-bridge/src/lib.rs" "$WORK_BRIDGE/src/lib.rs"
cp "$ROOT/live-capsem-bridge/tests/live_probes.rs" "$WORK_BRIDGE/tests/live_probes.rs"
cat > "$WORK_BRIDGE/Cargo.toml" <<EOF
[package]
name = "remaining-candidates-live-bridge"
version = "0.1.0"
edition = "2021"
publish = false

[dependencies]
anyhow = "1"
bytes = "1"
capsem-core = { path = "$CAPSEM_ROOT/crates/capsem-core" }
capsem-proto = { path = "$CAPSEM_ROOT/crates/capsem-proto" }
flate2 = "1"
futures = "0.3"
hickory-proto = "0.26.3"
http-body-util = "0.1"
hyper = "1"
tokio = { version = "1", features = ["macros", "rt"] }

[patch.crates-io]
vte = { path = "$CAPSEM_ROOT/third_party/rust/vte" }
EOF
if [[ -f "$CAPSEM_ROOT/Cargo.lock" ]]; then
  cp "$CAPSEM_ROOT/Cargo.lock" "$WORK_BRIDGE/Cargo.lock"
fi

CARGO_TARGET_DIR="$TARGET_BASE/live-bridge" \
  cargo test --manifest-path "$WORK_BRIDGE/Cargo.toml" </dev/null

echo ""
echo "=== [5/5] c1018eacb Source SHA-256 & Remainder Triage LoC Verification ==="
python3 - "$CAPSEM_ROOT" <<'PY'
import hashlib, pathlib, sys

root = pathlib.Path(sys.argv[1])
pins = [
    ("crates/capsem-core/src/net/parsers/dns_parser.rs", "6637c3b74814feb5a5007e94b9be65fbdf4183db71cf9e86edca35e5b3241c15"),
    ("crates/capsem-core/src/net/mitm_proxy/decompression_hook.rs", "aa4a60974d5cfd69408e63b779d950f9d95567ae2ced96b82cbf676394992cfd"),
    ("crates/capsem-core/src/host_state.rs", "fab11aedbd836260da8f508a7238f51b1f6ae4b5211c3d7cee74dc1b37b88bd7"),
    ("crates/capsem-agent/src/control_reader.rs", "d4b6bf1990686b0e0091e22251e032aa67afdf538e7a2ae4894ec8e081c19140"),
]
for rel, expected in pins:
    digest = hashlib.sha256((root / rel).read_bytes()).hexdigest()
    if digest != expected:
        print(f"FAIL: SHA-256 mismatch for {rel}: got {digest}, expected {expected}", file=sys.stderr)
        sys.exit(1)
    print(f"OK: {rel} sha256={digest[:16]}... ({len((root / rel).read_text().splitlines())} LoC)")
PY

echo ""
echo "========================================================================"
echo "ALL REMAINING-CANDIDATES PROBE CHECKS PASSED"
echo "  - Verus 0.2026.11.21: 3 modules verified, 9/9 seeded mutants killed"
echo "  - Kani 0.68.0: 7/7 harnesses verified + cover! SATISFIED, 5/5 mutants killed"
echo "  - Live c1018eacb Cargo bridge: all unit + B2a/B2b/B5 reproduction tests passed (0 skipped)"
echo "========================================================================"
