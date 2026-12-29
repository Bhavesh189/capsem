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

# Reproducible verification gate for Track 1:
# 1. Builds & runs all unit tests in `type_system_frontier` (asserting 0 skipped/ignored).
# 2. Runs 5 negative `rustc` compile-fail probes proving Mutant M3 (both variants), P1, P2, and F1
#    are rejected by Rust's type checker with exact expected error codes.
# 3. Verifies every exported patch in `patches/*.patch` applies cleanly (`git apply --check`)
#    against a sibling `capsem` checkout (`upstream-main` `c1018eacbcfb`) when present.

set -euo pipefail

PROBE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
cd "$PROBE_DIR"

export PATH="${HOME}/.cargo/bin:${HOME}/.local/bin:${PATH}"
TARGET_DIR="${CARGO_TARGET_DIR:-${HOME}/.cache/fv-probes/type-system-frontier-target}"
export CARGO_TARGET_DIR="$TARGET_DIR"

echo "=== [1/3] Cargo unit tests (type_system_frontier, zero skipped) ==="
set +e
TEST_OUT="$(cargo test --locked 2>&1)"
TEST_RC=$?
set -e
printf '%s\n' "$TEST_OUT"
if [[ $TEST_RC -ne 0 ]]; then
    exit "$TEST_RC"
fi
if printf '%s\n' "$TEST_OUT" | grep -Eq '[1-9][0-9]* ignored'; then
    echo "ERROR: non-zero ignored/skipped tests detected!" >&2
    exit 1
fi

echo ""
echo "=== [2/3] Negative rustc compile-fail probes (5/5 type-level mutant kills) ==="
cargo build --locked --quiet
RLIB="$(ls -1 "${TARGET_DIR}/debug/libtype_system_frontier"*.rlib | head -n 1)"
if [[ -z "$RLIB" || ! -f "$RLIB" ]]; then
    echo "ERROR: could not locate compiled libtype_system_frontier.rlib in ${TARGET_DIR}/debug" >&2
    exit 1
fi

TMP_BIN="$(mktemp -d)"
cleanup() {
    rm -rf "$TMP_BIN"
}
trap cleanup EXIT

check_compile_fail() {
    local src="$1"
    local expected_code="$2"
    local label
    label="$(basename "$src" .rs)"
    set +e
    local err_out
    err_out="$(rustc --edition 2021 "$src" \
        --extern "type_system_frontier=${RLIB}" \
        -L "dependency=${TARGET_DIR}/debug/deps" \
        --out-dir "$TMP_BIN" 2>&1)"
    local rc=$?
    set -e
    if [[ $rc -eq 0 ]]; then
        echo "FAIL [$label]: expected compile failure ($expected_code), but rustc succeeded!" >&2
        exit 1
    fi
    if ! printf '%s\n' "$err_out" | grep -Eq "$expected_code"; then
        echo "FAIL [$label]: rustc failed without expected error code ($expected_code):" >&2
        printf '%s\n' "$err_out" >&2
        exit 1
    fi
    local first_err
    first_err="$(printf '%s\n' "$err_out" | grep -E '^error' | head -n 1)"
    echo "KILLED [$label]: $first_err"
}

check_compile_fail "compile_fail/m3_block_with_ask_id.rs" "E0559"
check_compile_fail "compile_fail/m3_omit_ask_guard.rs" "E0609"
check_compile_fail "compile_fail/p1_user_in_corp_band.rs" "E0308"
check_compile_fail "compile_fail/p2_forge_corp_field.rs" "E0423|E0603"
check_compile_fail "compile_fail/f1_bypass_contained.rs" "E0451|E0423|E0603"
echo "OK: 5/5 invalid security states & Mutant M3 rejected at compile time by rustc"

echo ""
echo "=== [3/3] Patch applicability check against capsem upstream-main (c1018eacbcfb) ==="
CAPSEM_REPO="${CAPSEM_REPO:-${CAPSEM_ROOT:-}}"
if [[ -z "$CAPSEM_REPO" ]]; then
    for cand in "$PROBE_DIR/../../../capsem" "$PROBE_DIR/../../../../capsem" "${HOME}/capsem"; do
        if [[ -d "$cand/.git" ]]; then
            CAPSEM_REPO="$(cd "$cand" && pwd -P)"
            break
        fi
    done
fi
if [[ -n "$CAPSEM_REPO" && -d "$CAPSEM_REPO/.git" ]]; then
    TMP_WT="$(mktemp -d)"
    git -C "$CAPSEM_REPO" worktree add --force --detach "$TMP_WT" c1018eacbcfb1d >/dev/null 2>&1
    for p in patches/*.patch; do
        [[ -f "$p" ]] || continue
        git -C "$TMP_WT" apply --check "$PROBE_DIR/$p"
        echo "APPLIES CLEANLY: $p ($(wc -l < "$p" | tr -d ' ') diff lines)"
    done
    git -C "$CAPSEM_REPO" worktree remove --force "$TMP_WT" >/dev/null 2>&1 || rm -rf "$TMP_WT"
    git -C "$CAPSEM_REPO" worktree prune >/dev/null 2>&1 || true
else
    echo "SKIP repo check: $CAPSEM_REPO not found"
fi

echo ""
echo "=== ALL TRACK 1 TYPE-SYSTEM FRONTIER CHECKS PASSED ==="
