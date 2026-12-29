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

# Reproducible Track 4 lightweight alternatives verification gate:
#   1. Z3 4.16.0 (QF_S) CEL + Sigma B1 witness synthesis, repair UNSAT proof & RT4 benchmarks
#   2. Zero-dependency Lean 4 oracle build (reusing starter-rule-decision/RuleDecision/Spec.lean)
#   3. Live capsem-core::security_engine <-> Lean 4 differential proptest! (10,000+ cases + 5 mutants)
#   4. Live/offline ecosystem metadata validation for Flux, Velvet, and Creusot
#
# Usage:
#   ./scripts/check.sh              # Full local check (or run on a Linux host with Z3/Lean/Rust)
#   ./scripts/check.sh --live-gh    # Also refresh ecosystem_audit.json from live `gh api`
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LIVE_GH=0
for arg in "$@"; do
  case "$arg" in
    --live-gh) LIVE_GH=1 ;;
    -h|--help)
      sed -n '16,23p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

for d in "$HOME/.elan/bin" "$HOME/.cargo/bin" "$HOME/.local/bin"; do
  if [ -d "$d" ] && [[ ":$PATH:" != *":$d:"* ]]; then
    export PATH="$d:$PATH"
  fi
done
if [ -d "$HOME/.cache/fv-tools/verus/verus-x86-linux" ] && ! command -v z3 >/dev/null 2>&1; then
  export PATH="$PATH:$HOME/.cache/fv-tools/verus/verus-x86-linux"
fi

echo "=== [1/4] Z3 4.16.0 (QF_S) CEL + Sigma B1 Witness, Fix Proof & RT4 Benchmarks ==="
python3 -m py_compile "$ROOT/scripts/z3_cel_sigma_b1.py" "$ROOT/scripts/audit_ecosystem_repos.py"
python3 "$ROOT/scripts/z3_cel_sigma_b1.py"

echo "=== [2/4] Zero-Dependency Pure Lean 4 Oracle Build ==="
(cd "$ROOT/lean-oracle" && lake build)
ORACLE_BIN="$ROOT/lean-oracle/.lake/build/bin/lean_oracle"
if [ ! -x "$ORACLE_BIN" ]; then
  echo "ERROR: Lean oracle binary missing at $ORACLE_BIN" >&2
  exit 1
fi
echo "OK: built $ORACLE_BIN"

echo "=== [3/4] Live capsem-core <-> Lean 4 Differential proptest! (>= 10,000 cases + 5 mutants) ==="
CAPSEM_ROOT_EXPLICIT=0
if [ -n "${CAPSEM_ROOT:-}" ]; then
  CAPSEM_ROOT_EXPLICIT=1
fi
CAPSEM_ROOT="${CAPSEM_ROOT:-}"
if [ -z "$CAPSEM_ROOT" ]; then
  for cand in \
    "$ROOT/../../../capsem" \
    "$ROOT/../../../../capsem" \
    "$ROOT/../../../../../capsem" \
    "$HOME/.cache/fv-tools/capsem-unmodified-head" \
    "$HOME/capsem"; do
    if [ -d "$cand/crates/capsem-core" ]; then
      CAPSEM_ROOT="$(cd "$cand" && pwd)"
      break
    fi
  done
fi
if [ -z "$CAPSEM_ROOT" ] || [ ! -d "$CAPSEM_ROOT/crates/capsem-core" ]; then
  echo "ERROR: Could not locate Capsem workspace; set CAPSEM_ROOT=/path/to/capsem" >&2
  exit 1
fi

CACHE_BASE="${HOME}/.cache/fv-tools/alternatives-shootout-bridge"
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
if { [ "$CAPSEM_ROOT_EXPLICIT" = "0" ] || [ -n "${ALT_SHOOTOUT_CAPSEM_REF:-}" ]; } && [ -e "$CAPSEM_ROOT/.git" ]; then
  TARGET_REF="${ALT_SHOOTOUT_CAPSEM_REF:-upstream-main}"
  if git -C "$CAPSEM_ROOT" rev-parse --verify "$TARGET_REF" >/dev/null 2>&1; then
    DETACHED_WT="$CACHE_BASE/capsem-wt"
    if [ -d "$DETACHED_WT" ]; then
      git -C "$CAPSEM_ROOT" worktree remove --force "$DETACHED_WT" >/dev/null 2>&1 || rm -rf "$DETACHED_WT"
      git -C "$CAPSEM_ROOT" worktree prune >/dev/null 2>&1 || true
    fi
    git -C "$CAPSEM_ROOT" worktree add --detach --quiet "$DETACHED_WT" "$TARGET_REF"
    CAPSEM_SRC="$DETACHED_WT"
    echo "Using CAPSEM_ROOT=$CAPSEM_ROOT ($TARGET_REF @ $(git -C "$CAPSEM_SRC" rev-parse --short=9 HEAD))"
  else
    echo "Using CAPSEM_ROOT=$CAPSEM_ROOT"
  fi
else
  echo "Using CAPSEM_ROOT=$CAPSEM_ROOT"
fi

WORK_BRIDGE="$CACHE_BASE/rust-bridge-work"
rm -rf "$WORK_BRIDGE"
mkdir -p "$WORK_BRIDGE/src" "$WORK_BRIDGE/tests"
cp "$ROOT/rust-bridge/src/lib.rs" "$WORK_BRIDGE/src/lib.rs"
cp "$ROOT/rust-bridge/tests/lean_differential.rs" "$WORK_BRIDGE/tests/lean_differential.rs"
cat > "$WORK_BRIDGE/Cargo.toml" <<EOF
[package]
name = "capsem-lean-differential-bridge"
version = "0.1.0"
edition = "2021"
publish = false

[dependencies]
capsem-config = { path = "$CAPSEM_SRC/crates/capsem-config" }
capsem-core = { path = "$CAPSEM_SRC/crates/capsem-core" }
capsem-logger = { path = "$CAPSEM_SRC/crates/capsem-logger" }
capsem-proto = { path = "$CAPSEM_SRC/crates/capsem-proto" }
uuid = { version = "1", features = ["v4"] }

[dev-dependencies]
proptest = "1"

[patch.crates-io]
vte = { path = "$CAPSEM_SRC/third_party/rust/vte" }
EOF
if [ -f "$CAPSEM_SRC/Cargo.lock" ]; then
  cp "$CAPSEM_SRC/Cargo.lock" "$WORK_BRIDGE/Cargo.lock"
fi

BOUNDARY_CMD="EVAL_BOUNDARY"
if grep -q "fn escalate_enforcement_for_plugin" "$CAPSEM_SRC/crates/capsem-core/src/security_engine/rule_decision.rs"; then
  BOUNDARY_CMD="EVAL_BOUNDARY_ESCALATED"
fi

CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$CACHE_BASE/target}" \
CAPSEM_BOUNDARY_CMD="$BOUNDARY_CMD" \
LEAN_ORACLE_BIN="$ORACLE_BIN" \
PROPTEST_CASES="${PROPTEST_CASES:-10000}" \
  cargo test --manifest-path "$WORK_BRIDGE/Cargo.toml" -- --nocapture | tee "$CACHE_BASE/cargo_test.log"
if grep -Eq '[1-9][0-9]* ignored' "$CACHE_BASE/cargo_test.log" || ! grep -Eq 'test result: ok\. [1-9][0-9]* passed; 0 failed; 0 ignored' "$CACHE_BASE/cargo_test.log"; then
  echo "FAIL: expected >=1 passing Rust tests with 0 failed and 0 ignored!" >&2
  exit 1
fi

echo "=== [4/4] Flux / Velvet / Creusot Ecosystem Audit Check ==="
if [ "$LIVE_GH" = "1" ]; then
  python3 "$ROOT/scripts/audit_ecosystem_repos.py"
else
  python3 "$ROOT/scripts/audit_ecosystem_repos.py" --offline
fi

echo "ALL TRACK 4 ALTERNATIVES SHOOTOUT CHECKS PASSED."
