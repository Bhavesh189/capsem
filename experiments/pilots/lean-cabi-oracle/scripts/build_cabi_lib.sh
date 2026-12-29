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

# Compiles the pure Lean 4 specification + @[export ...] C-ABI FFI modules and
# thin C runtime shim into both a native shared library (`libcapsem_lean_cabi.so`)
# and static archive (`libcapsem_lean_cabi.a`) for test-only Rust FFI linking.
#
# Usage:
#   ./scripts/build_cabi_lib.sh [--out-dir <dir>] [--toolchain <elan-tc>]
set -euo pipefail

PILOT_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
REPO_ROOT="$(cd "$PILOT_ROOT/../.." && pwd -P)"
OUT_DIR="${CAPSEM_LEAN_CABI_OUT_DIR:-$PILOT_ROOT/build}"
TOOLCHAIN="${ELAN_TOOLCHAIN:-}"

while [ $# -gt 0 ]; do
  case "$1" in
    --out-dir) OUT_DIR="$2"; shift 2 ;;
    --toolchain) TOOLCHAIN="$2"; shift 2 ;;
    -h|--help)
      sed -n '16,22p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

for d in "$HOME/.elan/bin" "$HOME/.local/bin"; do
  if [ -d "$d" ] && [[ ":$PATH:" != *":$d:"* ]]; then
    export PATH="$d:$PATH"
  fi
done

if [ -n "$TOOLCHAIN" ]; then
  export ELAN_TOOLCHAIN="$TOOLCHAIN"
fi

LEAN_PREFIX="$(lean --print-prefix)"
CC_BIN="${CC:-cc}"

echo "Building LeanCabiOracle IR via Lake (toolchain=$(lean --version | head -n 1))..."
(cd "$PILOT_ROOT" && lake build LeanCabiOracle)

C_FILES=(
  "$REPO_ROOT/starter-rule-decision/.lake/build/ir/RuleDecision/Spec.c"
  "$REPO_ROOT/pilots/cel-dnf-sigma/.lake/build/ir/CelDnfSigma/Spec.c"
  "$PILOT_ROOT/.lake/build/ir/LeanCabiOracle/Generated/PolicyFields.c"
  "$PILOT_ROOT/.lake/build/ir/LeanCabiOracle/Ffi.c"
  "$PILOT_ROOT/c_shim/capsem_lean_cabi.c"
)

for f in "${C_FILES[@]}"; do
  if [ ! -f "$f" ]; then
    echo "ERROR: missing generated C source: $f" >&2
    exit 1
  fi
done

mkdir -p "$OUT_DIR/obj"
OBJ_FILES=()
CFLAGS=(
  -O3
  -fPIC
  -I"$LEAN_PREFIX/include"
  -I"$PILOT_ROOT/c_shim"
  -Wno-unused-parameter
  -Wno-unused-label
  -Wno-unused-variable
  -Wno-unused-but-set-variable
)

for f in "${C_FILES[@]}"; do
  base="$(basename "$f" .c)"
  parent="$(basename "$(dirname "$f")")"
  obj="$OUT_DIR/obj/${parent}_${base}.o"
  "$CC_BIN" "${CFLAGS[@]}" -c "$f" -o "$obj"
  OBJ_FILES+=("$obj")
done

SHARED_LIB="$OUT_DIR/libcapsem_lean_cabi.so"
STATIC_LIB="$OUT_DIR/libcapsem_lean_cabi.a"

"$CC_BIN" -shared -o "$SHARED_LIB" "${OBJ_FILES[@]}" \
  -L"$LEAN_PREFIX/lib/lean" \
  -Wl,-rpath,"$LEAN_PREFIX/lib/lean" \
  -lleanshared -lpthread -lm

ar rcs "$STATIC_LIB" "${OBJ_FILES[@]}"

echo "Built C-ABI Lean oracle libraries:"
echo "  shared: $SHARED_LIB ($(wc -c < "$SHARED_LIB") bytes)"
echo "  static: $STATIC_LIB ($(wc -c < "$STATIC_LIB") bytes)"
echo "  lean_lib_dir: $LEAN_PREFIX/lib/lean"
