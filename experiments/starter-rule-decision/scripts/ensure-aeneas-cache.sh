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

# Provision and link a single shared Lean v4.36.0 + mathlib4 + Aeneas cache so
# multiple jj workspaces / CI worktrees compile Aeneas-extracted Lean modules
# in seconds without duplicating multi-GB `.lake/packages` trees on disk.
#
# Usage:
#   ./scripts/ensure-aeneas-cache.sh [<target-aeneas-lean-dir>]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TARGET_DIR="${1:-$(cd "$SCRIPT_DIR/../aeneas-lean" && pwd)}"

# Export elan/cargo/aeneas paths if installed in standard locations.
if [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

# Resolve shared Aeneas Lean backend directory.
resolve_aeneas_lean_dir() {
  if [ -n "${AENEAS_LEAN_DIR:-}" ] && [ -f "${AENEAS_LEAN_DIR}/lakefile.lean" ]; then
    (cd "$AENEAS_LEAN_DIR" && pwd -P)
    return 0
  fi
  if command -v aeneas >/dev/null 2>&1; then
    local aeneas_bin
    aeneas_bin="$(readlink -f "$(command -v aeneas)" 2>/dev/null || command -v aeneas)"
    local cand
    cand="$(cd "$(dirname "$aeneas_bin")" && pwd -P)/backends/lean"
    if [ -f "$cand/lakefile.lean" ]; then
      echo "$cand"
      return 0
    fi
  fi
  local default_cand="$HOME/.cache/fv-tools/aeneas/backends/lean"
  if [ -f "$default_cand/lakefile.lean" ]; then
    (cd "$default_cand" && pwd -P)
    return 0
  fi
  return 1
}

SHARED_AENEAS_LEAN="$(resolve_aeneas_lean_dir || true)"
if [ -z "$SHARED_AENEAS_LEAN" ]; then
  echo "ERROR: could not locate Aeneas Lean backend (set AENEAS_LEAN_DIR or install aeneas under ~/.cache/fv-tools/aeneas)" >&2
  exit 1
fi

LOCK_FILE="${SHARED_AENEAS_LEAN}/.cache-init.lock"

init_shared_cache() {
  if [ ! -d "$SHARED_AENEAS_LEAN/.lake/packages/mathlib/.lake/build" ] || \
     [ ! -f "$SHARED_AENEAS_LEAN/.lake/build/lib/lean/Aeneas.olean" ]; then
    # Guard disk space before unpacking ~7.3 GB of mathlib4 .olean artifacts.
    local avail_kb
    avail_kb="$(df -Pk "$SHARED_AENEAS_LEAN" | awk 'NR==2 {print $4}')"
    if [ "${avail_kb:-0}" -lt 12582912 ]; then
      echo "ERROR: refusing to unpack mathlib4 cache: <12 GiB free on filesystem hosting $SHARED_AENEAS_LEAN (${avail_kb} KiB available)" >&2
      exit 1
    fi
    echo "[aeneas-cache] Initializing shared v4.36.0 mathlib4 + Aeneas cache in $SHARED_AENEAS_LEAN ..."
    (
      cd "$SHARED_AENEAS_LEAN"
      lake exe cache get
      lake build Aeneas
    )
  fi
}

if command -v flock >/dev/null 2>&1; then
  (
    flock -x 9
    init_shared_cache
  ) 9>"$LOCK_FILE"
else
  init_shared_cache
fi

mkdir -p "$TARGET_DIR/.lake"
ln -sfn "$SHARED_AENEAS_LEAN" "$TARGET_DIR/.lake/aeneas-lean-backend"
ln -sfn "$SHARED_AENEAS_LEAN/.lake/packages" "$TARGET_DIR/.lake/packages"

echo "[aeneas-cache] Linked $TARGET_DIR/.lake -> shared $SHARED_AENEAS_LEAN"
