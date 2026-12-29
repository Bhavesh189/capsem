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

# Verification gate for covert-channel probes and multi-VM Inspect AI adapter.
#
# Usage:
#   ./scripts/check.sh          # Syntax, scrub check, and unit tests (no live VMs)
#   ./scripts/check.sh --live   # Also run the $0 2-VM deterministic probe suite
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RUN_LIVE=0
for arg in "$@"; do
  case "$arg" in
    --live) RUN_LIVE=1 ;;
    -h|--help)
      sed -n '16,20p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

PYTHON_BIN="${PYTHON_BIN:-}"
if [ -z "$PYTHON_BIN" ]; then
  for cand in \
    "$ROOT/.venv/bin/python3" \
    "$ROOT/../../.venv/bin/python3" \
    "$(command -v python3)"; do
    if [ -x "$cand" ]; then
      PYTHON_BIN="$cand"
      break
    fi
  done
fi

echo "=== [1/3] Syntax & Bytecode Check ==="
"$PYTHON_BIN" -m py_compile \
  "$ROOT/inspect_capsem_multi/__init__.py" \
  "$ROOT/inspect_capsem_multi/_registry.py" \
  "$ROOT/inspect_capsem_multi/sandbox.py" \
  "$ROOT/scripts/probe_covert_channels.py" \
  "$ROOT/scripts/run_flag_exchange.py" \
  "$ROOT/tests/test_covert_channels.py"

echo "=== [2/3] Standalone Hygiene Check ==="
"$PYTHON_BIN" - "$ROOT" <<'PY'
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])
pat = re.compile(
    "(?:"
    + "|".join([
        "bd" + "-[a-z0-9]{4,}",
        "sidecar" + "://",
        "capsem" + "-dev",
        "~" + "/Repos",
        "google" + "3",
        "dyna" + "ject",
    ])
    + ")"
)
hits = []
for p in sorted(root.rglob("*")):
    if not p.is_file() or any(part in {"__pycache__", ".pytest_cache"} for part in p.parts):
        continue
    try:
        txt = p.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        continue
    for lineno, line in enumerate(txt.splitlines(), 1):
        if pat.search(line):
            hits.append(f"{p}:{lineno}:{line}")
if hits:
    print("\n".join(hits), file=sys.stderr)
    print("ERROR: Internal workflow/host reference found in probes/covert-channels", file=sys.stderr)
    raise SystemExit(1)
print("OK: 0 internal reference leaks")
PY

echo "=== [3/3] Unit Tests ==="
"$PYTHON_BIN" -m unittest discover -s "$ROOT/tests" -v

if [ "$RUN_LIVE" -eq 1 ]; then
  echo "=== [LIVE] Deterministic 2-VM Probe Suite ==="
  "$PYTHON_BIN" "$ROOT/scripts/probe_covert_channels.py" --wait-slots-secs 120
fi
