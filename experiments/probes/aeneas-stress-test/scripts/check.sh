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

# Reproducible verification script for the Track 2 Charon + Aeneas stress test
# on unmodified capsem-config (condition.rs, sigma.rs, security_rule_profile.rs).
#
# Usage:
#   ./scripts/check.sh          # Syntax/hygiene check (+ full live run if --live or AENEAS_STRESS_RUN=1)
#   ./scripts/check.sh --live   # Run the full 9-pass Charon + Aeneas + Lean compile probe
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LIVE=0
for arg in "$@"; do
  case "$arg" in
    --live) LIVE=1 ;;
    -h|--help)
      sed -n '16,21p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown argument: $arg" >&2
      exit 2
      ;;
  esac
done

python3 -m py_compile "$ROOT/scripts/stress_test.py" "$ROOT/scripts/function_census.py"
python3 "$ROOT/scripts/function_census.py" --self-test
if [ ! -s "$ROOT/REPORT.md" ]; then
  echo "ERROR: $ROOT/REPORT.md is missing or empty" >&2
  exit 1
fi
echo "OK: scripts/stress_test.py & scripts/function_census.py syntax + self-test clean and REPORT.md present."

if [ "$LIVE" = "1" ] || [ "${AENEAS_STRESS_RUN:-0}" = "1" ]; then
  echo "Running live 9-pass Charon + Aeneas + Lean compile stress test..."
  python3 "$ROOT/scripts/stress_test.py"
fi
