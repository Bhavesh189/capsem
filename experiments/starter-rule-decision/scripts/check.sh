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

# Reproducible verification, axiom-audit, compiled Aeneas extraction, and
# mutation-testing gate for Capsem's rule_decision.rs starter scaffold.
#
# Usage:
#   ./scripts/check.sh              # Core Lean 4 proof + axiom + 4-mutant gate (+ auto-detected rust/aeneas/verus)
#   ./scripts/check.sh --lean-only  # Core pure Lean 4 gate only (requires only lean/lake + python3, zero Lake deps)
#   ./scripts/check.sh --all        # Require Lean 4, cargo, charon+aeneas (+ compiled Aeneas Lean proof), and verus
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MODE="auto"
for arg in "$@"; do
  case "$arg" in
    --lean-only) MODE="lean-only" ;;
    --all) MODE="all" ;;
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

# Auto-discover standard user toolchain paths when not already on PATH.
for d in "$HOME/.elan/bin" "$HOME/.cargo/bin"; do
  if [ -d "$d" ] && [[ ":$PATH:" != *":$d:"* ]]; then
    export PATH="$d:$PATH"
  fi
done
if [ "$MODE" != "lean-only" ]; then
  if [ -d "$HOME/.cache/fv-tools/verus/verus-x86-linux" ] && ! command -v verus >/dev/null 2>&1; then
    export PATH="$PATH:$HOME/.cache/fv-tools/verus/verus-x86-linux"
  fi
  if [ -d "$HOME/.cache/fv-tools/aeneas" ] && ! command -v aeneas >/dev/null 2>&1; then
    export PATH="$HOME/.cache/fv-tools/aeneas:$PATH"
  fi
fi

# Deterministically pin Charon to Aeneas's bundled charon binary (e.g. v0.1.322)
# even when a newer standalone charon (e.g. v0.1.323) appears earlier on PATH.
AENEAS_BIN="${AENEAS_BIN:-}"
CHARON_BIN="${CHARON_BIN:-}"
if [ "$MODE" != "lean-only" ]; then
  if [ -z "$AENEAS_BIN" ] && command -v aeneas >/dev/null 2>&1; then
    AENEAS_BIN="$(command -v aeneas)"
  fi
  if [ -n "$AENEAS_BIN" ] && [ -x "$AENEAS_BIN" ]; then
    AENEAS_REAL="$(readlink -f "$AENEAS_BIN" 2>/dev/null || echo "$AENEAS_BIN")"
    AENEAS_DIR="$(cd "$(dirname "$AENEAS_REAL")" && pwd -P)"
    AENEAS_BIN="$AENEAS_DIR/$(basename "$AENEAS_REAL")"
    if [ -x "$AENEAS_DIR/charon" ]; then
      CHARON_BIN="$AENEAS_DIR/charon"
      # Prepend AENEAS_DIR so bundled charon + charon-driver always win on PATH.
      export PATH="$AENEAS_DIR:$PATH"
    fi
  fi
  if [ -z "$CHARON_BIN" ] && command -v charon >/dev/null 2>&1; then
    CHARON_BIN="$(command -v charon)"
  fi
fi

require_cmd() {
  if ! command -v "$1" >/dev/null 2>&1; then
    echo "ERROR: required command '$1' not found in PATH" >&2
    exit 1
  fi
}

require_cmd lake
require_cmd lean
require_cmd python3

cd "$ROOT"

echo "=== [1/4] Pure Lean 4 build (zero sorry, zero external deps) ==="
lake build

echo "=== [2/4] Source hygiene check (no sorry / admit / opaque / custom axiom) ==="
python3 - "$ROOT" <<'PY'
import pathlib, re, sys

def strip_lean_comments(text: str) -> str:
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i:i+2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

root = pathlib.Path(sys.argv[1])
files = [
    root / "RuleDecision" / "Spec.lean",
    root / "RuleDecision" / "Proofs.lean",
    root / "RuleDecision" / "Mutants.lean",
]
bad = []
for f in files:
    code = strip_lean_comments(f.read_text())
    for lineno, line in enumerate(code.splitlines(), 1):
        stripped = line.strip()
        if not stripped:
            continue
        if re.search(r"\b(sorry|admit)\b", stripped):
            bad.append(f"{f.relative_to(root)}:{lineno}: forbidden token in `{stripped}`")
        if re.match(r"^(private\s+|protected\s+)?(axiom|opaque)\b", stripped):
            bad.append(f"{f.relative_to(root)}:{lineno}: forbidden declaration `{stripped}`")
if bad:
    print("FAIL: source hygiene violations:")
    for item in bad:
        print("  -", item)
    sys.exit(1)
print("OK: zero sorry/admit/opaque/custom axioms in Spec.lean, Proofs.lean, Mutants.lean")
PY

echo "=== [3/4] Mechanical #guard_msgs / #print axioms audit (pure Lean 4) ==="
AUDIT_OUT="$(lake env lean RuleDecision/Audit.lean 2>&1)"
echo "$AUDIT_OUT"
python3 - "$AUDIT_OUT" "$ROOT/RuleDecision/Audit.lean" <<'PY'
import pathlib, re, sys

out, audit_file = sys.argv[1], sys.argv[2]
audit_src = pathlib.Path(audit_file).read_text(encoding="utf-8")
allowed_axioms = {"propext", "Quot.sound"}
expected_theorems = {
    "Capsem.RuleDecision.theorem1_escalate_only_lattice",
    "Capsem.RuleDecision.theorem2_default_deny_network_boundary",
    "Capsem.RuleDecision.theorem3_ask_resolution_integrity",
    "Capsem.RuleDecision.theorem4_plugin_escalation_metadata_integrity",
    "Capsem.RuleDecision.selected_enforcement_rule_is_enforcing",
    "Capsem.RuleDecision.security_enforcement_decision_ask_id_none",
    "Capsem.RuleDecision.apply_event_decision_action_only_monotone",
    "Capsem.RuleDecision.evaluate_boundary_upstream_default_deny_network",
    "Capsem.RuleDecision.Mutants.mutant_M1_violates_monotonicity",
    "Capsem.RuleDecision.Mutants.mutant_M2_violates_default_deny_network",
    "Capsem.RuleDecision.Mutants.mutant_M3_violates_stale_ask_non_downgrade",
    "Capsem.RuleDecision.Mutants.mutant_M4_violates_ask_resolution_integrity",
    "Capsem.RuleDecision.Mutants.mutant_M5_violates_escalation_metadata_integrity",
    "Capsem.RuleDecision.Audit.spec_defaultDeny_preconditions_inhabited",
    "Capsem.RuleDecision.Audit.spec_askResolution_preconditions_inhabited",
}
seen = set()
errors = []
guard_re = re.compile(
    r"/--\s*info:\s*'([^']+)'\s+(?:(does not depend on any axioms)|depends on axioms:\s*\[([^\]]*)\])\s*-/\s*#guard_msgs\s+in\s+#print\s+axioms\b",
    re.DOTALL,
)
for txt in (out, audit_src):
    for m_none in re.finditer(r"'([^']+)'\s+does not depend on any axioms", txt):
        seen.add(m_none.group(1))
    for m_ax in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", txt, re.DOTALL):
        name = m_ax.group(1)
        seen.add(name)
        axioms = {a.strip() for a in m_ax.group(2).split(",") if a.strip()}
        disallowed = axioms - allowed_axioms
        if disallowed:
            errors.append(f"{name}: disallowed axioms {sorted(disallowed)}")

missing = expected_theorems - seen
if missing:
    errors.append(f"missing axiom audit lines for: {sorted(missing)}")
if errors:
    print("FAIL: axiom audit failed:")
    for e in errors:
        print("  -", e)
    sys.exit(1)
print(f"OK: {len(expected_theorems)} theorems audited (#guard_msgs + #print axioms); axioms subset of {sorted(allowed_axioms)}")
PY

echo "=== [4/4] Seeded semantic mutant re-injection gate (5 mutants must FAIL lake build) ==="
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

python3 - "$ROOT" "$TMP_DIR" <<'PY'
import pathlib, shutil, subprocess, sys

root = pathlib.Path(sys.argv[1])
tmp_root = pathlib.Path(sys.argv[2])

mutants = [
    (
        "M1_allow_downgrades_block",
        [("if self.rank ≥ requested.rank then self else requested", "requested")],
        "SecurityDecisionKind.merge allows Allow to downgrade Block",
    ),
    (
        "M2_network_connect_default_allow",
        [("| .networkConnect | .networkProbe => .block", "| .networkProbe => .block")],
        "requestedBoundaryDecision returns Allow for NetworkConnect with rule = none",
    ),
    (
        "M3_stale_ask_id_downgrades_block",
        [
            ("  match self.action with\n  | .ask =>", "  match self.action with\n  | .ask | .block =>"),
            ("  | .allow | .block =>\n    .error \"only ask enforcement decisions can consume ask resolutions\"",
             "  | .allow =>\n    .error \"only ask enforcement decisions can consume ask resolutions\""),
        ],
        "withAskResolution accepts Block decisions with a stale matching ask_id",
    ),
    (
        "M4_pending_ask_resolves_allow",
        [(
            "      | .pending =>\n        .error s!\"ask '{askId}' is still pending\"",
            "      | .pending =>\n        .ok { self with action := .allow }",
        )],
        "withAskResolution resolves Pending asks to Allow",
    ),
    (
        "M5_stale_rule_metadata_on_escalation",
        [(
            "      { action := .block\n        ruleId := none\n        ruleName := none\n        reason := some s!\"{boundary} blocked by plugin\"\n        askId := none }",
            "      { enforcement with action := .block }",
        )],
        "escalateEnforcementForPlugin leaves stale ruleId/ruleName/reason/askId on Block escalation",
    ),
]

for name, patches, desc in mutants:
    work = tmp_root / name
    shutil.copytree(
        root,
        work,
        ignore=shutil.ignore_patterns(".lake", "target", ".git", ".jj", "aeneas-lean"),
    )
    spec = work / "RuleDecision" / "Spec.lean"
    text = spec.read_text()
    for old, new in patches:
        if text.count(old) != 1:
            print(f"FAIL [{name}]: expected exactly 1 occurrence of patch target in Spec.lean", file=sys.stderr)
            sys.exit(1)
        text = text.replace(old, new, 1)
    spec.write_text(text)

    # Phase A: verify the mutated Spec.lean itself is valid, well-typed Lean (not a stillborn syntax mutant).
    spec_proc = subprocess.run(
        ["lake", "build", "RuleDecision.Spec"],
        cwd=work,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if spec_proc.returncode != 0:
        print(f"FAIL [{name}]: mutated Spec.lean failed to compile (stillborn mutant):\n{spec_proc.stdout}", file=sys.stderr)
        sys.exit(1)

    # Phase B: verify RuleDecision.Proofs fails to verify the mutated Spec.
    proof_proc = subprocess.run(
        ["lake", "build", "RuleDecision.Proofs"],
        cwd=work,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proof_proc.returncode == 0:
        print(f"FAIL [{name}]: mutant unexpectedly PASSED lake build! ({desc})", file=sys.stderr)
        sys.exit(1)
    first_err = next((l.strip() for l in proof_proc.stdout.splitlines() if l.strip().startswith("error:")), "build failed")
    print(f"KILLED [{name}]: Spec compiled cleanly; Proofs failed as expected ({desc})")
    print(f"  -> {first_err}")

print(f"OK: {len(mutants)}/{len(mutants)} seeded semantic mutants killed by Lean 4 proof gate")
PY

if [ "$MODE" = "lean-only" ]; then
  echo "ALL LEAN CHECKS PASSED."
  exit 0
fi

# Keep Cargo build artifacts on persistent disk (~/.cache) rather than /tmp tmpfs.
ON_DISK_CACHE_BASE="${HOME}/.cache/fv-tools/starter-rule-decision-cargo"
if mkdir -p "$ON_DISK_CACHE_BASE" 2>/dev/null; then
  DEFAULT_RUST_TARGET="$ON_DISK_CACHE_BASE/rust-target"
  DEFAULT_CHARON_TARGET="$ON_DISK_CACHE_BASE/charon-target"
else
  DEFAULT_RUST_TARGET="$TMP_DIR/rust-target"
  DEFAULT_CHARON_TARGET="$TMP_DIR/rust-charon-target"
fi

if command -v cargo >/dev/null 2>&1; then
  echo "=== [Optional] Rust slice unit tests (cargo test) ==="
  (cd "$ROOT/rust-slice" && CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$DEFAULT_RUST_TARGET}" cargo test)
elif [ "$MODE" = "all" ]; then
  echo "ERROR: --all requested but cargo not found" >&2
  exit 1
fi

if [ -n "$CHARON_BIN" ] && [ -x "$CHARON_BIN" ] && [ -n "$AENEAS_BIN" ] && [ -x "$AENEAS_BIN" ]; then
  echo "=== [Optional] Charon + Aeneas extraction, compilation & Theorem 1 proof gate ==="
  echo "Using CHARON_BIN=$CHARON_BIN ($("$CHARON_BIN" version 2>/dev/null || echo unknown))"
  echo "Using AENEAS_BIN=$AENEAS_BIN ($("$AENEAS_BIN" -version 2>/dev/null || echo unknown))"
  AENEAS_TMP="$TMP_DIR/aeneas-out"
  mkdir -p "$AENEAS_TMP"
  (
    cd "$ROOT/rust-slice"
    # Clear any inherited ancestor rustc-workspace-wrapper (e.g. Capsem's .cargo/config.toml),
    # which collides with charon-driver when running in-tree inside a Capsem checkout.
    CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER="" \
      CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$DEFAULT_CHARON_TARGET}" \
      "$CHARON_BIN" cargo --preset aeneas \
      --opaque core::fmt \
      --exclude "core::fmt::_" \
      --start-from rule_decision_core::requested_decision_for_rule \
      --start-from rule_decision_core::decision_stage_for_rule \
      --start-from rule_decision_core::selected_enforcement_rule \
      --start-from rule_decision_core::apply_event_decision_to_enforcement \
      --start-from rule_decision_core::requested_boundary_decision \
      --start-from rule_decision_core::security_enforcement_decision \
      --start-from rule_decision_core::apply_plugin_decision_to_enforcement \
      --start-from rule_decision_core::SecurityDecisionKind \
      --start-from rule_decision_core::SecurityDecisionState \
      --start-from rule_decision_core::SecurityEnforcementDecision \
      --start-from rule_decision_core::SecurityEnforcementDecision::is_allowed \
      --dest-file "$AENEAS_TMP/rule_decision_core.llbc"
  )
  "$AENEAS_BIN" -backend lean -dest "$AENEAS_TMP" "$AENEAS_TMP/rule_decision_core.llbc"
  if grep -qE "^(public )?axiom " "$AENEAS_TMP/RuleDecisionCore.lean"; then
    echo "FAIL: unexpected axioms in Aeneas output for rust-slice" >&2
    exit 1
  fi
  if ! diff -u "$ROOT/aeneas-lean/RuleDecisionCore.lean" "$AENEAS_TMP/RuleDecisionCore.lean"; then
    echo "FAIL: checked-in aeneas-lean/RuleDecisionCore.lean drifted from fresh Charon+Aeneas extraction!" >&2
    exit 1
  fi
  echo "OK: Charon + Aeneas extracted $(wc -l < "$AENEAS_TMP/RuleDecisionCore.lean") lines (0 axioms, byte-identical to aeneas-lean/RuleDecisionCore.lean)"

  if "$ROOT/scripts/ensure-aeneas-cache.sh" "$ROOT/aeneas-lean"; then
    (cd "$ROOT/aeneas-lean" && lake build)
    python3 - "$ROOT/aeneas-lean" <<'PY'
import pathlib, re, sys

def strip_lean_comments(text: str) -> str:
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth == 0 and text[i:i+2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

aroot = pathlib.Path(sys.argv[1])
files = [
    aroot / "RuleDecisionCore.lean",
    aroot / "AeneasRuleDecision" / "Spec.lean",
    aroot / "AeneasRuleDecision" / "Proofs.lean",
    aroot / "AeneasRuleDecision" / "Audit.lean",
]
bad = []
for f in files:
    code = strip_lean_comments(f.read_text())
    for lineno, line in enumerate(code.splitlines(), 1):
        s = line.strip()
        if not s:
            continue
        if re.search(r"\b(sorry|admit)\b", s):
            bad.append(f"{f.relative_to(aroot)}:{lineno}: forbidden token in `{s}`")
        if re.match(r"^(public\s+|private\s+|protected\s+)?(axiom|opaque)\b", s):
            bad.append(f"{f.relative_to(aroot)}:{lineno}: forbidden declaration `{s}`")
if bad:
    print("FAIL: Aeneas Lean source hygiene violations:", file=sys.stderr)
    for item in bad:
        print("  -", item, file=sys.stderr)
    sys.exit(1)
print("OK: zero sorry/admit/opaque/custom axioms in RuleDecisionCore.lean & AeneasRuleDecision/*.lean")
PY
    AENEAS_AUDIT_OUT="$(cd "$ROOT/aeneas-lean" && lake env lean AeneasRuleDecision/Audit.lean 2>&1)"
    echo "$AENEAS_AUDIT_OUT"
    python3 - "$AENEAS_AUDIT_OUT" "$ROOT/aeneas-lean/AeneasRuleDecision/Audit.lean" <<'PY'
import pathlib, re, sys

out, audit_file = sys.argv[1], sys.argv[2]
audit_src = pathlib.Path(audit_file).read_text(encoding="utf-8")
allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "Capsem.AeneasRuleDecision.theorem1_escalate_only_lattice",
    "Capsem.AeneasRuleDecision.theorem2_default_deny_network_boundary",
    "Capsem.AeneasRuleDecision.theorem3_plugin_escalation_metadata_integrity",
    "Capsem.AeneasRuleDecision.mutant_M1_violates_aeneas_monotonicity",
    "Capsem.AeneasRuleDecision.Audit.aeneas_defaultDeny_preconditions_inhabited",
}
seen = set()
errors = []
for txt in (out, audit_src):
    for m_none in re.finditer(r"'([^']+)'\s+does not depend on any axioms", txt):
        seen.add(m_none.group(1))
    for m_ax in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", txt, re.DOTALL):
        name = m_ax.group(1)
        seen.add(name)
        axioms = {a.strip() for a in m_ax.group(2).split(",") if a.strip()}
        disallowed = axioms - allowed_axioms
        if disallowed:
            errors.append(f"{name}: disallowed axioms {sorted(disallowed)}")

missing = expected - seen
if missing:
    errors.append(f"missing Aeneas axiom audit lines for: {sorted(missing)}")
if errors:
    print("FAIL: Aeneas axiom audit failed:", file=sys.stderr)
    for e in errors:
        print("  -", e, file=sys.stderr)
    sys.exit(1)
print(f"OK: {len(expected)} Aeneas-extracted theorems compiled & audited; axioms subset of {sorted(allowed_axioms)}")
PY
  elif [ "$MODE" = "all" ]; then
    echo "ERROR: --all requested but shared Aeneas/mathlib4 cache could not be initialized" >&2
    exit 1
  fi
elif [ "$MODE" = "all" ]; then
  echo "ERROR: --all requested but charon/aeneas not found" >&2
  exit 1
fi

if command -v verus >/dev/null 2>&1; then
  echo "=== [Optional] Verus check (normal + mutant kills) ==="
  verus "$ROOT/verus-slice/rule_decision_verus.rs"
  if verus --cfg mutant_allow_downgrades "$ROOT/verus-slice/rule_decision_verus.rs" >/dev/null 2>&1; then
    echo "FAIL: Verus mutant_allow_downgrades unexpectedly passed!" >&2
    exit 1
  fi
  if verus --cfg mutant_stale_metadata "$ROOT/verus-slice/rule_decision_verus.rs" >/dev/null 2>&1; then
    echo "FAIL: Verus mutant_stale_metadata unexpectedly passed!" >&2
    exit 1
  fi
  echo "OK: Verus passed normal verification and killed seeded mutants (mutant_allow_downgrades, mutant_stale_metadata)"
elif [ "$MODE" = "all" ]; then
  echo "ERROR: --all requested but verus not found" >&2
  exit 1
fi

echo "ALL CHECKS PASSED."
