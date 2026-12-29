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

# Reproducible end-to-end verification, axiom-audit, compiled Aeneas extraction,
# Z3 QF_S 3-state verification, >=10,000-case live capsem-config differential
# proptest!, 5-mutant re-injection gate, and upstream B1 patch check for
# Capsem Full Pilot C-01 (CEL-to-DNF Compiler, Complexity Ceiling & Sigma B1).
#
# Usage:
#   ./scripts/check.sh                  # Full end-to-end gate (all 8 stages)
#   ./scripts/check.sh --lean-only      # Pure Lean 4 build + hygiene + audit + 5-mutant gate only
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MODE="all"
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

for d in "$HOME/.elan/bin" "$HOME/.cargo/bin" "$HOME/.local/bin"; do
  if [ -d "$d" ] && [[ ":$PATH:" != *":$d:"* ]]; then
    export PATH="$d:$PATH"
  fi
done
if [ "$MODE" != "lean-only" ]; then
  if [ -d "$HOME/.cache/fv-tools/verus/verus-x86-linux" ] && ! command -v z3 >/dev/null 2>&1; then
    export PATH="$PATH:$HOME/.cache/fv-tools/verus/verus-x86-linux"
  fi
  if [ -d "$HOME/.cache/fv-tools/aeneas" ] && [[ ":$PATH:" != *":$HOME/.cache/fv-tools/aeneas:"* ]]; then
    export PATH="$HOME/.cache/fv-tools/aeneas:$PATH"
  fi
fi

# Deterministically pin Charon to Aeneas's bundled charon binary (first on PATH).
AENEAS_BIN="${AENEAS_BIN:-}"
CHARON_BIN="${CHARON_BIN:-}"
if [ "$MODE" != "lean-only" ]; then
  if [ -z "$AENEAS_BIN" ] && [ -x "$HOME/.cache/fv-tools/aeneas/aeneas" ]; then
    AENEAS_BIN="$HOME/.cache/fv-tools/aeneas/aeneas"
  elif [ -z "$AENEAS_BIN" ] && command -v aeneas >/dev/null 2>&1; then
    AENEAS_BIN="$(command -v aeneas)"
  fi
  if [ -n "$AENEAS_BIN" ] && [ -x "$AENEAS_BIN" ]; then
    AENEAS_REAL="$(readlink -f "$AENEAS_BIN" 2>/dev/null || echo "$AENEAS_BIN")"
    AENEAS_DIR="$(cd "$(dirname "$AENEAS_REAL")" && pwd -P)"
    AENEAS_BIN="$AENEAS_DIR/$(basename "$AENEAS_REAL")"
    if [ -x "$AENEAS_DIR/charon" ]; then
      CHARON_BIN="$AENEAS_DIR/charon"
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
T0="$(python3 -c 'import time; print(time.perf_counter())')"

echo "=== [1/8] Pure Lean 4 build (v4.36.0, zero external deps, CelDnfSigma + cel_oracle) ==="
lake build
ORACLE_BIN="$ROOT/.lake/build/bin/cel_oracle"
if [ ! -x "$ORACLE_BIN" ]; then
  echo "ERROR: cel_oracle binary missing at $ORACLE_BIN" >&2
  exit 1
fi

echo "=== [2/8] Pure Lean 4 source hygiene check (no sorry / admit / opaque / custom axiom) ==="
python3 - "$ROOT" <<'PY'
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

root = pathlib.Path(sys.argv[1])
files = [
    root / "CelDnfSigma" / "Spec.lean",
    root / "CelDnfSigma" / "Proofs.lean",
    root / "CelDnfSigma" / "Mutants.lean",
    root / "CelDnfSigma" / "Oracle.lean",
]
bad = []
for f in files:
    code = strip_lean_comments(f.read_text())
    for lineno, line in enumerate(code.splitlines(), 1):
        s = line.strip()
        if not s:
            continue
        if re.search(r"\b(sorry|admit)\b", s):
            bad.append(f"{f.relative_to(root)}:{lineno}: forbidden token in `{s}`")
        if re.match(r"^(public\s+|private\s+|protected\s+)?(axiom|opaque)\b", s):
            bad.append(f"{f.relative_to(root)}:{lineno}: forbidden declaration `{s}`")
if bad:
    print("FAIL: source hygiene violations:", file=sys.stderr)
    for item in bad:
        print("  -", item, file=sys.stderr)
    sys.exit(1)
print("OK: zero sorry/admit/opaque/custom axioms across CelDnfSigma/{Spec,Proofs,Mutants,Oracle}.lean")
PY

echo "=== [3/8] Mechanical #guard_msgs / #print axioms audit (pure Lean 4) ==="
AUDIT_OUT="$(lake env lean CelDnfSigma/Audit.lean 2>&1)"
echo "$AUDIT_OUT"
python3 - "$AUDIT_OUT" "$ROOT/CelDnfSigma/Audit.lean" <<'PY'
import pathlib, re, sys

out, audit_file = sys.argv[1], sys.argv[2]
audit_src = pathlib.Path(audit_file).read_text(encoding="utf-8")
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "Capsem.CelDnfSigma.theorem1_cel_dnf_semantic_equivalence",
    "Capsem.CelDnfSigma.theorem2_complexity_ceiling_soundness",
    "Capsem.CelDnfSigma.theorem3_sigma_negation_soundness",
    "Capsem.CelDnfSigma.theorem3a_sigma_buggy_refuted_missing_field",
    "Capsem.CelDnfSigma.theorem3b_sigma_monotone_impossibility",
    "Capsem.CelDnfSigma.theorem3c_sigma_nothas_refuted_present_null",
    "Capsem.CelDnfSigma.blowup_10_clauses_accepted",
    "Capsem.CelDnfSigma.blowup_11_clauses_rejected",
    "Capsem.CelDnfSigma.parse_precedence_and_tighter_than_or",
    "Capsem.CelDnfSigma.splitTopLevel_respects_escaped_quotes",
    "Capsem.CelDnfSigma.Mutants.mutant_M1_violates_dnf_equivalence",
    "Capsem.CelDnfSigma.Mutants.mutant_M2_violates_complexity_ceiling",
    "Capsem.CelDnfSigma.Mutants.mutant_M3_violates_escaped_quote_splitting",
    "Capsem.CelDnfSigma.Mutants.mutant_M4_live_B1a_missing_field_negation",
    "Capsem.CelDnfSigma.Mutants.mutant_M5_naive_nothas_fails_on_present",
    "Capsem.CelDnfSigma.Audit.spec_celDnf_preconditions_inhabited",
    "Capsem.CelDnfSigma.Audit.spec_complexity_preconditions_inhabited",
    "Capsem.CelDnfSigma.Audit.spec_sigma_preconditions_inhabited",
}
seen = set()
errors = []
for txt in (out, audit_src):
    for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", txt):
        seen.add(m.group(1))
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", txt, re.DOTALL):
        name = m.group(1)
        seen.add(name)
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        disallowed = axioms - allowed
        if disallowed:
            errors.append(f"{name}: disallowed axioms {sorted(disallowed)}")
missing = expected - seen
if missing:
    errors.append(f"missing axiom audit lines for: {sorted(missing)}")
if errors:
    print("FAIL: Pure Lean axiom audit failed:", file=sys.stderr)
    for e in errors:
        print("  -", e, file=sys.stderr)
    sys.exit(1)
print(f"OK: {len(expected)} Pure Lean theorems audited (#guard_msgs + #print axioms); axioms subset of {sorted(allowed)}")
PY

echo "=== [4/8] Seeded semantic mutant re-injection gate (5 mutants must FAIL Proofs.lean) ==="
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

python3 - "$ROOT" "$TMP_DIR" <<'PY'
import pathlib, shutil, subprocess, sys

root = pathlib.Path(sys.argv[1])
tmp_root = pathlib.Path(sys.argv[2])

mutants = [
    (
        "M1_swap_and_or_precedence",
        [
            ('let disj ← splitTopLevel s "||"', 'let disj ← splitTopLevel s "&&"'),
            ('let conj ← splitTopLevel single "&&"', 'let conj ← splitTopLevel single "||"'),
        ],
        "parseExprFuel swaps && and || operator precedence",
    ),
    (
        "M2_wrapping_mul_overflow_bypass",
        [
            ("let nextClauses := satMul64 c1 c2", "let nextClauses := c1 * c2"),
        ],
        "checkConjoinComplexity drops saturating_mul (64-bit wraparound bypasses 1024 cap)",
    ),
    (
        "M3_drop_quote_escape_in_scanner",
        [
            ("else if c == '\\\\' then\n          (some activeQuote, true)",
             "else if c == '\\\\' then\n          (some activeQuote, false)"),
        ],
        "splitTopLevelFuel drops backslash-escape tracking inside quoted strings",
    ),
    (
        "M4_live_B1a_missing_field_negation",
        [
            ("def compileSigmaFieldNegFixed (fr : SigmaFieldRule) : Option CelExpr :=\n"
             "  foldExpr CelExpr.and\n"
             "    (fr.values.map fun v => .atom (.notAtom (.comparison fr.field .eq v)))",
             "def compileSigmaFieldNegFixed (fr : SigmaFieldRule) : Option CelExpr :=\n"
             "  foldExpr CelExpr.and\n"
             "    (fr.values.map fun v => .atom (.comparison fr.field .notEq v))"),
        ],
        "Sigma negation reverts to live Bug B1a (field != val returns false on None)",
    ),
    (
        "M5_naive_nothas_fails_present_B1b",
        [
            ("def compileSigmaFieldNegFixed (fr : SigmaFieldRule) : Option CelExpr :=\n"
             "  foldExpr CelExpr.and\n"
             "    (fr.values.map fun v => .atom (.notAtom (.comparison fr.field .eq v)))",
             "def compileSigmaFieldNegFixed (fr : SigmaFieldRule) : Option CelExpr :=\n"
             "  compileSigmaFieldNegNotHas fr"),
        ],
        "Sigma negation uses naive (!has(f) || f != v), failing on PolicyValue.present (JSON null)",
    ),
]

for name, patches, desc in mutants:
    work = tmp_root / name
    shutil.copytree(
        root,
        work,
        ignore=shutil.ignore_patterns(".lake", "target", ".git", ".jj", "aeneas-lean", "rust-bridge", "rust-slice"),
    )
    spec = work / "CelDnfSigma" / "Spec.lean"
    text = spec.read_text()
    for old, new in patches:
        if text.count(old) != 1:
            print(f"FAIL [{name}]: expected exactly 1 occurrence of patch target in Spec.lean (found {text.count(old)})", file=sys.stderr)
            sys.exit(1)
        text = text.replace(old, new, 1)
    spec.write_text(text)

    # Phase A: mutated Spec.lean must itself compile (not a stillborn syntax mutant).
    spec_proc = subprocess.run(
        ["lake", "build", "CelDnfSigma.Spec"],
        cwd=work,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if spec_proc.returncode != 0:
        print(f"FAIL [{name}]: mutated Spec.lean failed to compile:\n{spec_proc.stdout}", file=sys.stderr)
        sys.exit(1)

    # Phase B: CelDnfSigma.Proofs must fail to verify the mutated Spec.
    proof_proc = subprocess.run(
        ["lake", "build", "CelDnfSigma.Proofs"],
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
  echo "ALL LEAN-ONLY CHECKS PASSED."
  exit 0
fi

require_cmd cargo
if [ -z "$CHARON_BIN" ] || [ ! -x "$CHARON_BIN" ] || [ -z "$AENEAS_BIN" ] || [ ! -x "$AENEAS_BIN" ]; then
  echo "ERROR: bundled charon/aeneas not found (expected under ~/.cache/fv-tools/aeneas)" >&2
  exit 1
fi

ON_DISK_CACHE_BASE="${HOME}/.cache/fv-tools/cel-dnf-sigma-pilot-cargo"
mkdir -p "$ON_DISK_CACHE_BASE"
DEFAULT_RUST_TARGET="$ON_DISK_CACHE_BASE/rust-target"
DEFAULT_CHARON_TARGET="$ON_DISK_CACHE_BASE/charon-target"
DEFAULT_BRIDGE_TARGET="$ON_DISK_CACHE_BASE/bridge-target"

echo "=== [5/8] Rust slice tests + Charon/Aeneas extraction + compiled Aeneas Lean 4 proofs ==="
(cd "$ROOT/rust-slice" && CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$DEFAULT_RUST_TARGET}" cargo test)
echo "Using CHARON_BIN=$CHARON_BIN ($("$CHARON_BIN" version 2>/dev/null || echo unknown))"
echo "Using AENEAS_BIN=$AENEAS_BIN ($("$AENEAS_BIN" -version 2>/dev/null || echo unknown))"
AENEAS_TMP="$TMP_DIR/aeneas-out"
mkdir -p "$AENEAS_TMP"
(
  cd "$ROOT/rust-slice"
  # Clear any inherited ancestor rustc-workspace-wrapper (e.g. Capsem's .cargo/config.toml),
  # which collides with charon-driver when running in-tree inside a Capsem checkout.
  CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER="" \
    CARGO_TARGET_DIR="$DEFAULT_CHARON_TARGET" \
    "$CHARON_BIN" cargo --preset aeneas \
    --opaque core::fmt --exclude "core::fmt::_" \
    --start-from cel_dnf_sigma_core::MAX_COMPILED_CLAUSES \
    --start-from cel_dnf_sigma_core::MAX_COMPILED_ATOMS \
    --start-from cel_dnf_sigma_core::saturating_mul_usize \
    --start-from cel_dnf_sigma_core::check_complexity \
    --start-from cel_dnf_sigma_core::check_disjoin_complexity \
    --start-from cel_dnf_sigma_core::check_conjoin_complexity \
    --start-from cel_dnf_sigma_core::check_push_atom_complexity \
    --start-from cel_dnf_sigma_core::PolicyVal \
    --start-from cel_dnf_sigma_core::CoreAtom \
    --start-from cel_dnf_sigma_core::lookup_field \
    --start-from cel_dnf_sigma_core::eval_atom \
    --start-from cel_dnf_sigma_core::eval_clause \
    --start-from cel_dnf_sigma_core::sigma_eval_field_pair \
    --start-from cel_dnf_sigma_core::sigma_eval_neg_buggy_pair \
    --start-from cel_dnf_sigma_core::sigma_eval_neg_nothas_pair \
    --start-from cel_dnf_sigma_core::sigma_eval_neg_fixed_pair \
    --start-from cel_dnf_sigma_core::eval_dnf_2x2_product \
    --start-from cel_dnf_sigma_core::eval_ast_2x2_conj_of_disj \
    --dest-file "$AENEAS_TMP/cel_dnf_sigma_core.llbc"
)
"$AENEAS_BIN" -backend lean -dest "$AENEAS_TMP" "$AENEAS_TMP/cel_dnf_sigma_core.llbc"
if grep -qE "^(public )?axiom " "$AENEAS_TMP/CelDnfSigmaCore.lean"; then
  echo "FAIL: unexpected axioms in Aeneas output for rust-slice" >&2
  exit 1
fi
if ! diff -u "$ROOT/aeneas-lean/CelDnfSigmaCore.lean" "$AENEAS_TMP/CelDnfSigmaCore.lean"; then
  echo "FAIL: checked-in aeneas-lean/CelDnfSigmaCore.lean drifted from fresh Charon+Aeneas extraction!" >&2
  exit 1
fi
echo "OK: Charon+Aeneas extracted $(wc -l < "$AENEAS_TMP/CelDnfSigmaCore.lean") lines (0 axioms, byte-identical)"

"$ROOT/scripts/ensure-aeneas-cache.sh" "$ROOT/aeneas-lean"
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
    aroot / "CelDnfSigmaCore.lean",
    aroot / "AeneasCelDnfSigma" / "Spec.lean",
    aroot / "AeneasCelDnfSigma" / "Proofs.lean",
    aroot / "AeneasCelDnfSigma" / "Audit.lean",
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
    print("FAIL: Aeneas Lean hygiene violations:", file=sys.stderr)
    for item in bad:
        print("  -", item, file=sys.stderr)
    sys.exit(1)
print("OK: zero sorry/admit/opaque/custom axioms in CelDnfSigmaCore.lean & AeneasCelDnfSigma/*.lean")
PY
AENEAS_AUDIT_OUT="$(cd "$ROOT/aeneas-lean" && lake env lean AeneasCelDnfSigma/Audit.lean 2>&1)"
echo "$AENEAS_AUDIT_OUT"
python3 - "$AENEAS_AUDIT_OUT" "$ROOT/aeneas-lean/AeneasCelDnfSigma/Audit.lean" <<'PY'
import pathlib, re, sys

out, audit_file = sys.argv[1], sys.argv[2]
audit_src = pathlib.Path(audit_file).read_text(encoding="utf-8")
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "Capsem.AeneasCelDnfSigma.theorem1_aeneas_complexity_ceiling",
    "Capsem.AeneasCelDnfSigma.theorem2_aeneas_dnf_distribution",
    "Capsem.AeneasCelDnfSigma.theorem3_aeneas_sigma_negation",
    "Capsem.AeneasCelDnfSigma.saturating_mul_usize_spec",
    "Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_fixed_sound",
    "Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_buggy_refuted_B1a",
    "Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_nothas_refuted_B1b",
    "Capsem.AeneasCelDnfSigma.Audit.aeneas_complexity_preconditions_inhabited",
}
seen = set()
errors = []
for txt in (out, audit_src):
    for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", txt):
        seen.add(m.group(1))
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", txt, re.DOTALL):
        name = m.group(1)
        seen.add(name)
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        disallowed = axioms - allowed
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
print(f"OK: {len(expected)} Aeneas-extracted theorems compiled & audited; axioms subset of {sorted(allowed)}")
PY

echo "=== [6/8] Z3 4.16.0 (QF_S) 3-State CEL + Sigma B1a/B1b + RT4 Verification ==="
python3 -m py_compile "$ROOT/scripts/z3_cel_sigma_verify.py"
python3 "$ROOT/scripts/z3_cel_sigma_verify.py"

echo "=== [7/8] Live unmodified capsem-config <-> Lean 4 differential proptest! (>= 10,000 cases) ==="
CAPSEM_ROOT="${CAPSEM_ROOT:-}"
if [ -z "$CAPSEM_ROOT" ]; then
  for cand in \
    "$HOME/.cache/fv-tools/capsem-unmodified-head" \
    "$ROOT/../../../capsem" \
    "$ROOT/../../../../capsem" \
    "$ROOT/../../../../../capsem" \
    "$HOME/capsem"; do
    if [ -f "$cand/crates/capsem-config/src/condition.rs" ] && \
       grep -q "MAX_COMPILED_CLAUSES" "$cand/crates/capsem-config/src/condition.rs"; then
      CAPSEM_ROOT="$(cd "$cand" && pwd)"
      break
    fi
  done
fi
if [ -z "$CAPSEM_ROOT" ] || [ ! -d "$CAPSEM_ROOT/crates/capsem-config" ]; then
  echo "ERROR: could not locate live capsem tree with MAX_COMPILED_CLAUSES; set CAPSEM_ROOT=/path/to/capsem" >&2
  exit 1
fi
echo "Using CAPSEM_ROOT=$CAPSEM_ROOT"

WORK_BRIDGE="$ON_DISK_CACHE_BASE/rust-bridge-work"
rm -rf "$WORK_BRIDGE"
mkdir -p "$WORK_BRIDGE/src" "$WORK_BRIDGE/tests"
cp "$ROOT/rust-bridge/src/lib.rs" "$WORK_BRIDGE/src/lib.rs"
cp "$ROOT/rust-bridge/tests/cel_dnf_sigma_differential.rs" "$WORK_BRIDGE/tests/cel_dnf_sigma_differential.rs"
cat > "$WORK_BRIDGE/Cargo.toml" <<EOF
[package]
name = "capsem-cel-dnf-sigma-bridge"
version = "0.1.0"
edition = "2021"
publish = false

[dependencies]
capsem-config = { path = "$CAPSEM_ROOT/crates/capsem-config" }
serde_json = "1"

[dev-dependencies]
proptest = "1"
EOF
if [ -f "$CAPSEM_ROOT/Cargo.lock" ]; then
  cp "$CAPSEM_ROOT/Cargo.lock" "$WORK_BRIDGE/Cargo.lock"
fi

CARGO_TARGET_DIR="$DEFAULT_BRIDGE_TARGET" \
LEAN_ORACLE_BIN="$ORACLE_BIN" \
PROPTEST_CASES="${PROPTEST_CASES:-10000}" \
SIGMA_PROPTEST_CASES="${SIGMA_PROPTEST_CASES:-1000}" \
  cargo test --manifest-path "$WORK_BRIDGE/Cargo.toml" -- --nocapture

echo "=== [8/8] Upstream B1 fix patch integrity check (01-sigma-missing-field-negation.patch) ==="
PATCH_FILE="$ROOT/patches/01-sigma-missing-field-negation.patch"
if [ ! -s "$PATCH_FILE" ]; then
  echo "ERROR: missing or empty patch file at $PATCH_FILE" >&2
  exit 1
fi
# Verify patch applies cleanly to a read-only copy of the recorded pilot base commit
# (`c1018eacb`, matching REPORT.md) when a capsem git repo containing that commit is
# available; otherwise validate unified diff structure via `git apply --stat`.
PATCH_BASE_REF="${CAPSEM_PATCH_BASE_REF:-c1018eacbcfb1de12aaadb56b1a388d107ef074d}"
CAPSEM_GIT_REPO="${CAPSEM_GIT_REPO:-}"
EXPLICIT_CAPSEM_GIT_REPO=0
if [ -n "$CAPSEM_GIT_REPO" ]; then
  EXPLICIT_CAPSEM_GIT_REPO=1
else
  for cand in "$ROOT/../../../capsem" "$ROOT/../../../../capsem" "$HOME/capsem"; do
    if [ -e "$cand/.git" ] && git -C "$cand" rev-parse --verify "${PATCH_BASE_REF}^{commit}" >/dev/null 2>&1; then
      CAPSEM_GIT_REPO="$(cd "$cand" && pwd)"
      break
    fi
  done
fi
if [ -n "$CAPSEM_GIT_REPO" ]; then
  if [ "$EXPLICIT_CAPSEM_GIT_REPO" -eq 1 ]; then
    if [ ! -e "$CAPSEM_GIT_REPO/.git" ] || ! git -C "$CAPSEM_GIT_REPO" rev-parse --verify "${PATCH_BASE_REF}^{commit}" >/dev/null 2>&1; then
      echo "ERROR: CAPSEM_GIT_REPO='$CAPSEM_GIT_REPO' does not contain commit '$PATCH_BASE_REF'" >&2
      exit 1
    fi
  fi
  PATCH_CHK="$TMP_DIR/patch-base-check"
  mkdir -p "$PATCH_CHK"
  git -C "$CAPSEM_GIT_REPO" archive "$PATCH_BASE_REF" -- \
    crates/capsem-config/src/condition.rs \
    crates/capsem-config/src/condition/tests.rs \
    crates/capsem-config/src/security_rule_profile/sigma.rs \
    crates/capsem-config/src/security_rule_profile/tests.rs | tar -x -C "$PATCH_CHK"
  git -C "$PATCH_CHK" init -q
  git -C "$PATCH_CHK" apply --check "$PATCH_FILE"
  echo "OK: 01-sigma-missing-field-negation.patch passed git apply --check against capsem base ($(git -C "$CAPSEM_GIT_REPO" rev-parse --short "$PATCH_BASE_REF"))"
else
  # Fallback when running from an archive snapshot (e.g., capsem-unmodified-head without .git
  # or a shallow clone lacking the recorded base commit): verify diff structure via git apply --stat.
  git apply --stat "$PATCH_FILE"
  echo "OK: 01-sigma-missing-field-negation.patch validated via git apply --stat"
fi

ELAPSED="$(python3 -c 'import sys, time; print(f"{time.perf_counter() - float(sys.argv[1]):.2f}s")' "$T0")"
echo "ALL C-01 FULL PILOT CHECKS PASSED in $ELAPSED (0 skipped tests)."
