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

# Dual-toolchain, module-system, and anti-reward-hacking proof gate for Lean 4 targets.
#
# Verifies every discovered Lean specification, proof, mutant, Aeneas output, and oracle:
#   1. Dynamic discovery across all tracked `.lean` files (`scripts/check_lean_proof_gates.py scan`),
#      enforcing fail-closed anti-cheat rules (`sorry`, `admit`, `axiom`, `opaque`, `@[extern]`,
#      `@[implemented_by]`, `unsafe`, `import Lean`, `Lean.ofReduceBool`, vacuous `: True` specs),
#      module-system compliance on pure-Lean packages, `#guard_msgs in #print axioms` pinning,
#      closed `Exists` precondition inhabitation (`nonvac`), and SHA-256 `*Spec.lean` locking.
#   2. Clean cold builds + `#guard_msgs` / `#print axioms` audits + native oracle smoke tests
#      under both upstream (`leanprover/lean4:v4.36.0`) and pinned compat (`leanprover/lean4:v4.33.1`).
#   3. Aeneas-extracted Lean package builds & axiom audits (when Aeneas backend is available,
#      or mandatory with `--require-aeneas`).
#   4. External kernel replay via `leanexport` + `nanoda_bin` (and `lake comparator` when `bwrap` works).
#   5. Seeded cheat-mutant negative controls (`scripts/check_lean_proof_gates.py self-test`) and
#      seeded semantic mutant re-injection gates (`--lean-only` suites).
#
# Usage:
#   ./scripts/check_lean_g3_compat.sh
#   ./scripts/check_lean_g3_compat.sh --require-aeneas
#   ./scripts/check_lean_g3_compat.sh --toolchains leanprover/lean4:v4.36.0,leanprover/lean4:v4.33.1
#   ./scripts/check_lean_g3_compat.sh --skip-mutants
#   ./scripts/check_lean_g3_compat.sh --no-kernel
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TOOLCHAINS_CSV="${LEAN_COMPAT_TOOLCHAINS:-leanprover/lean4:v4.36.0,leanprover/lean4:v4.33.1}"
SKIP_MUTANTS=0
RUN_KERNEL=1
REQUIRE_AENEAS=0

while [ $# -gt 0 ]; do
  case "$1" in
    --toolchains)
      TOOLCHAINS_CSV="$2"
      shift 2
      ;;
    --skip-mutants)
      SKIP_MUTANTS=1
      shift
      ;;
    --no-kernel)
      RUN_KERNEL=0
      shift
      ;;
    --require-aeneas)
      REQUIRE_AENEAS=1
      shift
      ;;
    -h|--help)
      sed -n '16,37p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

for d in "$HOME/.elan/bin" "$HOME/.local/bin" "$HOME/.cargo/bin"; do
  if [ -d "$d" ] && [[ ":$PATH:" != *":$d:"* ]]; then
    export PATH="$d:$PATH"
  fi
done

for cmd in elan lake lean python3; do
  if ! command -v "$cmd" >/dev/null 2>&1; then
    echo "ERROR: required command '$cmd' not found in PATH" >&2
    exit 1
  fi
done

IFS=',' read -r -a TOOLCHAINS <<< "$TOOLCHAINS_CSV"
INSTALLED_TOOLCHAINS="$(elan toolchain list)"
for tc in "${TOOLCHAINS[@]}"; do
  if ! echo "$INSTALLED_TOOLCHAINS" | grep -qF "$tc"; then
    echo "ERROR: elan toolchain '$tc' is not installed (run: elan toolchain install $tc)" >&2
    exit 1
  fi
done

T_START="$(python3 -c 'import time; print(time.perf_counter())')"
GATE_PY="$ROOT/scripts/check_lean_proof_gates.py"

TMP_WORK="$(mktemp -d)"
trap 'rm -rf "$TMP_WORK"' EXIT
SPEC_LOCK_MANIFEST="$TMP_WORK/spec_sha256.json"

echo "=== [1/6] Dynamic discovery, anti-cheat scan, #guard_msgs, non-vacuity & spec lock ==="
python3 "$GATE_PY" scan \
  --root "$ROOT" \
  --module-dir starter-rule-decision/RuleDecision \
  --module-dir starter-rule-decision/RuleDecision.lean \
  --module-dir pilots/cel-dnf-sigma/CelDnfSigma \
  --module-dir pilots/cel-dnf-sigma/CelDnfSigma.lean \
  --module-dir pilots/lean-cabi-oracle/LeanCabiOracle \
  --module-dir pilots/lean-cabi-oracle/LeanCabiOracle.lean \
  --module-dir probes/alternatives-shootout/lean-oracle/Oracle \
  --guard-file starter-rule-decision/RuleDecision/Audit.lean \
  --guard-file pilots/cel-dnf-sigma/CelDnfSigma/Audit.lean \
  --guard-file pilots/lean-cabi-oracle/LeanCabiOracle/Audit.lean \
  --guard-file starter-rule-decision/aeneas-lean/AeneasRuleDecision/Audit.lean \
  --guard-file pilots/cel-dnf-sigma/aeneas-lean/AeneasCelDnfSigma/Audit.lean

python3 "$GATE_PY" nonvac \
  --root "$ROOT" \
  --required "spec_defaultDeny_preconditions_inhabited,spec_askResolution_preconditions_inhabited,spec_celDnf_preconditions_inhabited,spec_complexity_preconditions_inhabited,spec_sigma_preconditions_inhabited,cabi_schema_preconditions_inhabited,cabi_scalar_codec_preconditions_inhabited,aeneas_defaultDeny_preconditions_inhabited,aeneas_complexity_preconditions_inhabited" \
  starter-rule-decision/RuleDecision/Audit.lean \
  pilots/cel-dnf-sigma/CelDnfSigma/Audit.lean \
  pilots/lean-cabi-oracle/LeanCabiOracle/Audit.lean \
  starter-rule-decision/aeneas-lean/AeneasRuleDecision/Audit.lean \
  pilots/cel-dnf-sigma/aeneas-lean/AeneasCelDnfSigma/Audit.lean

python3 "$GATE_PY" spec-lock write --root "$ROOT" --manifest "$SPEC_LOCK_MANIFEST"

stage_clean_copy() {
  local dest="$1"
  local include_aeneas="${2:-0}"
  rm -rf "$dest"
  mkdir -p "$dest/pilots" "$dest/probes/alternatives-shootout"
  python3 - "$ROOT" "$dest" "$include_aeneas" <<'PY'
import pathlib, shutil, sys

src_root = pathlib.Path(sys.argv[1])
dst_root = pathlib.Path(sys.argv[2])
include_aeneas = sys.argv[3] == "1"
extra = () if include_aeneas else ("aeneas-lean",)
ignore = shutil.ignore_patterns(
    ".lake", "target", "build", ".git", ".jj", "rust-slice", "rust-bridge",
    "verus-slice", "patches", "lake-manifest.json", *extra,
)

for rel in [
    "starter-rule-decision",
    "pilots/cel-dnf-sigma",
    "pilots/lean-cabi-oracle",
    "probes/alternatives-shootout/lean-oracle",
]:
    shutil.copytree(src_root / rel, dst_root / rel, ignore=ignore)
PY
}

smoke_test_oracles() {
  local tc="$1"
  local work_dir="$2"

  local cel_bin="$work_dir/pilots/cel-dnf-sigma/.lake/build/bin/cel_oracle"
  local cel_resp
  cel_resp="$(printf 'EVAL_CEL\thttp.method == "GET"\thttp.method=S:GET\n' | "$cel_bin")"
  if [[ "$cel_resp" != OK$'\t'true* ]]; then
    echo "FAIL [$tc]: cel_oracle smoke test unexpected output: $cel_resp" >&2
    exit 1
  fi
  local sigma_resp
  sigma_resp="$(printf 'EVAL_SIGMA_GUARD_NOT\ttcp.port=443\thttp.method=GET\ttcp.port=S:443\n' | "$cel_bin")"
  if [ "$sigma_resp" != $'OK\ttrue\tfalse\ttrue' ]; then
    echo "FAIL [$tc]: cel_oracle Sigma smoke test unexpected output: $sigma_resp" >&2
    exit 1
  fi

  local rd_bin="$work_dir/probes/alternatives-shootout/lean-oracle/.lake/build/bin/lean_oracle"
  local rd_resp
  rd_resp="$(printf 'EVAL_BOUNDARY\tnetwork.connect\t-\t-\t-\n' | "$rd_bin")"
  if [[ "$rd_resp" != OK$'\t'block$'\t'false* ]]; then
    echo "FAIL [$tc]: lean_oracle smoke test unexpected output: $rd_resp" >&2
    exit 1
  fi
  echo "  OK [$tc]: native cel_oracle & lean_oracle binaries passed live stdio smoke queries"
}

RD_THEOREMS="Capsem.RuleDecision.theorem1_escalate_only_lattice,Capsem.RuleDecision.theorem2_default_deny_network_boundary,Capsem.RuleDecision.theorem3_ask_resolution_integrity,Capsem.RuleDecision.theorem4_plugin_escalation_metadata_integrity,Capsem.RuleDecision.selected_enforcement_rule_is_enforcing,Capsem.RuleDecision.security_enforcement_decision_ask_id_none,Capsem.RuleDecision.apply_event_decision_action_only_monotone,Capsem.RuleDecision.evaluate_boundary_upstream_default_deny_network,Capsem.RuleDecision.Mutants.mutant_M1_violates_monotonicity,Capsem.RuleDecision.Mutants.mutant_M2_violates_default_deny_network,Capsem.RuleDecision.Mutants.mutant_M3_violates_stale_ask_non_downgrade,Capsem.RuleDecision.Mutants.mutant_M4_violates_ask_resolution_integrity,Capsem.RuleDecision.Mutants.mutant_M5_violates_escalation_metadata_integrity,Capsem.RuleDecision.Audit.spec_defaultDeny_preconditions_inhabited,Capsem.RuleDecision.Audit.spec_askResolution_preconditions_inhabited"
CEL_THEOREMS="Capsem.CelDnfSigma.theorem1_cel_dnf_semantic_equivalence,Capsem.CelDnfSigma.theorem2_complexity_ceiling_soundness,Capsem.CelDnfSigma.theorem3_sigma_negation_soundness,Capsem.CelDnfSigma.theorem3a_sigma_buggy_refuted_missing_field,Capsem.CelDnfSigma.theorem3b_sigma_monotone_impossibility,Capsem.CelDnfSigma.theorem3c_sigma_nothas_refuted_present_null,Capsem.CelDnfSigma.blowup_10_clauses_accepted,Capsem.CelDnfSigma.blowup_11_clauses_rejected,Capsem.CelDnfSigma.parse_precedence_and_tighter_than_or,Capsem.CelDnfSigma.splitTopLevel_respects_escaped_quotes,Capsem.CelDnfSigma.Mutants.mutant_M1_violates_dnf_equivalence,Capsem.CelDnfSigma.Mutants.mutant_M2_violates_complexity_ceiling,Capsem.CelDnfSigma.Mutants.mutant_M3_violates_escaped_quote_splitting,Capsem.CelDnfSigma.Mutants.mutant_M4_live_B1a_missing_field_negation,Capsem.CelDnfSigma.Mutants.mutant_M5_naive_nothas_fails_on_present,Capsem.CelDnfSigma.Audit.spec_celDnf_preconditions_inhabited,Capsem.CelDnfSigma.Audit.spec_complexity_preconditions_inhabited,Capsem.CelDnfSigma.Audit.spec_sigma_preconditions_inhabited"
CABI_THEOREMS="Capsem.LeanCabiOracle.Proofs.policyCelField_count_eq,Capsem.LeanCabiOracle.Proofs.policyCelField_names_strictly_sorted,Capsem.LeanCabiOracle.Proofs.policyCelField_str_roundtrip,Capsem.LeanCabiOracle.Proofs.policyCelField_tag_roundtrip,Capsem.LeanCabiOracle.Proofs.policyCelField_all_known,Capsem.LeanCabiOracle.Proofs.knownEventType_count_eq,Capsem.LeanCabiOracle.Proofs.knownEventType_str_roundtrip,Capsem.LeanCabiOracle.Proofs.knownEventType_tag_roundtrip,Capsem.LeanCabiOracle.Proofs.knownEventType_bijection_with_spec,Capsem.LeanCabiOracle.Proofs.generatedRuleAction_count_eq,Capsem.LeanCabiOracle.Proofs.generatedRuleAction_bijection_with_spec,Capsem.LeanCabiOracle.Proofs.generatedComplexityBounds_match_spec,Capsem.LeanCabiOracle.Proofs.scalarCodec_decisionKind_roundtrip,Capsem.LeanCabiOracle.Proofs.scalarCodec_enforcementAction_roundtrip,Capsem.LeanCabiOracle.Proofs.scalarCodec_ruleAction_roundtrip,Capsem.LeanCabiOracle.Proofs.scalarCabi_decisionMerge_sound,Capsem.LeanCabiOracle.Proofs.scalarCabi_requestedDecisionForRule_sound,Capsem.LeanCabiOracle.Proofs.scalarCabi_decisionStageForRule_sound,Capsem.LeanCabiOracle.Proofs.scalarCabi_applyEventDecision_sound,Capsem.LeanCabiOracle.Proofs.scalarCabi_defaultDenyEventTypes_exact,Capsem.LeanCabiOracle.Proofs.scalarCabi_conjoinComplexity_sound,Capsem.LeanCabiOracle.Proofs.scalarCabi_disjoinComplexity_sound,Capsem.LeanCabiOracle.Audit.cabi_schema_preconditions_inhabited,Capsem.LeanCabiOracle.Audit.cabi_scalar_codec_preconditions_inhabited"

V436_WORK=""
V436_TC=""

echo "=== [2/6] Dual-toolchain cold builds, #guard_msgs axiom audits & oracle smoke tests ==="
for tc in "${TOOLCHAINS[@]}"; do
  tc_slug="$(echo "$tc" | tr ':/' '__')"
  tc_work="$TMP_WORK/$tc_slug"
  stage_clean_copy "$tc_work" 0
  echo "--- Toolchain: $tc ---"

  for pkg in starter-rule-decision pilots/cel-dnf-sigma pilots/lean-cabi-oracle probes/alternatives-shootout/lean-oracle; do
    t0="$(python3 -c 'import time; print(time.perf_counter())')"
    build_log="$TMP_WORK/build_${tc_slug}_$(basename "$pkg").log"
    if ! (cd "$tc_work/$pkg" && ELAN_TOOLCHAIN="$tc" lake build >"$build_log" 2>&1); then
      cat "$build_log" >&2
      exit 1
    fi
    dt="$(python3 -c 'import sys, time; print(f"{time.perf_counter() - float(sys.argv[1]):.2f}s")' "$t0")"
    echo "  PASS build $pkg ($tc) in $dt"
  done

  python3 "$GATE_PY" axioms \
    --pkg-dir "$tc_work/starter-rule-decision" \
    --audit-file "RuleDecision/Audit.lean" \
    --allowed "propext,Quot.sound" \
    --expected "$RD_THEOREMS" \
    --toolchain "$tc"
  python3 "$GATE_PY" axioms \
    --pkg-dir "$tc_work/pilots/cel-dnf-sigma" \
    --audit-file "CelDnfSigma/Audit.lean" \
    --allowed "propext,Classical.choice,Quot.sound" \
    --expected "$CEL_THEOREMS" \
    --toolchain "$tc"
  python3 "$GATE_PY" axioms \
    --pkg-dir "$tc_work/pilots/lean-cabi-oracle" \
    --audit-file "LeanCabiOracle/Audit.lean" \
    --allowed "propext,Classical.choice,Quot.sound" \
    --expected "$CABI_THEOREMS" \
    --toolchain "$tc"
  smoke_test_oracles "$tc" "$tc_work"

  if [[ "$tc" == *v4.36* ]] || [ -z "$V436_WORK" ]; then
    V436_WORK="$tc_work"
    V436_TC="$tc"
  fi
done

echo "=== [3/6] Aeneas-extracted Lean package builds & #guard_msgs axiom audits ==="
AENEAS_BACKEND_FOUND=0
if [ -n "${AENEAS_LEAN_DIR:-}" ] && [ -f "${AENEAS_LEAN_DIR}/lakefile.lean" ]; then
  AENEAS_BACKEND_FOUND=1
elif [ -f "$HOME/.cache/fv-tools/aeneas/backends/lean/lakefile.lean" ]; then
  AENEAS_BACKEND_FOUND=1
fi

if [ "$AENEAS_BACKEND_FOUND" = "1" ]; then
  AENEAS_WORK="$TMP_WORK/aeneas_work"
  stage_clean_copy "$AENEAS_WORK" 1

  "$AENEAS_WORK/starter-rule-decision/scripts/ensure-aeneas-cache.sh" "$AENEAS_WORK/starter-rule-decision/aeneas-lean"
  (cd "$AENEAS_WORK/starter-rule-decision/aeneas-lean" && ELAN_TOOLCHAIN="$V436_TC" lake build)
  python3 "$GATE_PY" axioms \
    --pkg-dir "$AENEAS_WORK/starter-rule-decision/aeneas-lean" \
    --audit-file "AeneasRuleDecision/Audit.lean" \
    --allowed "propext,Classical.choice,Quot.sound" \
    --expected "Capsem.AeneasRuleDecision.theorem1_escalate_only_lattice,Capsem.AeneasRuleDecision.theorem2_default_deny_network_boundary,Capsem.AeneasRuleDecision.theorem3_plugin_escalation_metadata_integrity,Capsem.AeneasRuleDecision.mutant_M1_violates_aeneas_monotonicity,Capsem.AeneasRuleDecision.Audit.aeneas_defaultDeny_preconditions_inhabited" \
    --toolchain "$V436_TC"

  "$AENEAS_WORK/pilots/cel-dnf-sigma/scripts/ensure-aeneas-cache.sh" "$AENEAS_WORK/pilots/cel-dnf-sigma/aeneas-lean"
  (cd "$AENEAS_WORK/pilots/cel-dnf-sigma/aeneas-lean" && ELAN_TOOLCHAIN="$V436_TC" lake build)
  python3 "$GATE_PY" axioms \
    --pkg-dir "$AENEAS_WORK/pilots/cel-dnf-sigma/aeneas-lean" \
    --audit-file "AeneasCelDnfSigma/Audit.lean" \
    --allowed "propext,Classical.choice,Quot.sound" \
    --expected "Capsem.AeneasCelDnfSigma.theorem1_aeneas_complexity_ceiling,Capsem.AeneasCelDnfSigma.theorem2_aeneas_dnf_distribution,Capsem.AeneasCelDnfSigma.theorem3_aeneas_sigma_negation,Capsem.AeneasCelDnfSigma.saturating_mul_usize_spec,Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_fixed_sound,Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_buggy_refuted_B1a,Capsem.AeneasCelDnfSigma.aeneas_sigma_neg_nothas_refuted_B1b,Capsem.AeneasCelDnfSigma.Audit.aeneas_complexity_preconditions_inhabited" \
    --toolchain "$V436_TC"
elif [ "$REQUIRE_AENEAS" = "1" ]; then
  echo "ERROR: --require-aeneas set but Aeneas Lean backend not found" >&2
  exit 1
else
  echo "  INFO: Aeneas Lean backend not present; Aeneas files passed source scan & nonvac checks."
fi

echo "=== [4/6] External kernel replay (leanexport + nanoda_bin / comparator) ==="
if [ "$RUN_KERNEL" = "1" ]; then
  TC_PREFIX="$(ELAN_TOOLCHAIN="$V436_TC" lean --print-prefix)"
  LEANEXPORT_BIN="$TC_PREFIX/bin/leanexport"
  NANODA_BIN="$TC_PREFIX/bin/nanoda_bin"

  if [ -x "$LEANEXPORT_BIN" ] && [ -x "$NANODA_BIN" ]; then
    run_nanoda_pkg() {
      local pkg_dir="$1"
      local root_mod="$2"
      local decls_csv="$3"
      local label="$4"
      local allowed_axioms_csv="$5"
      local exp_file="$TMP_WORK/${label}.ndjson"
      local cfg_file="$TMP_WORK/${label}_nanoda.json"
      local -a decl_args=()
      IFS=',' read -r -a decl_args <<< "$decls_csv"
      local -a ax_args=()
      IFS=',' read -r -a ax_args <<< "$allowed_axioms_csv"
      local -a comp_prims=(
        Quot Quot.mk Quot.lift Quot.ind
        Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
        Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
        String.ofList Char.ofNat List eagerReduce
        Nat String String.mk Char optParam autoParam semiOutParam outParam
      )
      local t0
      t0="$(python3 -c 'import time; print(time.perf_counter())')"
      local extra_lean_path="${6:-}"
      local full_lean_path="$pkg_dir/.lake/build/lib/lean"
      if [ -n "$extra_lean_path" ]; then
        full_lean_path="$extra_lean_path:$full_lean_path"
      fi
      LEAN_ABORT_ON_PANIC=1 \
      LEAN_PATH="$full_lean_path" \
        "$LEANEXPORT_BIN" "$root_mod" -- "${decl_args[@]}" "${ax_args[@]}" "${comp_prims[@]}" > "$exp_file"
      python3 - "$exp_file" "$cfg_file" "${decl_args[0]}" "$allowed_axioms_csv" <<'PY'
import json, sys
exp_file, cfg_file, first_decl, ax_csv = sys.argv[1:]
cfg = {
    "export_file_path": exp_file,
    "use_stdin": False,
    "num_threads": 4,
    "permitted_axioms": [a for a in ax_csv.split(",") if a],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "pp_declars": [first_decl],
    "pp_to_stdout": True,
    "print_success_message": True,
}
open(cfg_file, "w").write(json.dumps(cfg, indent=2) + "\n")
PY
      local n_out
      n_out="$("$NANODA_BIN" "$cfg_file")"
      local summary
      summary="$(echo "$n_out" | grep -E "Checked [0-9]+ declarations" || true)"
      if ! echo "$summary" | grep -q "with no errors"; then
        echo "FAIL [$label nanoda_bin]: unexpected output:" >&2
        echo "$n_out" >&2
        exit 1
      fi
      local dt
      dt="$(python3 -c 'import sys, time; print(f"{time.perf_counter() - float(sys.argv[1]):.2f}s")' "$t0")"
      echo "  PASS [$label]: leanexport + nanoda_bin ($summary) in $dt"
    }

    run_nanoda_pkg "$V436_WORK/starter-rule-decision" "RuleDecision" "$RD_THEOREMS" "RuleDecision" "propext,Quot.sound"
    run_nanoda_pkg "$V436_WORK/pilots/cel-dnf-sigma" "CelDnfSigma" "$CEL_THEOREMS" "CelDnfSigma" "propext,Classical.choice,Quot.sound"
    run_nanoda_pkg "$V436_WORK/pilots/lean-cabi-oracle" "LeanCabiOracle" "$CABI_THEOREMS" "LeanCabiOracle" "propext,Classical.choice,Quot.sound" \
      "$V436_WORK/starter-rule-decision/.lake/build/lib/lean:$V436_WORK/pilots/cel-dnf-sigma/.lake/build/lib/lean"

    if command -v bwrap >/dev/null 2>&1 && bwrap --ro-bind / / --dev /dev --proc /proc true >/dev/null 2>&1; then
      run_comparator_pkg() {
        local pkg_dir="$1"
        local label="$2"
        local challenge_mod="$3"
        local solution_mod="$4"
        local theorems_csv="$5"
        local axioms_csv="$6"
        local ndjson_file="$7"
        local comp_cfg="$TMP_WORK/comparator_${label}.json"
        python3 - "$comp_cfg" "$NANODA_BIN" "$challenge_mod" "$solution_mod" "$theorems_csv" "$axioms_csv" <<'PY'
import json, sys
cfg_path, nanoda_bin, chal_mod, sol_mod, thms_csv, ax_csv = sys.argv[1:]
cfg = {
    "challenge_module": chal_mod,
    "solution_module": sol_mod,
    "theorem_names": [t for t in thms_csv.split(",") if t],
    "definition_names": [],
    "permitted_axioms": [a for a in ax_csv.split(",") if a],
    "external_kernels": {"nanoda": [nanoda_bin]},
}
open(cfg_path, "w").write(json.dumps(cfg, indent=2) + "\n")
PY
        local t0
        t0="$(python3 -c 'import time; print(time.perf_counter())')"
        (
          cd "$pkg_dir"
          ELAN_TOOLCHAIN="$V436_TC" lake comparator \
            --config="$comp_cfg" \
            --challenge-from-export="$ndjson_file" \
            --solution-from-export="$ndjson_file"
        )
        local dt
        dt="$(python3 -c 'import sys, time; print(f"{time.perf_counter() - float(sys.argv[1]):.2f}s")' "$t0")"
        echo "  PASS [$label]: lake comparator + nanoda replay accepted in $dt"
      }

      run_comparator_pkg "$V436_WORK/starter-rule-decision" "RuleDecision" \
        "RuleDecision.Audit" "RuleDecision.Audit" \
        "$RD_THEOREMS" "propext,Quot.sound" "$TMP_WORK/RuleDecision.ndjson"
      run_comparator_pkg "$V436_WORK/pilots/cel-dnf-sigma" "CelDnfSigma" \
        "CelDnfSigma.Audit" "CelDnfSigma.Audit" \
        "$CEL_THEOREMS" "propext,Classical.choice,Quot.sound" "$TMP_WORK/CelDnfSigma.ndjson"
    else
      echo "  INFO: bwrap sandbox unavailable here; skipped lake comparator bwrap wrapper (leanexport + nanoda_bin already verified)."
    fi
  else
    echo "ERROR: leanexport/nanoda_bin missing from $TC_PREFIX/bin (use --no-kernel to skip)" >&2
    exit 1
  fi
else
  echo "  SKIPPED (--no-kernel)"
fi

echo "=== [5/6] Seeded cheat-mutant negative controls (anti-reward-hacking self-tests) ==="
ELAN_TOOLCHAIN="$V436_TC" python3 "$GATE_PY" self-test

echo "=== [6/6] Seeded semantic mutant re-injection gates (--lean-only) ==="
if [ "$SKIP_MUTANTS" = "0" ]; then
  MUT_WORK="$TMP_WORK/mutants"
  stage_clean_copy "$MUT_WORK" 0
  "$MUT_WORK/starter-rule-decision/scripts/check.sh" --lean-only
  "$MUT_WORK/pilots/cel-dnf-sigma/scripts/check.sh" --lean-only
else
  echo "  SKIPPED (--skip-mutants)"
fi

python3 "$GATE_PY" spec-lock verify --root "$ROOT" --manifest "$SPEC_LOCK_MANIFEST"

TOTAL_DT="$(python3 -c 'import sys, time; print(f"{time.perf_counter() - float(sys.argv[1]):.2f}s")' "$T_START")"
echo "ALL LEAN PROOF GATES & COMPATIBILITY CHECKS PASSED in $TOTAL_DT."
