# Full Pilot C-01 Report: `capsem-config` CEL-to-DNF Compiler, Complexity Bounds & Sigma Negation Soundness (`B1a` + `B1b`)

*Prepared 2026-11-27 ET for Wave 1 Pilot C-01 against `google/capsem` `upstream-main` (`crates/capsem-config/src/condition.rs`, `crates/capsem-config/src/security_rule_profile/sigma.rs`, and `crates/capsem-config/src/types.rs`), executing the full multi-layer verification stack (`Pure Lean 4 v4.36.0` + `Compiled Charon/Aeneas` + `Z3 4.16.0 QF_S` + `>=10,000`-case live `capsem-config` `proptest!` + upstream `B1` fix patch) on a 16-core x86\_64 Linux runner.*

---

## 1. Executive Summary

Full Pilot **C-01** verifies the `904`-LoC CEL-to-DNF policy compiler and Sigma rule translator in `capsem-config` (`condition.rs` `631` LoC + `sigma.rs` `273` LoC) end-to-end across **four complementary assurance layers**, all driven by a single reproducible gate ([`scripts/check.sh`](scripts/check.sh), **`47.49s`** total, **`0` skipped tests**):

1. **Zero-Dependency Pure Lean 4 Formalization (`v4.36.0`, `0` `sorry`, `15` audited theorems):**
   - Proves **`Spec_CelDnfSemanticEquivalence`** (`theorem1_cel_dnf_semantic_equivalence`): for every `AtomOracle`, every 3-state `PolicySubject` valuation `σ`, and every CEL AST `e`, whenever `compileToDnf e = .ok dnf`, evaluation is infallible (`dnf.length ≥ 1`) and semantically identical (`evalDnf o σ dnf = evalAst o σ e`).
   - Proves **`Spec_ComplexityCeilingSoundness`** (`theorem2_complexity_ceiling_soundness`, `blowup_10_clauses_accepted`, `blowup_11_clauses_rejected`): `MAX_COMPILED_CLAUSES = 1024`, `MAX_COMPILED_ATOMS = 16384`, and 64-bit saturating arithmetic (`satMul64`/`satAdd64`) strictly prevent wraparound overflow bypasses and reject `2^11 = 2048`-clause blowup *before* allocation.
   - Proves **`Spec_SigmaNegationSoundness`** (`theorem3_sigma_negation_soundness`) and surfaces a **new second-order bug class (`B1b`)** beyond the original missing-field finding (`B1a`):
     - **`B1a` (`theorem3a_sigma_buggy_refuted_missing_field`)**: live `sigma.rs:208-219` (`field != "v"`) fails open when `σ(field) = none` (missing optional field).
     - **Monotone impossibility (`theorem3b_sigma_monotone_impossibility`)**: no positive boolean combination of unmodified `condition.rs` atoms can ever fire on `none` — proving `B1` cannot be fixed in `sigma.rs` alone.
     - **New `B1b` discovery (`theorem3c_sigma_nothas_refuted_present_null`)**: even the previously proposed naive fix `(!has(f) || f != "v")` **still fails open** when `σ(f) = some .present` (JSON `null`, array, or object in `types.rs:385`), because `has(f)` checks `is_some()` (`true` on `Present`) while `f != "v"` checks `as_string()` (`None` $\to$ `false` on `Present`)!
     - **Universal 3-state repair (`theorem3_sigma_negation_soundness`)**: compiling Sigma negation to exact atomic negation `!(f == "v")` (with `ConditionAtom::Not` in `condition.rs`) is proved universally sound across **all 3 `PolicySubjectValue` states** (`None`, `Some(Present)`, `Some(String/Bool)`) and incurs **zero extra DNF clause blowup** compared to `(!has(f) || f != "v")`.
2. **Compiled Charon + Aeneas Extraction (`rust-slice/` $\to$ `aeneas-lean/`, `0` generated axioms, `7` audited theorems):**
   - Extracted `18/18` safe-Rust functions (`356` LoC in [`aeneas-lean/CelDnfSigmaCore.lean`](aeneas-lean/CelDnfSigmaCore.lean)) via pinned bundled `charon 0.1.322` + `aeneas nightly-2026.11.21-2e3d448`, reusing the single shared `~/.cache/fv-tools/aeneas` `mathlib4` cache (`scripts/ensure-aeneas-cache.sh`, zero `.lake` duplication).
   - Proved **`theorem1_aeneas_complexity_ceiling`** (including full overflow-free proof of `saturating_mul_usize` and `check_conjoin_complexity`), **`theorem2_aeneas_dnf_distribution`**, and **`theorem3_aeneas_sigma_negation`** (exact repair + `B1a` and `B1b` refutations) directly over the compiled Aeneas `Result` monadic functions (`0` `sorry`, axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$).
3. **Direct `Z3 4.16.0` (`QF_S`) 3-State Verification & Live `capsem-config` Differential Grounding (`11,000` live `proptest!` cases):**
   - [`scripts/z3_cel_sigma_verify.py`](scripts/z3_cel_sigma_verify.py) encodes the exact 3-state `(p_f, s_f, v_f)` model (`s_f => p_f`), automatically synthesizing `SAT` witnesses for `B1a` (`36 ms`), `B1b` refuting `!has(f) || f != v` (`26–48 ms`), and `M1` (`39 ms`), proving monotone impossibility (`17 ms`) and universal 3-state soundness of `!(f == v)` (`UNSAT`, `34–56 ms`), plus Track 2 (`RT4`) shadowing/subsumption/MUC benchmarks up to `N = 50` rules (`16.44 ms/rule`).
   - [`rust-bridge/`](rust-bridge/) links **unmodified live `capsem-config`** directly against the native Lean 4 [`cel_oracle`](CelDnfSigma/Oracle.lean) executable: **`10,000/10,000`** random CEL formulas (nested `&&`/`||`/parens, escaped quotes, all 7 atom operators, 3-state JSON subjects over real `SECURITY_EVENT_CEL_FIELDS`) matched with **`0` discrepancies** (`12.05s`), **`1,000/1,000`** live Sigma YAML rules matched the Lean buggy model (`0` discrepancies, `2.44s`, reproducing `B1a` & `B1b`), and exact complexity boundaries (`1024`/`2048` clauses, `16384`/`17408` atoms) matched 1-for-1.
4. **Upstream `B1` Fix Patch & 5-Mutant Re-Injection Gate:**
   - **`5/5` seeded semantic mutants killed** by live source re-injection into `CelDnfSigma/Spec.lean` (`Spec.lean` compiles cleanly, `Proofs.lean` fails `lake build`): `M1` (`&&`/`||` precedence swap), `M2` (`saturating_mul` overflow bypass), `M3` (quote-escape drop in `split_top_level_operator`), `M4` (live `B1a` missing-field negation), and `M5` (naive `!has || !=` `B1b` JSON-`null` failure).
   - Exported clean upstream patch [`patches/01-sigma-missing-field-negation.patch`](patches/01-sigma-missing-field-negation.patch) (`git apply --check` clean on `upstream-main` `c1018eacb`), verified in a detached `capsem` `upstream-main` worktree with **`93/93` `capsem-config` unit tests passing** + **`1,000/1,000` patched live Sigma YAML differential cases** matching Lean `compileSigmaCondFixed` (`0` discrepancies, fixing `B1a` and `B1b`).

---

## 2. Live Findings: `B1a` (Missing Field) & New `B1b` (`PolicySubjectValue::Present`)

Inspecting `crates/capsem-config/src/types.rs:354-389` alongside `condition.rs:233-280` revealed that Capsem fields inhabit a **3-state domain**, not a 2-state `Option<String>`:

| Subject JSON Input | `get_policy_field(f)` | `has(f)` | `as_string()` | `f == "GET"` | Live `f != "GET"` | Naive `!has(f) \|\| f != "GET"` | Exact `!(f == "GET")` | Ideal `¬(f == "GET")` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `{}` (absent) | `None` | `false` | `None` | `false` | **`false` (`B1a`)** | `true` | **`true`** | `true` |
| `{"f": null}` / `[]` / `{}` | `Some(Present)` | **`true`** | **`None`** | `false` | **`false` (`B1b`)** | **`false` (`B1b`)** | **`true`** | `true` |
| `{"f": "POST"}` | `Some(String("POST"))` | `true` | `Some("POST")` | `false` | `true` | `true` | **`true`** | `true` |
| `{"f": "GET"}` | `Some(String("GET"))` | `true` | `Some("GET")` | `true` | `false` | `false` | **`false`** | `false` |

**Why `!(f == "v")` dominates `(!has(f) || f != "v")`:**
1. **Complete 3-state soundness**: handles `None` (`B1a`), `Some(Present)` (`B1b`), and `Some(String/Bool)` identically to classical Sigma negation.
2. **Zero DNF blowup**: `!(f == "v")` is a single negated atom, preserving the exact 1-to-1 clause count of existing `sigma.rs` rather than adding disjunction branches per field.
3. **Standard CEL syntax & bounded parsing**: `ConditionAtom::parse_with` in [`patches/01-sigma-missing-field-negation.patch`](patches/01-sigma-missing-field-negation.patch) accepts `!has(f)`, `!f.contains("x")`, and parenthesized `!(f == "v")`, rejects repeated `!!` and unparenthesized `!f == "v"`, and delegates to a non-recursive `parse_unnegated_with` (zero stack-overflow risk).

---

## 3. Verification Artifacts, Theorem Inventory & Measured Results

### 3.1 Pure Lean 4 (`CelDnfSigma/`) — Zero External Lake Deps (`v4.36.0`)

- **Files**: [`CelDnfSigma/Spec.lean`](CelDnfSigma/Spec.lean), [`CelDnfSigma/Proofs.lean`](CelDnfSigma/Proofs.lean), [`CelDnfSigma/Mutants.lean`](CelDnfSigma/Mutants.lean), [`CelDnfSigma/Audit.lean`](CelDnfSigma/Audit.lean), [`CelDnfSigma/Oracle.lean`](CelDnfSigma/Oracle.lean).
- **Hygiene**: `0` `sorry`, `0` `admit`, `0` `opaque`, `0` custom `axiom`.
- **Audited Theorems (`15/15`, axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$)**:
  - `theorem1_cel_dnf_semantic_equivalence` (`Spec_CelDnfSemanticEquivalence`)
  - `theorem2_complexity_ceiling_soundness` (`Spec_ComplexityCeilingSoundness`)
  - `theorem3_sigma_negation_soundness` (`Spec_SigmaNegationSoundness`), plus component theorems `theorem3a_sigma_buggy_refuted_missing_field`, `theorem3b_sigma_monotone_impossibility`, `theorem3c_sigma_nothas_refuted_present_null`
  - `blowup_10_clauses_accepted` (`2^10 = 1024` clauses, `10,240` atoms), `blowup_11_clauses_rejected` (`2^11 = 2048 > 1024` rejected pre-allocation)
  - `parse_precedence_and_tighter_than_or` (`&&` tighter than `||`), `splitTopLevel_respects_escaped_quotes` (`\"`, `\'`, `\\` inside string literals)
  - Formal mutant refutations `mutant_M1_violates_dnf_equivalence` through `mutant_M5_naive_nothas_fails_on_present` (`mutant_M2` uses zero axioms).

### 3.2 Compiled Aeneas + Safe-Rust Slice (`rust-slice/` + `aeneas-lean/`)

- **Toolchain**: `charon 0.1.322 (9e193f03)` + `aeneas nightly-2026.11.21-2e3d448` + shared `~/.cache/fv-tools/aeneas/backends/lean/.lake` (`scripts/ensure-aeneas-cache.sh`, zero `.lake` duplication).
- **Extraction**: `18/18` functions extracted from [`rust-slice/src/lib.rs`](rust-slice/src/lib.rs) into [`aeneas-lean/CelDnfSigmaCore.lean`](aeneas-lean/CelDnfSigmaCore.lean) (`356` LoC, **`0` generated axioms**, byte-identical `diff -u` verified in `check.sh`; `rust-slice` `cargo test`: `2/2` pass).
- **Audited Aeneas Theorems (`7/7`, axioms $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$)**:
  - `theorem1_aeneas_complexity_ceiling` (incl. `saturating_mul_usize_spec`, `check_complexity_spec`, `check_disjoin_complexity_spec`, `check_conjoin_complexity_spec`)
  - `theorem2_aeneas_dnf_distribution` (panic-freedom & equivalence of `eval_dnf_2x2_product` vs `eval_ast_2x2_conj_of_disj`)
  - `theorem3_aeneas_sigma_negation` (`aeneas_sigma_neg_fixed_sound`, `aeneas_sigma_neg_buggy_refuted_B1a`, `aeneas_sigma_neg_nothas_refuted_B1b`)
- **Trust-Boundary Honesty Note**: Consistent with Track 2 ([`../../probes/aeneas-stress-test/REPORT.md`](../../probes/aeneas-stress-test/REPORT.md)), unmodified `condition.rs`/`sigma.rs` only extract `19–20%` cleanly in Aeneas due to `?`-in-loops, `str::Pattern`, `LazyLock` arrow types, and `&serde_json::Value`. Here Aeneas verifies the extracted pure algebraic/numeric core (`0` axioms), while **Stage 7** grounds the full unmodified `capsem-config` parser/evaluator directly via `11,000` live differential `proptest!` traces against `cel_oracle`.

### 3.3 Z3 `4.16.0` (`QF_S`) 3-State Verification & Track 2 (`RT4`) Benchmarks

Measured via [`scripts/z3_cel_sigma_verify.py`](scripts/z3_cel_sigma_verify.py):

| Query | Z3 Result | Latency | Finding |
| :--- | :---: | ---: | :--- |
| Minimal `B1a` (`p_http_method = false`) | **`sat`** | `36.3 ms` | Synthesizes missing-field fail-open witness |
| Minimal `B1b` (`!has(f) \|\| f != v`) | **`sat`** | `25.8 ms` | Auto-synthesizes `p_http_method = true, s_http_method = false` (`Present`/`null`) |
| Minimal exact repair `!(f == v)` (3-state) | **`unsat`** | `56.5 ms` | Zero counterexamples across `None`, `Present`, `String`/`Bool` |
| `tests.rs:58` rule (buggy / naive `!has` / exact) | `sat` / `sat` / **`unsat`** | `32.9` / `48.3` / `36.0 ms` | Confirms both `B1a` and `B1b` on Capsem's own regression rule & verifies fix |
| Monotone impossibility in current `condition.rs` | **`unsat`** | `16.6 ms` | Proves `condition.rs` must add negation |
| CEL AST vs. DNF `QF_S` string methods | **`unsat`** | `20.4 ms` | Equivalence over unbounded `contains`/`startsWith`/`endsWith`/`==`/`!(==)` |
| Mutant `M1` (`&&`/`||` precedence swap) | **`sat`** | `39.3 ms` | Killed with concrete `QF_S` counterexample |
| `RT4` shadowing (`N = 10` / `20` / `50` rules) | `10`/`20`/`50` checks | `245.9` / `717.7` / `822.0 ms` | `16.4–35.9 ms/rule`; subsumption `16–37 ms`; MUC `18–40 ms` |

### 3.4 Live `capsem-config` Grounding & Upstream Patch Verification

| Verification Run | Target `capsem-config` | Cases / Tests | Discrepancies / Failures | Runtime |
| :--- | :--- | :---: | :---: | ---: |
| `rust-bridge` CEL differential (`check.sh` Stage 7) | Unmodified live `capsem-config` (`v0.7.2`) | **`10,000`** random CEL formulas + 3-state JSON | **`0`** (`true=2571`) | `12.05s` |
| `rust-bridge` Sigma YAML differential (`check.sh` Stage 7) | Unmodified live `capsem-config` (`v0.7.2`) | **`1,000`** random Sigma YAML rules + `B1a`/`B1b` probes | **`0`** vs buggy model (`4` B1 divergences exposed) | `2.44s` |
| `rust-bridge` complexity boundaries (`check.sh` Stage 7) | Unmodified live `capsem-config` (`v0.7.2`) | `1024`/`2048` clauses, `16384`/`17408` atoms, `2^32 * 2^32` | **`0`** | `<0.1s` |
| Patched `capsem` unit tests | Detached `upstream-main` (`c1018eacb`) + `01-sigma-missing-field-negation.patch` | **`93/93`** `capsem-config` unit tests (`0` ignored) | **`0`** | `27.59s` build + `<1s` test |
| Patched Sigma + CEL differential | Detached `upstream-main` (`c1018eacb`) + patch (`CAPSEM_B1_PATCHED=1`) | **`1,000`** Sigma YAML + **`1,000`** CEL cases | **`0`** vs `compileSigmaCondFixed` (`7` B1 bugs fixed) | `1.67s` |

### 3.5 Seeded Semantic Mutant Re-Injection Gate (`5/5` Killed)

| Mutant ID | Injected Fault in `CelDnfSigma/Spec.lean` | `Spec.lean` Compiles? | `Proofs.lean` Result | Killed By |
| :---: | :--- | :---: | :---: | :--- |
| **`M1`** | Swap `"||"` / `"&&"` in `parseExprFuel` | Yes | **FAIL** (`Proofs.lean:375`) | `parse_precedence_and_tighter_than_or` (+ Z3) |
| **`M2`** | Drop `satMul64` $\to$ wrapping `c1 * c2` in `checkConjoinComplexity` | Yes | **FAIL** (`Proofs.lean:156`) | `checkConjoinComplexity_sound` & `theorem2` |
| **`M3`** | Drop backslash-escape tracking in `splitTopLevelFuel` | Yes | **FAIL** (`Proofs.lean:389`) | `splitTopLevel_respects_escaped_quotes` |
| **`M4`** | Revert `compileSigmaFieldNegFixed` to live `B1a` (`f != v`) | Yes | **FAIL** (`Proofs.lean:521`) | `evalAst_compileSigmaFieldNegFixed` & `theorem3` (+ Z3 + Aeneas) |
| **`M5`** | Replace `compileSigmaFieldNegFixed` with naive `!has(f) \|\| f != v` (`B1b`) | Yes | **FAIL** (`Proofs.lean:512`) | `evalAst_compileSigmaFieldNegFixed` & `theorem3` (+ Z3 + Aeneas) |

---

## 4. Reproducing End-to-End

```bash
# With Lean v4.36.0, bundled charon v0.1.322 + aeneas, Z3 4.16.0, Rust, and sibling ../capsem (or $CAPSEM_ROOT):
cd pilots/cel-dnf-sigma
./scripts/check.sh            # Full 8-stage gate (47.49s warm, 0 skipped tests)
./scripts/check.sh --lean-only  # Pure Lean 4 + axiom audit + 5-mutant gate only

# Test upstream B1 patch against a detached capsem upstream-main (c1018eacb) worktree:
git -C "${CAPSEM_ROOT:-../capsem}" worktree add --detach /tmp/capsem-c01-patch upstream-main
git -C /tmp/capsem-c01-patch apply --check "$(pwd)/patches/01-sigma-missing-field-negation.patch"
git -C /tmp/capsem-c01-patch apply "$(pwd)/patches/01-sigma-missing-field-negation.patch"
cargo test --manifest-path /tmp/capsem-c01-patch/Cargo.toml -p capsem-config
```
