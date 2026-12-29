# Week-1 Feasibility Readout: Verifying Capsem `rule_decision.rs`

Empirical feasibility assessment for formalizing
`crates/capsem-core/src/security_engine/rule_decision.rs` (98 LoC) and its
coupled pure decision types from `google/capsem` (measured against commit
`c1018eacbc`, `rule_decision.rs` SHA-256 `f600876e83f1a59a...`).

## Executive Summary

- **Verdict: Go for Lean 4 (with targeted Rust decoupling for Aeneas) on Phase 1a.**
- **Charon + Aeneas actually extracts unmodified `capsem-core::security_engine::rule_decision` with zero errors** once sibling crate `CompiledSecurityRule` is marked `--include` and 16 unrelated payload structs on `SecurityEvent` are marked `--opaque` (`3.68s` Charon + `0.67s` Aeneas -> `880` Lean lines, `13/13` transparent functions).
- **However, direct extraction from live `capsem-core` hits four concrete friction points** (workspace wrapper collision, `-D warnings` nightly deprecation, `CompiledSecurityRule` cross-crate private field, and `Option::map(SecurityEventId::as_str)` / `str::to_string` higher-ranked `FnOnce` closures in `with_ask_resolution`, plus `Aeneas`'s `mathlib4` dependency).
- **Extracting a thin pure Rust decision slice (`rust-slice/src/lib.rs`) eliminates 100% of Aeneas errors and axioms**: Charon (`0.09s`) + Aeneas (`0.76s`) extracts `14/14` functions into `450` lines of Lean 4 with **zero generated axioms**.
- **Pure Lean 4 starter suite (`RuleDecision/`) builds from scratch in `1.45s`** with zero Lake dependencies, proves all 3 top-level theorems with **zero `sorry`** and axioms $\subseteq \{\text{propext}, \text{Quot.sound}\}$, and kills **4/4** seeded semantic mutants (both by two-phase `lake build` failure and by formal Lean refutation proofs `¬ Spec(mutant)`).
- **Verus side-by-side prototype (`verus-slice/rule_decision_verus.rs`) verifies in `0.82s`** (`21 verified, 0 errors`, kills seeded mutant), making Verus a strong complementary candidate for Phase 1b effectful/stateful Rust modules while Lean 4 remains the cleanest proof-kernel substrate for Phase 1a.

---

## 1. Live Charon + Aeneas Empirical Probe

Tested toolchains:
- **Lean 4 / Lake**: `v4.36.0` / Lake `5.0.0` (matches `AeneasVerif/aeneas` upstream `lean-toolchain`)
- **Aeneas + Charon**: `nightly-2026.11.21-2e3d448` (requires Rust `nightly-2026-09-17` with `rustc-dev`, `llvm-tools`, `rust-src`, `miri`)
- **Verus**: `0.2026.11.21.2c79db6` (requires Rust `1.100.0`)

### Four Recorded Extraction Passes

| Pass | Target | Key Flags / Setup | Wall Time | Result | Generated Lean | Axioms / Friction |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Pass 0** | Unmodified `capsem-core` | Stock `.cargo/config.toml` | `1.2s` | **Failed** | — | Collided with `build.rustc-workspace-wrapper` (`build_system/scripts/build/rustc-workspace-wrapper.sh`) and missing `miri` component. |
| **Pass 0b** | Unmodified `capsem-core` | Wrapper disabled + `miri` installed | `54.3s` (cold deps) | **Failed** | — | `-D warnings` failed on unrelated `crates/capsem-core/src/container/publish.rs:576` (`AtomicU64::fetch_update` deprecated in `nightly-2026-09-17`). Fixed via `RUSTFLAGS="--cap-lints=allow"`. |
| **Pass 1** | Unmodified `capsem-core` (`rule_decision`) | `--preset aeneas --start-from capsem_core::security_engine::rule_decision` | `31.8s` Charon + `0.62s` Aeneas | **11/13 ok, 2 errors** | `928` lines (partial) | `CompiledSecurityRule` has private field `compiled_condition: CompiledCondition` in `capsem-config`, so Charon marked it opaque; Aeneas failed (`Interp.ml:686`) projecting `rule.action` at `rule_decision.rs:59` & `:85`. |
| **Pass 2** | Unmodified `capsem-core` (`rule_decision`) | Pass 1 + `--include CompiledSecurityRule/SecurityRuleAction/SecurityRuleEvaluation` + 16 `--opaque` payload types | `3.68s` Charon + `0.67s` Aeneas | **13/13 ok, 0 errors** | `880` lines | **Zero errors**, but `23` external axioms (`String::clone`, `Option::clone`, `From<&str>`, opaque payload structs) pulled in by `SecurityEvent` and forensic `String` fields. |
| **Pass 3** | Unmodified `capsem-core` (`rule_decision` + `with_ask_resolution` + `apply_plugin_decision_to_emission_labelled`) | Pass 2 + 2 extra `--start-from` targets | `3.72s` Charon + `0.82s` Aeneas | **20/21 ok, 9 errors (4 unique)** | partial | `with_ask_resolution` (`mod.rs:572,588`) passes function items (`Option::map(SecurityEventId::as_str)`, `Option::map(str::to_string)`) generating higher-ranked `for<'_0_1> FnOnce` impls, which Aeneas rejects (`Translate.ml:390: Unimplemented`). |
| **Pass 4** | Extracted pure Rust slice (`rust-slice/src/lib.rs`) | `--preset aeneas --opaque core::fmt --exclude 'core::fmt::_'` + 10 `--start-from` items | `0.09s` Charon + `0.76s` Aeneas | **14/14 ok, 0 errors** | `450` lines | **0 errors, 0 axioms**! Pure functional Lean 4 in the Aeneas `Result` monad. |

### Shared `mathlib4` + `Aeneas` Cache & Compiled Aeneas Proofs (`aeneas-lean/`)
`AeneasVerif/aeneas`'s `backends/lean/lakefile.lean` requires **`mathlib4` `@ "v4.36.0"`** (`preferReleaseBuild := true`). Consequently:
- Directly compiling Aeneas-generated `.lean` files requires unpacking `mathlib4` (`7.3 GB`) + `Aeneas` (`436 MB`) `.olean` archives (`53.59s` one-time unpack from `~/.cache/mathlib/` `458 MB` `.ltar` store).
- `scripts/ensure-aeneas-cache.sh` provisions **one shared** `v4.36.0` `mathlib4` + `Aeneas` cache on disk (`~/.cache/fv-tools/aeneas/backends/lean/.lake`, `7.8 GB` once) and symlinks `aeneas-lean/.lake/{aeneas-lean-backend,packages}` so each worktree adds only `~4 MB` and compiles `RuleDecisionCore.lean` + `AeneasRuleDecision/{Spec,Proofs,Audit}.lean` (`theorem1_escalate_only_lattice`, `theorem2_default_deny_network_boundary`, `mutant_M1_violates_aeneas_monotonicity`) in `<10s` cold / `<2s` warm (`0` `sorry`, axioms `⊆ {propext, Classical.choice, Quot.sound}`).
- Keeping the root `RuleDecision/*.lean` suite in **zero-dependency pure Lean 4** preserves `<2s` offline `--lean-only` builds on machines without Aeneas/Mathlib, while `./scripts/check.sh --all` enforces deterministic bundled `charon v0.1.322` PATH precedence, byte-for-byte freshness of `RuleDecisionCore.lean` against `rust-slice/src/lib.rs`, and full Lean kernel compilation of the Aeneas proofs.

---

## 2. Spec vs. Proof LoC & Timing Metrics

| Artifact | Lines (total) | Build / Check Time | Kernel / Solver | Axioms / Assumptions |
| :--- | ---: | ---: | :--- | :--- |
| Live Rust target: `rule_decision.rs` (+ coupled decision methods in `mod.rs`, `event_type.rs`, `security_rule_profile.rs`) | `98` (`~220` w/ coupled types) | — | `rustc` | — |
| Lean 4 model + top-level specs (`RuleDecision/Spec.lean`) | `504` (incl. all 21 `RuntimeSecurityEventType` variants + docstrings + 3 `Spec_*` propositions) | `0.66s` | Lean 4.36.0 kernel | None (`0` `opaque`, `0` custom `axiom`) |
| Lean 4 proofs (`RuleDecision/Proofs.lean`) | `389` | `0.34s` | Lean 4.36.0 kernel | `theorem1`, `theorem2`: `[propext]`; `theorem3`: `[propext, Quot.sound]` (not even `Classical.choice`) |
| Lean 4 formal mutant refutations (`RuleDecision/Mutants.lean`) | `118` | `0.24s` | Lean 4.36.0 kernel | `M1`, `M3`, `M4`: **0 axioms**; `M2`: `[propext]` |
| Lean 4 axiom & witness audit (`RuleDecision/Audit.lean`) | `72` | `0.18s` | Lean 4.36.0 kernel | Verifies all 9 theorems + 4 `rfl` non-vacuity witnesses |
| Extracted pure Rust slice (`rust-slice/src/lib.rs`) | `404` (incl. unit tests) | `0.17s` `cargo test` + `0.85s` Charon/Aeneas | `rustc` + Charon + Aeneas | `0` Aeneas axioms (`450` generated Lean lines) |
| Verus prototype (`verus-slice/rule_decision_verus.rs`) | `337` | `0.82s` | Verus + Z3 | `21 verified, 0 errors`, `0` `assume`/`external_body` |

**Spec-to-proof ratio**: In Lean 4, the 3 top-level theorems plus all auxiliary lattice/pipeline lemmas took **389 lines of proof** for **504 lines of model+spec** (`~0.77:1` proof-to-spec ratio, `~1.8:1` proof-to-coupled-Rust ratio) — dramatically below the classical ~20:1 manual systems-verification cost because finite-enum lattice and boundary logic discharges cleanly via `cases`/`decide`/`simp` and structural list induction.

---

## 3. Anti-Vacuity & Mutation Kill Results

Exact command run (`./scripts/check.sh --all`):

```text
=== [1/4] Lean 4 build (zero sorry) ===
Build completed successfully (12 jobs).
=== [2/4] Source hygiene check (no sorry / admit / opaque / custom axiom) ===
OK: zero sorry/admit/opaque/custom axioms in Spec.lean, Proofs.lean, Mutants.lean
=== [3/4] Mechanical #print axioms audit ===
'Capsem.RuleDecision.theorem1_escalate_only_lattice' depends on axioms: [propext]
'Capsem.RuleDecision.theorem2_default_deny_network_boundary' depends on axioms: [propext]
'Capsem.RuleDecision.theorem3_ask_resolution_integrity' depends on axioms: [propext, Quot.sound]
'Capsem.RuleDecision.selected_enforcement_rule_is_enforcing' depends on axioms: [propext]
'Capsem.RuleDecision.security_enforcement_decision_ask_id_none' depends on axioms: [propext]
'Capsem.RuleDecision.Mutants.mutant_M1_violates_monotonicity' does not depend on any axioms
'Capsem.RuleDecision.Mutants.mutant_M2_violates_default_deny_network' depends on axioms: [propext]
'Capsem.RuleDecision.Mutants.mutant_M3_violates_stale_ask_non_downgrade' does not depend on any axioms
'Capsem.RuleDecision.Mutants.mutant_M4_violates_ask_resolution_integrity' does not depend on any axioms
OK: 9 theorems audited; axioms subset of ['Quot.sound', 'propext']
=== [4/4] Seeded semantic mutant re-injection gate (4 mutants must FAIL lake build) ===
KILLED [M1_allow_downgrades_block]: Spec compiled cleanly; Proofs failed as expected
KILLED [M2_network_connect_default_allow]: Spec compiled cleanly; Proofs failed as expected
KILLED [M3_stale_ask_id_downgrades_block]: Spec compiled cleanly; Proofs failed as expected
KILLED [M4_pending_ask_resolves_allow]: Spec compiled cleanly; Proofs failed as expected
OK: 4/4 seeded semantic mutants killed by Lean 4 proof gate
```

| Mutant ID | Injected 1-Line Semantic Bug | Build Gate (`Spec` ok, `Proofs` fail) | Formal Refutation (`Mutants.lean`) | Verus Gate |
| :--- | :--- | :--- | :--- | :--- |
| **M1** | `SecurityDecisionKind.merge` returns `requested` unconditionally (`Allow` downgrades `Block`) | **KILLED** (`Proofs.lean` fails) | **PROVED FALSE** (`0` axioms) | **KILLED** (`20 verified, 1 errors`) |
| **M2** | `requestedBoundaryDecision` omits `NetworkConnect` under `rule = none` (default-allow) | **KILLED** (`Proofs.lean` fails) | **PROVED FALSE** (`[propext]`) | — |
| **M3** | `withAskResolution` omits `action == Ask` check, allowing stale `ask_id` on escalated `Block` to resolve to `Allow` | **KILLED** (`Proofs.lean` fails) | **PROVED FALSE** (`0` axioms) | — |
| **M4** | `withAskResolution` resolves `SecurityAskStatus.pending` to `Allow` | **KILLED** (`Proofs.lean` fails) | **PROVED FALSE** (`0` axioms) | — |

---

## 4. Tooling Comparison: Pure Lean 4 vs. Aeneas+Lean 4 vs. Verus vs. Kani

| Dimension | Pure Lean 4 Model (`RuleDecision/`) | Aeneas + Lean 4 (`rust-slice/` / `capsem-core`) | Verus (`verus-slice/`) | Kani (CBMC) |
| :--- | :--- | :--- | :--- | :--- |
| **Trusted Computing Base** | Tiny Lean 4 kernel (+ optional independent `nanoda` replay); manual Rust-to-Lean correspondence unless checked differentially | Tiny Lean 4 kernel + Charon/Aeneas translator (mechanical Rust extraction) | Rustc + Verus MIR encoder + Z3 SMT solver | CBMC bounded model checker + SAT/SMT |
| **Build / Check Latency** | **`1.45s`** cold (zero deps) | `0.85s` extraction (`rust-slice`) / `4.35s` (`capsem-core`), plus `mathlib4` cache for Lean compilation | **`0.82s`** cold | Seconds for bounded domains; unwind limits on collections |
| **Anti-Gaming / Auditability** | Strongest: `#print axioms`, `Spec.lean`/`Proofs.lean` split, ready for isolated Comparator gate | Strongest once compiled against Lean kernel, though `String`/`format!` pull opaque axioms if not factored out | Medium: must audit against `assume`, `external_body`, `admit`, and trigger loops | Good for panic/wire-format fuzz harnesses (`capsem-core/fuzz` DNS `round_trip`) |
| **Unbounded Quantifiers & Inductive Traces** | Native (`List SecurityDecisionKind` arbitrary plugin traces) | Native (`List`/`Vec` induction over `Result` monad) | Native via `spec fn` + SMT, though mut-ref postconditions (`old`/`final`) and `String`/`Vec` need `vstd` idioms | Bounded only (`#[kani::unwind(N)]`) |
| **Best Fit in Capsem Roadmap** | Fast Week-1 spec auditing & human-owned theorem repository | **Phase 1a** pure kernel (`rule_decision`, `security_rule_profile`, `resolver`, `condition`, `rule_emission`, `host_state`) once pure decision types are factored out | **Phase 1b** effectful/stateful Rust boundaries (`ContainedDir`, `credential_broker`, `virtio_fs`) | Lifting `capsem-core/fuzz` DNS targets (`parse_query`, `build_nxdomain`, `round_trip`) |

---

## 5. Concrete Rust Refactoring Suggestions for `google/capsem`

Four small, low-risk refactors in `capsem-core` would tighten invariants and make automated Charon + Aeneas CI extraction frictionless:

1. **Eliminate the stale `ask_id` state on `Block` escalation (`rule_decision.rs:44` & `mod.rs:152`)** —
   Today, `apply_event_decision_to_enforcement` (`rule_decision.rs:44`) sets `enforcement.action = SecurityEnforcementAction::Block` without clearing `enforcement.ask_id`, and `apply_plugin_decision_to_emission_labelled` (`mod.rs:152`) does the same after `emit_rule_rows` (`rule_emission.rs:167`) has already attached `enforcement.ask_id = Some(ask_id)`. We proved in `theorem3_ask_resolution_integrity` that `with_ask_resolution` currently blocks exploitation because it checks `action == Ask` before `ask_id` (`mod.rs:567`), but Mutant **M3** demonstrates that removing or reordering that single guard immediately turns the stale `ask_id` into a `Block -> Allow` downgrade bypass.
   - *Minimal fix*: set `enforcement.ask_id = None` on `Block` escalation in both `apply_event_decision_to_enforcement` and `apply_plugin_decision_to_emission_labelled`.
   - *Stronger fix (make invalid states unrepresentable)*: carry `ask_id` inside the enum variant `SecurityEnforcementAction::Ask { ask_id: Option<SecurityEventId> }` so a `Block` or `Allow` decision cannot hold an `ask_id` by construction.
2. **Factor pure decision types/transitions away from forensic `String`/`format!` wrappers** —
   Separating the pure algebraic core (`SecurityDecisionKind`, `SecurityDecisionState`, `SecurityEnforcementAction`, typed `SecurityActionError`, and the 6 `rule_decision.rs` functions operating on a thin `RuleDecisionInput` / `EventDecisionView`) into a zero-dependency sub-module or crate drops Aeneas extraction from `880` lines + `23` external axioms + `16` `--opaque` flags down to `450` lines with **0 axioms** and `<1s` runtime.
3. **Replace function-item `.map(...)` closures with explicit `match` in Aeneas-verified functions** —
   In `SecurityEnforcementDecision::with_ask_resolution` (`mod.rs:572,588`), `self.ask_id.as_ref().map(SecurityEventId::as_str)` and `reason.map(str::to_string)` generate higher-ranked `for<'_> FnOnce` trait impls that currently trigger Aeneas `Unimplemented` (`Translate.ml:390`). Writing explicit `match` arms (as in `rust-slice/src/lib.rs`) compiles identically in `rustc` and translates cleanly with zero Aeneas errors.
4. **Add a Charon CI profile note for `.cargo/config.toml` & lints** —
   Because `capsem`'s `.cargo/config.toml` sets `build.rustc-workspace-wrapper` and workspace lints deny `deprecated`, any CI job invoking `charon cargo` directly on `capsem-core` should run against the extracted pure crate (avoiding the workspace wrapper altogether) or override `rustc-workspace-wrapper` and pass `--cap-lints=allow` for Charon's pinned nightly toolchain.
