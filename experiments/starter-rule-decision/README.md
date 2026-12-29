# Capsem `rule_decision.rs` Verification Starter Scaffold

Self-contained Week-1 formal verification starter repository for Capsem's core
security-rule decision module
(`crates/capsem-core/src/security_engine/rule_decision.rs`, 98 LoC) and its
tightly coupled decision types in `google/capsem`.

Built to be pushed directly as a standalone shared repository with zero
external Lake dependencies: stock Lean 4 (`v4.36.0`) builds, checks all
theorems, audits axioms, and runs a 4-mutant anti-vacuity gate in under 10
seconds.

## Quickstart

### Prerequisites
- **Core Lean 4 gate (`--lean-only`)**: Lean 4 `v4.36.0` (`elan` / `lake` / `lean`) and `python3`.
- **Optional Rust / Aeneas / Verus checks (`--all`)**:
  - `cargo` / `rustc` for `rust-slice/` unit tests
  - `charon` + `aeneas` (`AeneasVerif/aeneas`) for Rust-to-Lean extraction check on `rust-slice/`
  - `verus` (`verus-lang/verus`) for the side-by-side Verus comparison prototype

### Run the verification gate
```bash
# Core Lean 4 build + source hygiene + #print axioms audit + 4 seeded mutant kills
# (automatically runs Rust / Charon+Aeneas / Verus checks if installed on PATH)
./scripts/check.sh

# Lean 4 gate only (no Rust/Aeneas/Verus required)
./scripts/check.sh --lean-only

# Require every toolchain (Lean 4 + Cargo + Charon/Aeneas + Verus)
./scripts/check.sh --all
```

## Repository Layout

| Path | Role |
| :--- | :--- |
| `lean-toolchain` | Pinned Lean toolchain (`leanprover/lean4:v4.36.0`, matching Aeneas's upstream pin) |
| `lakefile.toml` | Zero-dependency Lake project definition |
| `RuleDecision/Spec.lean` | Human-auditable pure Lean 4 model of `rule_decision.rs` + sibling decision core and top-level theorem statements (`Spec_* : Prop`) |
| `RuleDecision/Proofs.lean` | Complete proofs of all top-level theorems and auxiliary lemmas (zero `sorry`, zero custom axioms) |
| `RuleDecision/Mutants.lean` | Formal semantic refutation proofs (`¬ Spec(mutant)`) for 4 seeded bugs, proving no proof script can validate any mutant |
| `RuleDecision/Audit.lean` | Executable non-vacuity witnesses (`rfl`) and mechanical `#print axioms` audit |
| `rust-slice/` | Standalone pure safe-Rust mirror (`rule_decision_core`, zero external crates) for Charon/Aeneas extraction and unit tests |
| `aeneas-lean/` | Compiled Aeneas Lean 4 package (`RuleDecisionCore.lean` + `AeneasRuleDecision/{Spec,Proofs,Audit}.lean`) proving Theorems 1 & 2 directly over Aeneas-extracted `Result` functions using a single shared `v4.36.0` `mathlib4` + `Aeneas` cache |
| `scripts/ensure-aeneas-cache.sh` | Disk-guarded, `flock`-synchronized helper symlinking `aeneas-lean/.lake/{aeneas-lean-backend,packages}` to one shared `v4.36.0` `mathlib4` + `Aeneas` cache (`~4 MB` per worktree instead of `7.8 GB`) |
| `verus-slice/rule_decision_verus.rs` | Side-by-side Verus formalization of the same 3 invariants (plus `--cfg mutant_allow_downgrades` kill test) |
| `scripts/check.sh` | Reproducible verification, `charon v0.1.322` PATH-pinned Aeneas extraction + compilation, axiom-audit, and two-phase mutation-testing gate |
| `FEASIBILITY.md` | Week-1 empirical feasibility readout: Charon/Aeneas probe on live `capsem-core`, LoC breakdown, mutant results, Verus/Kani comparison, and concrete Rust refactoring recommendations |

## Source Correspondence (`google/capsem`)

Every type and function in `RuleDecision/Spec.lean` mirrors the live Rust implementation:

| Capsem Source | Modeled Symbols |
| :--- | :--- |
| `crates/capsem-core/src/security_engine/rule_decision.rs` | `requested_decision_for_rule`, `decision_stage_for_rule`, `selected_enforcement_rule`, `apply_event_decision_to_enforcement`, `requested_boundary_decision`, `security_enforcement_decision` |
| `crates/capsem-core/src/security_engine/mod.rs` | `SecurityDecisionKind::{rank, merge}`, `SecurityDecisionState::request`, `SecurityEnforcementAction`, `SecurityEnforcementDecision::{allow, is_allowed, with_ask_resolution}`, `apply_plugin_decision_to_emission_labelled`, `SecurityEvent::request_decision`, boundary pipeline (`evaluate_security_boundary_with_registry`) |
| `crates/capsem-core/src/security_engine/event_type.rs` | `RuntimeSecurityEventType` (all 21 variants) |
| `crates/capsem-config/src/security_rule_profile.rs` | `SecurityRuleAction` (6 variants), `CompiledSecurityRule` decision view, `SecurityRuleEvaluation::enforcement_rules` |
| `crates/capsem-logger/src/events.rs` | `SecurityDecisionStage` (5 variants), `SecurityAskStatus` (`Pending`, `Approved`, `Denied`) |

## Top-Level Verified Theorems

All top-level specifications live in `RuleDecision/Spec.lean` and are discharged in `RuleDecision/Proofs.lean`:

1. **`theorem1_escalate_only_lattice` (`Spec_EscalateOnlyLattice`)** —
   `SecurityDecisionKind::merge`, `SecurityDecisionState::request` (plus arbitrary
   finite request traces `requestMany`), `apply_event_decision_to_enforcement`, and
   `apply_plugin_decision_to_emission_labelled` are all monotone over
   `Allow < Ask < Block`. Neither rules nor plugins can ever downgrade `Block` to
   `Ask`/`Allow` or `Ask` to `Allow`.
2. **`theorem2_default_deny_network_boundary` (`Spec_DefaultDenyNetworkBoundary`)** —
   When `rule == None`, `requested_boundary_decision` returns `Block` **if and
   only if** `kind` is `NetworkConnect` or `NetworkProbe`. For those two network
   admission boundaries, `security_enforcement_decision` returns
   `SecurityEnforcementAction::Block` (`is_allowed == false`, `ask_id == None`)
   and escalates `event.decision.effective` to `Block`; this default-deny verdict
   survives arbitrary pre- and post-rule plugin requests across the boundary
   pipeline.
3. **`theorem3_ask_resolution_integrity` (`Spec_AskResolutionIntegrity`)** —
   `with_ask_resolution` succeeds **if and only if** `action == Ask`,
   `ask_id` matches, and `status != Pending` (`Approved -> Allow`,
   `Denied -> Block`). Explicitly models and proves defense-in-depth for the live
   `rule_decision.rs:44` / `mod.rs:152` subtlety: although escalating an `Ask`
   decision to `Block` preserves any previously attached `ask_id`,
   `with_ask_resolution` still rejects every resolution attempt (including
   `Approved` with the matching stale `ask_id`).

## Anti-Vacuity & Mutation Testing

To guard against vacuous specifications or gamed proofs, `./scripts/check.sh`
enforces three independent mechanical checks:

1. **Source hygiene**: rejects `sorry`, `admit`, `opaque`, or custom `axiom`
   declarations in `Spec.lean`, `Proofs.lean`, and `Mutants.lean`.
2. **Kernel axiom audit (`RuleDecision/Audit.lean`)**: runs `#print axioms` on
   all top-level theorems and mutant refutations and fails if any axiom outside
   `{propext, Quot.sound}` appears (not even `Classical.choice` is used).
3. **Two-phase mutation gate + formal refutation**:
   - Four seeded semantic bugs (`M1` allow-downgrades-block, `M2` network-connect
     default-allow, `M3` stale `ask_id` downgrades escalated `Block`, `M4`
     `Pending` ask resolves to `Allow`) are patched into temporary copies of
     `Spec.lean`. Each mutant must **compile cleanly as `RuleDecision.Spec`**
     (proving it is not a stillborn syntax error) and **fail `lake build
     RuleDecision.Proofs`**.
   - In addition, `RuleDecision/Mutants.lean` proves `¬ Spec(mutant)` directly in
     Lean for all four mutants, certifying mathematically that no proof script
     could validate them.

## Next Targets (Phase 1a Roadmap)

See `FEASIBILITY.md` for detailed Week-1 findings and refactoring recommendations
before scaling the same workflow to:
- `crates/capsem-config/src/security_rule_profile.rs` + `resolver.rs` (Corp priority-band dominance `-1000..-10` over User `10..1000` and Default `1001`)
- `crates/capsem-config/src/condition.rs` (CEL-to-DNF compilation soundness over bounded 1,024-clause DNF)
- `crates/capsem-core/src/security_engine/rule_emission.rs` (enforced-vs-recorded ledger consistency)
- `crates/capsem-core/src/hypervisor/host_state.rs` (`HostState` vsock message gating)
