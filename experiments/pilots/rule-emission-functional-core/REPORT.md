# Rule Emission Functional Core (`plan_rule_rows` + Thin Boundary Shell)

This pilot models, proves, and grounds Capsem's synchronous functional-core refactoring of `crates/capsem-core/src/security_engine/rule_emission.rs` and `emit_security_boundary_with_plugins` (`security_engine/mod.rs`), demonstrating zero-dependency `#[cfg_attr(verus_keep_ghost, ...)]` Verus contracts, Kani bounded model checking, and live `proptest!` differential grounding with **zero** `Cargo.toml` / `Cargo.lock` dependency changes in Capsem.

## 1. Functional-Core / Imperative-Shell Decomposition

Before this refactoring, `emit_rule_rows` (async) and `emit_rule_rows_blocking` (blocking) duplicated their synchronous validation, rule evaluation, decision-state tracking, and `Vec<WriteOp>` construction bodies, while `emit_security_boundary_with_plugins` interleaved synchronous plugin/rule evaluation between two `DbWriter` `.await`s.

The functional-core separation introduces:

- **`plan_rule_rows` (`rule_emission.rs`)**: Pure synchronous planner shared by both `emit_rule_rows` and `emit_rule_rows_blocking`, executing the split stage contract `validate_network -> Preprocess -> rules.evaluate -> rule detections + decision state -> Postprocess -> Logging -> row planning -> plugin escalation` and returning `(SecurityRuleEmission, Vec<WriteOp>)` without touching `DbWriter`.
- **`should_emit_pending_ask` & `merge_post_rule_plugin_decision` (`rule_emission.rs`)**: Pure `const fn` decision seams enforcing:
  1. Pending `SecurityAskEvent` rows and `ask_id` exist iff `RuleRowDecision::Enforced`, the rule requested `Ask`, and final escalation kept `Ask` (closing orphaned pending asks on `Rule = Ask` + `Plugin = Block` and avoiding misattributed rule asks on `Rule = Allow` + `Plugin = Ask`).
  2. Post-rule plugin escalation cannot downgrade a blocking rule's reason or `pre_decision`.
- **Hoisted `emit_security_boundary_with_plugins` (`mod.rs`)**: Pre-assigns the primary `SecurityEventId` and plans `(emission, writes)` synchronously via `plan_matching_security_rules_with_registry` before entering the thin async `DbWriter` admission shell, preserving fail-closed `Ok(None)` semantics when primary admission is refused.

## 2. Verification Results (`./pilots/rule-emission-functional-core/scripts/check.sh`)

All 6 stages pass end-to-end with **0 skipped tests** and a **0-LoC Verus TCB** (`0` `assume`, `0` `admit`, `0` `external_body`, `0` `unsafe`):

| Stage | Check | Measured Result |
| :---: | :--- | :--- |
| **1/6** | Plain `cargo test` + `cargo clippy --all-targets -- -D warnings` on `rule-emission-contracts` | **`2/2` passed** (`0` ignored), `0` warnings, `0` Cargo deps |
| **2/6** | Mechanical TCB & manifest audit (`scripts/audit_tcb.py`) | **`0`-LoC Verus TCB** across `475` LoC (`lib.rs`) + `163` LoC (`kani-harnesses`, `4` bounded-domain `kani::assume`) |
| **3/6** | Verus `0.2026.11.21` SMT (`--no-cheating`) + 5 semantic mutants | **`18 verified, 0 errors`** (`4.24s`); **`5/5` mutants killed** |
| **4/6** | Kani `0.68.0` bounded model checking + 5 semantic mutants | **`2/2` harnesses PASS** (`3/3` + `4/4` `kani::cover!` `SATISFIED`); **`5/5` mutants killed** |
| **5/6** | Live `proptest!` differential grounding vs. unmodified Capsem `upstream-main` | **`1/1` (`256` randomized cases)** passed (`0` discrepancies, `0` skipped) |
| **6/6** | Patched Capsem (`01-zero-dep-verus-rule-emission.patch`) + Citadel + live `cargo verus focus` | **`0`-line `Cargo.toml`/`Cargo.lock` diff**; **`92/92`** `security_engine::tests::` + **`5/5`** `rule_emission::tests::` + **`27/27`** Citadel tests (`0` skipped); live **`cargo verus focus -- --no-cheating` on `capsem-core`: `4 verified, 0 errors`** |

## 3. Seeded Semantic Mutants Killed (5/5 Verus, 5/5 Kani)

| Mutant | Violation Tested | Verus | Kani |
| :--- | :--- | :---: | :---: |
| `mutant_allow_post_downgrade` | Post-rule plugin `Allow` overwrites `pre_decision` | Killed | Killed |
| `mutant_emit_ask_on_block_override` | Emits pending `Ask` row even when plugin escalates `Ask -> Block` | Killed | Killed |
| `mutant_emit_ask_on_as_arrived` | Emits pending `Ask` row on observational `RuleRowDecision::AsArrived` | Killed | Killed |
| `mutant_post_before_rules` | Contaminates `rule_row_previous_decision` with postprocess state | Killed | Killed |
| `mutant_supplemental_on_primary_fail` | Emits supplemental `WriteOp` rows after primary admission failure | Killed | Killed |
