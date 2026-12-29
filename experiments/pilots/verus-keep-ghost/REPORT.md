# Zero-Dependency Verus Contracts (`#[cfg_attr(verus_keep_ghost, ...)]`) on Capsem

This pilot demonstrates how plain Rust crates in [Capsem](https://github.com/google/capsem) (`capsem-core` and `capsem-config`) can carry inline Verus formal specifications and shared runtime/spec (`dual_spec`) predicates with **zero `vstd` / `verus_builtin` dependencies in `Cargo.toml` and zero `Cargo.lock` changes** during normal builds, while enforcing an explicit `--no-cheating` `external_body` allowlist backed by `proptest!` contract tests.

## 1. Motivation & Side-by-Side Comparison

Traditional Verus projects wrap code inside `verus! { ... }` blocks and depend permanently on `vstd`, `verus_builtin`, and `verus_builtin_macros` in `Cargo.toml` — or else copy logic into a separate shadow slice (`starter-rule-decision/verus-slice/rule_decision_verus.rs`) that drifts from production code.

Using `#[cfg_attr(verus_keep_ghost, ...)]` eliminates both drawbacks:

| Dimension | Shadow `verus! { ... }` Slice (`starter-rule-decision/verus-slice`) | Zero-Dep `verus_keep_ghost` Prototype (`pilots/verus-keep-ghost`) |
| :--- | :--- | :--- |
| **`Cargo.toml` `[dependencies]`** | Requires `vstd` / `verus_builtin` (or cannot compile with `cargo`) | **Zero Verus crates** (`[dependencies]` completely untouched) |
| **`Cargo.lock` impact** | Adds Verus toolchain crates | **0 lines changed** (passes Capsem's `test_cargo_lock_is_deliberate.py`) |
| **Normal `cargo test` / `clippy`** | Cannot build as standard Rust without `vstd` | **100% vanilla Rust** (`rustc 1.97.1`, `clippy -- -D warnings` clean) |
| **Inline production verification** | Hand-transcribed copy (`rule_decision_verus.rs`) | Verified **in place** on live `capsem-config` (`condition.rs`) and `capsem-core` (`rule_decision.rs`) |
| **Shared runtime & spec predicates** | Duplicated spec vs. exec definitions | Single definition via `#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]` |
| **Trusted seams (`external_body`)** | Ad-hoc comments | Mechanical `verus --no-verify --no-cheating` + `allowlist.toml` + bound `proptest!` harnesses |
| **Drift risk** | High (manual shadow sync) | Zero for inline annotations; differential `proptest!` for extracted kernels |

## 2. Exact Zero-Dependency Boundary (Measured Empirically)

Testing against Verus `0.2026.11.21.2c79db6` (`rustc 1.100.0`) and Capsem's pinned `rustc 1.97.1` established the exact boundary of zero-dependency Verus in Cargo workspaces:

| Invocation Mode | `Cargo.toml` `[dependencies]` | `Cargo.lock` Diff | Required Verification-Time Flags / Setup | Scope Verified |
| :--- | :---: | :---: | :--- | :--- |
| **Plain `cargo build` / `test` / `clippy`** | None | 0 lines | Only `#![allow(unexpected_cfgs)]` in annotated modules | Normal production builds; ghost code completely erased |
| **Standalone `verus --crate-type=lib`** | None | 0 lines | `RUSTC_BOOTSTRAP=1` + `-Z crate-attr=feature(proc_macro_hygiene)` (only needed when annotating `while`/`for` loops with `verus_spec(invariant ...)`) | Pure/self-contained crates (`crates/capsem-policy-contracts`: `41 verified, 0 errors` in `1.28s` warm) |
| **`cargo verus focus` on multi-dep Capsem crates** | None | 0 lines | 1. Transient 2-line metadata-only opt-in `[package.metadata.verus]\nverify = true` per target crate in the CI worktree (zero `[dependencies]`, zero `Cargo.lock` diff).<br>2. Extern-inject Verus's bundled `libvstd.rlib`, `libverus_builtin.rlib`, `libverus_builtin_macros.so`, and `vstd.vir` via `-- --extern ... --import ... --no-cheating`.<br>3. Pass `-A deprecated` on `capsem-core` because Verus pins `rustc 1.100.0` (which deprecates `AtomicU64::fetch_update` used in `container/publish.rs:650` while Capsem denies all warnings on `1.97.1`). | Live production `capsem-config` (`condition.rs`: `4 verified, 0 errors` in `6.72s`) and `capsem-core` (`rule_decision.rs`: `5 verified, 0 errors` in `53.66s`) |

**Key nuances documented honestly:**
1. **`cargo-verus` does not auto-inject `vstd`:** Unlike standalone `verus`, `cargo verus focus` / `cargo verus verify` expects `vstd` to be linked explicitly. Passing `-- --extern vstd=... --extern verus_builtin=... --extern verus_builtin_macros=... -L dependency=... --import vstd=...` supplies Verus's prebuilt libraries without adding a single dependency to `Cargo.toml` or `Cargo.lock`.
2. **Per-crate verification opt-in:** In `cargo verus focus`, forwarded args after `--` default to `--fwd-verus-args-to roots`. Enabling `[package.metadata.verus] verify = true` on one target crate at a time keeps dependencies compiled as plain Rust (and avoids propagating `--cfg verus_keep_ghost` into workspace dependencies that did not receive `--extern vstd`).
3. **Loop invariants on stable Rust:** Attaching `#[cfg_attr(verus_keep_ghost, verus_spec(invariant ...))]` directly to a `while` loop requires `-Z crate-attr=feature(proc_macro_hygiene)` (with `RUSTC_BOOTSTRAP=1`) *at verification time only*; normal `rustc 1.97.1` drops the attribute completely without needing any `#![feature(...)]` attribute in source files.
4. **Cross-crate and debt-ratchet types (`external_type_specification`):** In `capsem-core`, `SecurityRuleAction` lives in `capsem-config` and `SecurityDecisionKind`/`SecurityEnforcementAction` live in `security_engine/mod.rs` (which sits at Capsem's 1,834-line Citadel ratchet ceiling). Declaring `#[verifier::external_type_specification]` wrappers inside `#[cfg(verus_keep_ghost)] verus! { ... }` in `rule_decision.rs` lets Verus verify `rule_decision.rs` in place under `--no-cheating` with **zero edits** to `security_engine/mod.rs` or `capsem-config/src/types.rs`.
5. **`--verify-only-module` vs. `--no-cheating`:** Verus rejects combining `--verify-only-module` with `--no-cheating`. Because Verus is external-by-default for unannotated functions, running `--no-cheating` on the whole crate verifies all annotated items while checking that zero unallowlisted `external_body`/`assume`/`admit` constructs exist anywhere in the crate.

## 3. Architecture & Artifact Inventory

```text
pilots/verus-keep-ghost/
├── allowlist.toml                                      # Explicit TCB allowlist -> bound proptest! functions
├── crates/capsem-policy-contracts/                     # Zero-dependency plain Rust crate (0 deps in Cargo.toml)
│   ├── Cargo.toml
│   └── src/
│       ├── lib.rs                                      # #![allow(unexpected_cfgs)] + reviewer primer
│       ├── rule_decision.rs                            # Escalate-only lattice, boundary default-deny, ask resolution, parse_decision_kind_str (external_body)
│       └── condition_kernel.rs                         # 2-valued CEL collapse, complexity budget, loop-invariant clause/DNF/scanner, looks_like_pii_seam (external_body)
├── rust-grounding/                                     # proptest! contract suite + buggy-seam witnesses + live Capsem differential tests
│   ├── Cargo.toml
│   └── tests/contract_grounding.rs
├── patches/
│   └── 01-zero-dep-verus-contracts-prototype.patch     # Live zero-dep patch for capsem-config & capsem-core (0 Cargo.toml / 0 Cargo.lock diff)
└── scripts/
    ├── audit_allowlist.py                              # Verus --no-verify --no-cheating allowlist + zero-dep + proptest binding gate
    └── check.sh                                        # End-to-end 6-stage reproducible gate (0 skipped tests)
```

## 4. Explicit TCB Allowlist & `proptest!` Pairing

Every function Verus cannot prove (`external_body`) is treated as a high-risk trust assumption and mechanically gated by `scripts/audit_allowlist.py`:

| Allowlisted `external_body` Seam | Reason | Bound `proptest!` Harness | Negative Witness |
| :--- | :--- | :--- | :--- |
| `parse_decision_kind_str` (`rule_decision.rs`) | `str::trim` and `str::eq_ignore_ascii_case` lack `vstd` specs | `proptest_parse_decision_kind_contract` (`320` cases, reusing `dual_spec` `escalation_postcondition`) | `buggy_parse_decision_kind_fails_contract_check` |
| `looks_like_pii_seam` (`condition_kernel.rs`) | Production `looks_like_pii` uses `regex::Regex` + `str::contains('@')` | `proptest_looks_like_pii_contract` (`320` cases, cross-checked against live `capsem_config::CompiledCondition` `"http.body.contains_pii()"`) | `buggy_looks_like_pii_fails_contract_check` |

`audit_allowlist.py` runs `verus --crate-type=lib --no-verify --no-cheating` and fails closed on:
- Any Verus dependency in `Cargo.toml` or `Cargo.lock`.
- Any unallowlisted `external_body`, `assume_specification`, or `axiom` (exit `2`).
- Any `assume(...)` or `admit(...)` anywhere in the crate (exit `2`).
- Any stale entry in `allowlist.toml` no longer present in code (exit `3`).
- Any allowlisted item missing a live `proptest!` function that invokes it.

## 5. Reproducible Verification Results (`./scripts/check.sh`)

Run from the repository root (with sibling `../capsem` or `$CAPSEM_REPO`):

```bash
./pilots/verus-keep-ghost/scripts/check.sh
```

Verified results (`0` skipped tests across all 6 stages):

| Stage | Check | Result |
| :---: | :--- | :--- |
| **1/6** | Zero-dep plain `cargo test` + `cargo clippy --all-targets -- -D warnings` on `capsem-policy-contracts` | **`9/9` passed** (`0` ignored), `0` clippy warnings, `0` Verus deps |
| **2/6** | Mechanical `--no-cheating` TCB allowlist audit + 2 negative bypass tests | **`2/2` allowlisted & bound** (`0` `assume`/`admit`); **`2/2` negative bypasses rejected** (`sneaky_unallowlisted_seam` & `assume(false)`, exit `2`) |
| **3/6** | Full Verus `0.2026.11.21` SMT verification + 6 seeded semantic mutants (`M1`–`M6`) | **`41 verified, 0 errors`** (`1.28s` warm, `74 ms` SMT); **`6/6` mutants killed** (`40 verified, 1 errors`, `postcondition not satisfied`) |
| **4/6** | `proptest!` contract tests on all `external_body` seams + live Capsem differential grounding | **`6/6` passed** (`0` ignored, `1,280` randomized cases + `2/2` buggy-seam negative witnesses) |
| **5/6** | Detached `upstream-main` (`c1018eacb`) Capsem patch (`01-zero-dep-verus-contracts-prototype.patch`) | **`0`-line `Cargo.toml`/`Cargo.lock` diff**; **`13/13`** `capsem-config` + **`86/86`** `capsem-core` tests (`0` ignored); `clippy -- -D warnings` green; **`27/27`** Citadel guards (`test_cargo_lock_is_deliberate.py`, `test_shape_boundaries.py`, `0` skipped) |
| **6/6** | Live `cargo verus focus -- --no-cheating` directly on patched production Capsem crates | **`capsem-config`**: `4 verified, 0 errors` (`6.72s`); **`capsem-core`**: `5 verified, 0 errors` (`53.66s`); **`0`-line `Cargo.lock` diff** |
