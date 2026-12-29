# Track 4 Empirical Readout: Lightweight Alternatives Shootout (`Z3 SMT`, `Pure Lean 4 + proptest!`, `Flux`, `Velvet`, `Creusot`) & 7-Way Synthesis

*Prepared 2026-11-26 ET against `google/capsem` (`HEAD = e4ff44402aed`, `upstream-main = c1018eacbcfb`), alongside Track 2's Aeneas baseline ([`../aeneas-stress-test/REPORT.md`](../aeneas-stress-test/REPORT.md)) and the Week-1 starter pilot ([`../../starter-rule-decision/`](../../starter-rule-decision/)).*

---

## 1. Executive Summary

To avoid tunnel-vision on Aeneas vs. Verus, we empirically tested four lightweight / emerging alternatives against real Capsem code and live GitHub metadata:

1. **Direct `Z3 4.16.0` (`QF_S`) catches Live Bug `B1` in `11.45 ms`, proves current `condition.rs` cannot express the fix without `!has(f)`, and verifies the repaired Sigma encoding (`UNSAT`) in `10.64 ms`:**
   - Modeling Capsem's missing-field-is-false atom semantics (`crates/capsem-config/src/condition.rs:233-280`) and Sigma negation (`sigma.rs:103-114, 200-219`), `z3_cel_sigma_b1.py` automatically synthesizes minimal fail-open counterexamples both for a minimal rule (`guard: {tcp.port: "443"}`, `selection: {http.method: "GET"}` $\to$ `p_http_method = false`) and for Capsem's own regression rule (`security_rule_profile/tests.rs:58`, where all 6 existing unit tests supplied `Some` values for every field).
   - Z3 proves (`unsat`, `10.14 ms`) that **no** monotone positive combination of existing `condition.rs` atoms can match when `f` is `None`, confirming `B1` requires extending `condition.rs` with `!has(f)` (or general `!`) and compiling Sigma negation to `(!has(f) || f != v)` — after which Z3 proves equivalence (`unsat`, `10.61–10.64 ms`).
   - For Yale Track 2 (`RT4`), incremental `QF_S` shadow checks across `N = 10 / 20 / 50` rules take **`78.5 ms` / `175.9 ms` / `952.0 ms`** (`7.85–19.04 ms/rule`), policy subsumption takes **`9.84–10.32 ms`**, and minimal UNSAT core extraction (`(get-unsat-core)`) takes **`11.81–11.96 ms`**.

2. **Pure Lean 4 + Differential `proptest!` Bridge (`1C`) validates `20,000` live `capsem-core` traces (`30,000` Lean oracle queries) in `5.66s` with `0` `mathlib4` dependencies (`1.05s` cold build):**
   - Unlike Aeneas on `capsem-config` (where Track 2 measured `29/89 = 32.6%` clean functions and `0/3` Bug `B1` functions extracted) or decoupled hand-transcribed Rust slices, our [`rust-bridge/`](rust-bridge/) links **unmodified live `capsem_core::security_engine`** (`evaluate_security_boundary`, `SecurityDecisionKind::merge`, `SecurityDecisionState::request`, `SecurityEnforcementDecision::with_ask_resolution`) and streams requests over a persistent pipe to a native Lean 4 binary (`lean-oracle`, importing [`RuleDecision/Spec.lean`](../../starter-rule-decision/RuleDecision/Spec.lean)).
   - Result: **`10,000`** boundary evaluations across all 21 `RuntimeSecurityEventType` variants + builtin `Preprocess`/`Postprocess` plugins (`3,526 ms`) and **`10,000`** decision-state / ask-resolution traces (`2,131 ms`) passed with **0 discrepancies**, while catching **`5/5`** seeded semantic mutants. End-to-end `./scripts/check.sh` runs in **`8.61s`**.

3. **Live `gh api` Ecosystem Audit of `Flux`, `Velvet`, and `Creusot` — none beats plain stable Rust newtypes + Z3/Verus/Lean on Capsem today:**
   - **`flux-rs/flux`** (`946` ★, pushed `2026-11-25`): active and expressive (`i32{v: -1000 <= v && v <= -10}`), **but** pins `nightly-2026-11-23` + `rustc-dev` + Haskell `liquid-fixpoint` + `z3 >= 4.15` (built from source via `cargo xtask install`), clashing with Capsem's stable `rust-toolchain.toml` (`1.97.1`). Plain Rust sealed newtypes (`CorpPriority`, `UserPriority`) enforce the exact priority boundary at zero toolchain cost across only `10` refs / `3` files.
   - **`verse-lab/velvet`** (`144` ★, pushed `2026-11-24`): Dafny-style imperative verifier *inside Lean 4* (`v4.35.0`, 1 minor behind `v4.36.0`) with `#derive_tester_for` (`Plausible`), **not** a Rust verifier — useful only if authoring new verified monadic prototypes in Lean, not verifying `capsem-core`.
   - **`creusot-rs/creusot`** (`1,984` ★, pushed `2026-11-26`, `v0.15.0`): mature Rust-to-Why3/Coma verifier, **but** pins `nightly-2026-10-26` + `rustc-dev` + Why3 + external SMT provers, occupying the same deductive-Rust niche as Verus (`0.80s` already installed and working) with heavier toolchain friction.

---

## 2. Task 1 — Direct Z3 `4.16.0` (`QF_S`) on `condition.rs` + `sigma.rs` (`B1`) & Standard 3-Valued CEL Comparison

### 2.1 Semantic Model: Capsem `condition.rs` vs. Standard 3-Valued CEL (`cel_lean`/`celsat`) vs. Sigma

Comparing against standard 3-valued CEL semantics highlights **why** Live Bug `B1` arises in Capsem:

| Dimension | Standard 3-Valued CEL (`cel_lean` / `celsat` model) | Capsem `condition.rs:233-280` + `sigma.rs:103-114, 200-219` |
| :--- | :--- | :--- |
| **Missing-field / error logic** | 3-valued outcome `Out = {.t, .f, .e}` (`Values.lean:45`). `selectValue` on missing field returns `.err`; `celNot`, `celAnd`, `celOr` propagate `.e` (`!(.e) = .e`, `true && .e = .e`, `false && .e = .f`, `true \|\| .e = .t`). | **Collapses `None` to `Ok(false)` at every atom leaf.** For `Comparison { operator: Eq \| NotEq }`, `subject.get_policy_field(field)` returning `None` yields `Ok(false)` for **both** `==` and `!=` (`condition.rs:267-278`). |
| **Unary negation (`!`)** | Explicit `E.not` (`celNot`) + `@not_strictly_false` (`nsf`). | **No unary `!` operator exists** (`ConditionAtom` has only `has()`, `.matches()`, `.contains()`, `.endsWith()`, `.startsWith()`, `.contains_pii()`, `==`, `!=`). |
| **Solver architecture** | `celsat`: CDCL SAT + difference logic/LIA/string theory + CEGAR concretization (`cel-go` oracle); `cel_lean`: symbolic tree lowering + certified SMT queries (`Implies`, `Overlaps`, `Equivalent`). | `z3_cel_sigma_b1.py`: direct SMT-LIB2 `QF_S` over `(p_field : Bool, v_field : String)` with exact `str.contains` / `str.prefixof` / `str.suffixof`, zero custom parser bugs. |

Because `sigma.rs` compiles `not selection` by rewriting `f == "v"` to `f != "v"` (`sigma.rs:208-219`), a missing optional field (`p_f = false`) evaluates **both** `selection` and `not selection` to `false`!

### 2.2 Measured Z3 `4.16.0` Witness, Impossibility, Repair & Track 2 (`RT4`) Benchmarks

Executed via [`scripts/z3_cel_sigma_b1.py`](scripts/z3_cel_sigma_b1.py) using `~/.cache/fv-tools/verus/verus-x86-linux/z3` (`Z3 version 4.16.0 - 64 bit`):

| Query / Benchmark | Z3 Result | Measured Latency | Synthesized Witness / Output |
| :--- | :---: | ---: | :--- |
| **Minimal `B1` rule** (`guard: tcp.port=443`, `sel: http.method=GET`, `guard and not sel`) | **`sat`** | **`11.45 ms`** | `p_tcp_port = true`, `v_tcp_port = "443"`, `p_http_method = false` (Sigma = `true`, Buggy CEL = `false`) |
| **Live `security_rule_profile/tests.rs:58` rule** (`sel: {http.host: approved.example, http.method: [GET, POST]}`) | **`sat`** | **`12.62 ms`** | `p_tcp_port = true`, `v_tcp_port = "443"`, `p_http_host = false`, `p_http_method = false` *(missed by `tests.rs:58-78`, which only tested `Some` fields)* |
| **Monotone impossibility in current `condition.rs`** (can any positive combination of current atoms fire when `p_http_method = false`?) | **`unsat`** | **`10.14 ms`** | Proves `B1` **cannot** be fixed in `sigma.rs` alone; `condition.rs` must add `!has(f)` (or unary `!`) |
| **Repaired minimal rule** (`(!has(f) \|\| f != v)`) | **`unsat`** | **`10.64 ms`** | 0 counterexamples across all partial string maps `Option<String>` |
| **Repaired `tests.rs:58` rule** (`(!has(f) \|\| (f != v1 && ...))`) | **`unsat`** | **`10.61 ms`** | 0 counterexamples across all partial string maps `Option<String>` |
| **Yale Track 2 (`RT4`): All-rules shadow check (`N = 10`)** | `10` `push`/`pop` checks | **`78.52 ms`** (`7.85 ms/rule`) | Detected shadowed dead rules `[7, 8]` |
| **Yale Track 2 (`RT4`): All-rules shadow check (`N = 20`)** | `20` `push`/`pop` checks | **`175.90 ms`** (`8.80 ms/rule`) | Detected shadowed dead rules `[7, 8, 12, 13, 17, 18]` |
| **Yale Track 2 (`RT4`): All-rules shadow check (`N = 50`)** | `50` `push`/`pop` checks | **`952.02 ms`** (`19.04 ms/rule`) | Detected 22 shadowed dead rules |
| **Yale Track 2 (`RT4`): Subsumption (`user => corp`)** | **`unsat`** | **`9.84–10.32 ms`** | Universal implication verified across `QF_S` strings |
| **Yale Track 2 (`RT4`): Minimal UNSAT Core (`get-unsat-core`)** | **`unsat`** | **`11.81–11.96 ms`** | Localized minimal conflict core `(rule_0_block rule_2_allow)` |

---

## 3. Task 2 — Pure Lean 4 + Differential `proptest!` Conformance Bridge (`1C`)

### 3.1 Architecture & Live `capsem-core` Coverage

In Track 2 ([`../aeneas-stress-test/REPORT.md`](../aeneas-stress-test/REPORT.md)), unmodified Aeneas extraction succeeded on `29/89` (`32.6%`) of `capsem-config` functions and failed on `3/3` Bug `B1` functions. Option **`1C`** tests how much real assurance a **zero-dependency Pure Lean 4 specification** paired with a **live Rust `proptest!` differential bridge** delivers without `mathlib4` or MIR extraction:

- **Lean 4 Oracle ([`lean-oracle/`](lean-oracle/)):** Pins `leanprover/lean4:v4.36.0`, depends directly via Lake path on [`../../starter-rule-decision/`](../../starter-rule-decision/) (`RuleDecision.Spec` — **zero `mathlib4`**, **zero duplication**), and compiles [`Oracle/Main.lean`](lean-oracle/Oracle/Main.lean) into a native `lean_oracle` executable serving line-delimited `EVAL_BOUNDARY`, `EVAL_ASK_RES`, and `EVAL_MERGE_SEQ` queries over `stdin`/`stdout`.
- **Rust Differential Bridge ([`rust-bridge/tests/lean_differential.rs`](rust-bridge/tests/lean_differential.rs)):** Links **live `capsem-core` + `capsem-config` + `capsem-logger`** (unmodified `HEAD = e4ff44402aed`) and drives `proptest!` (`PROPTEST_CASES=10000`) across two full-coverage generators plus a 5-mutant kill suite:
  1. **`evaluate_security_boundary` (`10,000` traces):** Uniformly samples all **21** `RuntimeSecurityEventType` variants (constructing valid `NetworkSecurityEvent`s for all 6 `Network*` types), `0..=6` compiled `SecurityRule`s across all 6 `SecurityRuleAction` variants, random priorities `10..=1000`, `enabled` flags, `Preprocess` (`dummy_pre_eicar` + `"EICAR"` payload) and `Postprocess` (`dummy_post_allow`) builtin plugins across all 5 `SecurityPluginMode`s, asserting exact equality on all 7 outputs: `(action, is_allowed, rule_id, rule_name, reason, ask_id, decision.effective)`.
  2. **`SecurityDecisionState::request` / `SecurityDecisionKind::merge` / `SecurityEnforcementDecision::with_ask_resolution` (`10,000` traces):** Tests random request sequences (`0..=8`) and ask-resolution edge cases (`Allow`/`Ask`/`Block`, matching vs. mismatching 12-hex `ask_id`, `Pending`/`Approved`/`Denied`, `Option<String>` reason).
  3. **Seeded mutant detection (`5/5` caught):** Verifies the differential oracle immediately catches `M1` (`merge(Block, Allow) -> Allow`), `M2` (`NetworkConnect` default-allow), `M3` (stale `ask_id` on `Block` resolves `Allow`), `M4` (`Pending` ask resolves `Allow`), and `M5` (`Preprocess` rule steals enforcement).

### 3.2 Measured Build & Runtime Timings

| Metric | Measured Result | Notes |
| :--- | ---: | :--- |
| **`lean_oracle` cold `lake build`** | **`1.05 s`** (`0.15 s` warm) | Zero `mathlib4` cache required (`~2 MB` `.lake` vs. `7.8 GB` for Aeneas+Mathlib) |
| **`rust-bridge` incremental compile** | **`1.28 s`** | Links live `capsem-core`, `capsem-config`, `capsem-logger`, `proptest 1` |
| **`10,000` boundary + `10,000` state/ask `proptest!` traces** | **`5.66 s`** (`3,526 ms` + `2,131 ms`) | **`30,000` live Lean 4 oracle queries** over persistent pipe (`~0.19 ms/query` incl. Rust `SecurityRuleSet` compile + `evaluate_security_boundary`) |
| **Seeded semantic mutants caught** | **`5 / 5`** | `differential_bridge_catches_all_5_seeded_mutants` (`ok`) |
| **Total `./scripts/check.sh` runtime (offline audit)** | **`8.61 s`** | Z3 B1 + RT4 benchmarks + Lean oracle + 20k differential cases + 5 mutants + audit check |

### 3.3 Honest Assurance Verdict on `1C`

- **What `1C` catches that decoupled Aeneas/Pure Lean slices miss:** It executes **real `capsem-core` production code** (`SecurityRuleSet::compile_profile`, `evaluate_security_boundary`, `SecurityActionRegistry::with_builtin_actions`, `NetworkSecurityEvent::validate`) directly against the theorem-checked Lean 4 spec, catching integration drift (e.g., `DummyPostAllowPlugin` emitting an `Allow` decision alongside `plugin_mode_decision`) without waiting on Charon/Aeneas extraction.
- **Where `1C` stops:**
  1. **Tested, not proved:** `20,000` traces provide high confidence on finite-state glue, not universal quantification over unbounded Rust MIR or subtle edge cases outside the generator distribution (like missing-field `B1` if the generator never omits a field!).
  2. **Visibility boundary (`pub(super)`):** `rule_decision.rs`'s 6 internal helpers are `pub(super)`, so an external crate tests them via `pub fn evaluate_security_boundary` + `pub` `SecurityDecisionState`/`SecurityEnforcementDecision` methods. Exercising internal-only paths (such as `apply_event_decision_to_enforcement` on an `Ask` decision that already carries a live `ask_id`) requires an in-crate `#[cfg(test)]` harness or `ApprovalBroker` integration.

---

## 4. Task 3 — Live Feasibility Audit: `Flux`, `Velvet`, and `Creusot`

### 4.1 Live `gh api` Repository & Toolchain Matrix (Fetched 2026-11-26)

Verified via `scripts/audit_ecosystem_repos.py` (saved in [`ecosystem_audit.json`](ecosystem_audit.json)):

| Tool / Repo | Live `gh api` Stats (`2026-11-26`) | Latest `HEAD` Commit & Date | Latest Tags | Pinned Toolchain | External Runtime / Solver Dependencies |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`flux-rs/flux`** | **`946` ★**, `50` forks, `170` open issues, active | `af01cac4766d` (`2026-11-25`, *"Toolchain upgrade to nightly-2026-11-23 (#1925)"*) | `wick-eval-base` | **`nightly-2026-11-23`** (`rust-src`, `rustc-dev`, `llvm-tools`) | Build from source (`cargo xtask install`), Haskell **`liquid-fixpoint`**, **`z3 >= 4.15`**, `[dependencies] flux-rs` git crate |
| **`verse-lab/velvet`** | **`144` ★**, `14` forks, `10` open issues, active | `ce0dc5c4082d` (`2026-11-24`, *"Allow ghost reads in a while loop's decreasing measure (#33)"*) | `v4.35.0`, `v2.0` | **`leanprover/lean4:v4.35.0`** | Lean 4 `elan` + `plausible` (`0` Rust support — imperative monadic DSL *inside Lean*) |
| **`creusot-rs/creusot`** | **`1,984` ★**, `112` forks, `104` open issues, active | `8763e2a9d5c6` (`2026-11-26`, *"Fix expand,mir,coma scripts (#2401)"*) | `v0.15.0`, `v0.14.0`, `v0.13.0` | **`nightly-2026-10-26`** (`rustc-dev`, `llvm-tools`) | `cargo-creusot` + **Why3 / Coma** + Alt-Ergo / Z3 / CVC5 + `creusot-std` |

*Capsem baseline (`capsem/rust-toolchain.toml`): stable **`1.97.1`** with `aarch64-unknown-linux-musl` & `x86_64-unknown-linux-musl` targets (`minimal` profile); Lean stack: **`v4.36.0`**.*

### 4.2 Concrete Capsem Fit Evaluation (`CorpPriority`, `CompiledCondition`, vs. Rust Newtypes)

1. **Flux (`i32{v: -1000 <= v && v <= -10}` & `clauses.len() <= 1024`) vs. Plain Rust Newtypes:**
   - **What Flux gives:** Refinement types directly on raw `i32` (`#[flux_rs::sig(fn(CorpPriority{v: -1000 <= v && v <= -10}))]`) and `Vec` length invariants (`Vec<ConditionClause>{v: v <= 1024}`) checked statically by `liquid-fixpoint` + Z3 without runtime checks after construction.
   - **Why Flux loses on Capsem today:**
     - **Toolchain & build tax:** Capsem ships on stable `1.97.1` (`musl` cross-targets) and enforces strict workspace lints + `Cargo.lock` Citadel audits (`tests/citadel/test_cargo_lock_is_deliberate.py`). Adding `flux-rs` as a git dependency + `[package.metadata.flux]` + source-built `flux-driver` pinned to rolling `nightly-2026-11-23` + Haskell `liquid-fixpoint` breaks Cargo lock hygiene and forces every contributor/CI runner to maintain a third compiler sysroot alongside `1.97.1` and Verus.
     - **Plain Rust newtypes already cover `CorpPriority` (`10` refs / `3` files):** Wrapping `struct CorpPriority(i32);` and `struct UserPriority(i32);` with private inner fields and `TryFrom<i32>` constructors (`[-1000, -10]` and `[10, 1000]`) makes priority-band confusion and out-of-range construction **unrepresentable on stock stable `rustc 1.97.1`** with zero new dependencies.
     - **Verdict:** **Defer / Skip Flux.** Only revisit if Capsem ever needs verified bounds across dozens of unencapsulated slice/index arithmetic routines where `Verus` is too annotation-heavy and nightly `rustc-dev` tracking becomes acceptable.
2. **Velvet (`verse-lab/velvet`):**
   - `Velvet` embeds Dafny-style `method` / `requires` / `ensures` / `#derive_tester_for` programs in Lean `StateT`/`ExceptT` monads (`leanprover/lean4:v4.35.0`). It **does not ingest Rust** (`0` Rust MIR/AST frontend).
   - **Verdict:** **Not applicable to `capsem-core` / `capsem-config` Rust verification.** Worth watching only if Yale Track 2 authors new reference workflow interpreters inside Lean 4 (though even then, keeping Capsem on Lean `v4.36.0` avoids a `v4.35.0` downgrade).
3. **Creusot (`creusot-rs/creusot`):**
   - High star count (`1,984`) and very active (`v0.15.0`, pushed today), strong for safe-Rust `&mut` prophecy reasoning via Why3/Coma.
   - **Verdict:** **Redundant behind Verus + Kani.** `verus 0.2026.11.21` + `z3 4.16.0` (`0.80s` verification on `rule_decision_verus.rs`, `21 verified`) and `kani-verifier 0.68.0` already handle deductive Rust verification without pulling in Why3 + `nightly-2026-10-26` + Alt-Ergo.

---

## 5. Task 4 — 7-Way Verification Synthesis Matrix & Architecture Recommendation

| Method | Primary Strength on Capsem | Measured Cost / Latency | Live Bug / Mutant Kills Observed | Main Blind Spot / Toolchain Tax | Recommended Role |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1. Rust Types + Citadel (`1E`)** | Compile-time unrepresentability (`Ask { ask_id }`, sealed `CorpPriority`/`UserPriority`, `ContainedDir`) + AST/policy guards on **stable `1.97.1`**. | `0s` proof tax; `10` refs/`3` files for priority bands (Track 1). | Eliminates priority-band mixing and `Block`+`ask_id` states by construction. | Cannot prove relational semantics (`B1` CEL DNF, `B2` multi-member gzip, `B3` percent-codec roundtrip, lattice monotonicity). | **Mandatory Tier 0 Foundation** (zero-proof-tax hardening first). |
| **2. Flux Refinement Types** | Liquid integer/length refinements (`i32{-1000..=-10}`, `len <= 1024`) directly in Rust attrs. | Not installed; requires building `flux-driver` + Haskell `liquid-fixpoint` + `z3 >= 4.15`. | *(Conceptual: catches `CorpPriority` / `MAX_COMPILED_CLAUSES` range errors)* | Pins rolling nightly (`nightly-2026-11-23`) + `rustc-dev` + `flux-rs` git dep in `Cargo.toml`. | **Skip for now** — sealed newtypes cover `CorpPriority` on stable Rust without nightly/Haskell CI friction. |
| **3. Kani (Bounded Model Checking)** | Runs directly on unmodified Cargo crates; lifts `capsem-core/fuzz` harnesses (`dns_parser.rs`) & panic/bounds checks. | `kani-verifier 0.68.0` (benchmarked in Track 3). | Uncovers panics/bounds/bit-level edge cases within unwind depth. | Bounded loop unwind (`#[kani::unwind]`); cannot verify unbounded strings/maps or async runtime. | **Tier 3 Parser / Codec Gate** (DNS, framing, decompression byte bounds). |
| **4. Direct Z3 / SMT (`QF_S`)** | Instant semantic bug finding (`B1`), policy subsumption, dead-rule detection, & Yale Track 2 `#SAT`/MUC conflict localization. | **`10–13 ms`** (`B1`); **`7.8–19.0 ms/rule`** (shadowing up to 50 rules); **`11.8 ms`** MUC. | **Exposes Live Bug `B1` (`sat`)** on both minimal & `tests.rs:58` rules + proves fix **`unsat`** + impossibility in current `condition.rs`. | Verifies an SMT encoding rather than Rust MIR unless paired with extraction or differential tests. | **Mandatory Tier 1 Policy & CEL Engine** (`sigma.rs`/`condition.rs` + Yale Track 2 `RT4`). |
| **5. Pure Lean 4 + `proptest!` (`1C`)** | Zero `mathlib4`, **`1.05s`** cold oracle build, tiny Lean kernel, tests **live unmodified `capsem-core`** directly. | **`5.66s`** for **`20,000` traces** (`30,000` Lean oracle queries); **`8.61s`** total gate. | **`5/5` seeded mutants** caught + `0/20,000` mismatches on live `evaluate_security_boundary` + `with_ask_resolution`. | Rust-to-Lean link is tested (`10k` traces), not proved; `pub(super)` helpers require public boundary or in-crate test hook. | **Tier 2 Conformance & Glue Bridge** (validates live `capsem-core` against human-audited Lean specs). |
| **6. Verus** | Sub-second SMT-backed verification directly on Rust code (`&mut`, ghost linear `OwnedFd` tokens, stateful brokers). | **`0.80s`** (`21 verified`, `starter-rule-decision`); `verus 0.2026.11.21` + `Z3 4.16.0`. | Kills `mutant_allow_downgrades` (`starter-rule-decision`); suited for `B3`/`B4` (Track 3). | Larger TCB (`rustc` + Verus MIR + Z3); trigger/spec annotations inside Rust source (`verus!{}`). | **Tier 3 Core & Escape Anchor** (`ContainedDir`/`virtio_fs` `B4`, `credential_broker` `B3`). |
| **7. Aeneas + Lean 4 (`1A`)** | Mechanical Rust-to-Lean extraction checked by Lean's tiny kernel; strong anti-gaming auditability. | **`9.34s` cold / `1.23s` warm** (`7.8 GB` shared cache / `11 MB` delta); **`32.6%` (`29/89`)** on `capsem-config`. | Proved `RuleDecisionCore` Theorems 1–2 + killed `M1`; **`0/3` Bug `B1` fns extracted**. | Fails on loop `?`/early-returns (`24` fns), `str::Pattern`, iterators, `&serde_json::Value`, `LazyLock`, workspace wrappers. | **Scoped Tier 2 Kernel Extractor** (use *only* on clean algebraic/numeric kernels like `rule_decision_core` & priority algebra; **never** on string/YAML parsers). |

### Concrete Architecture Recommendation

Adopt a **4-layer Barbell Verification Stack** where each tool owns only what it does best:
1. **Rust Types + Citadel first** for structural invariants (`CorpPriority`/`UserPriority` newtypes, `Ask { ask_id }`, `ContainedDir` FD handles).
2. **Direct Z3 (`QF_S`) + `#SAT`/MUC** for the `capsem-config` CEL/Sigma policy layer (`B1` fix verification + Yale Track 2 `RT4`), rather than fighting Aeneas's `19%` parser extraction rate on `condition.rs`/`sigma.rs`.
3. **Pure Lean 4 + `proptest!` (`1C`) + scoped Aeneas** for `security_engine` decision/priority algebras: prove the kernel theorems in Lean 4 (with compiled Aeneas on the zero-axiom pure Rust core where clean), and bind the full live `capsem-core` boundary via `10,000+` `proptest!` differential traces (`5.66s`).
4. **Verus + Kani** for `capsem-core` stateful/FD/codec boundaries (`virtio_fs` `B4`, `credential_broker` `B3`, DNS parser fuzz lift).

---

## 6. Reproducing All Results

```bash
# With Z3 4.16.0, Lean v4.36.0, Rust, and sibling ../capsem (or CAPSEM_ROOT set):
cd probes/alternatives-shootout
./scripts/check.sh            # Uses checked-in live-verified ecosystem_audit.json (8.61s)
./scripts/check.sh --live-gh  # Also refreshes ecosystem_audit.json via `gh api`
```
