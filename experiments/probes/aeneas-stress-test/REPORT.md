# Track 2 Empirical Readout: Compiled Aeneas + Shared `mathlib4` Cache & Unmodified `capsem-config` Stress Test

*Prepared 2026-11-26 ET (Track 2 — No-Cheating Aeneas Stress Test on an x86\_64 Linux runner).*

---

## 1. Executive Summary

1. **Uncompiled-Aeneas trust gap closed on `starter-rule-decision/`:**
   - **Deterministic `charon` version pin:** Fixed [`starter-rule-decision/scripts/check.sh`](../../starter-rule-decision/scripts/check.sh) so Aeneas's bundled `charon v0.1.322` (`9e193f03`) always takes precedence over standalone `charon v0.1.323` (`ab5b6d60`), verified live under a hostile `PATH` placing `~/.cache/fv-tools/charon` first.
   - **Zero-duplication shared `v4.36.0` `mathlib4` + `Aeneas` cache:** Provisioned a single shared Lake cache at `~/.cache/fv-tools/aeneas/backends/lean/.lake` (`7.8 GB` total on disk, unpacked in **`53.59s`** from the existing `458 MB` / `9,117`-file `~/.cache/mathlib/` `.ltar` store with **zero network `.ltar` downloads**). [`scripts/ensure-aeneas-cache.sh`](../../starter-rule-decision/scripts/ensure-aeneas-cache.sh) symlinks `.lake/{aeneas-lean-backend,packages}` per worktree so each isolated workspace adds **`11 MB`** instead of `7.8 GB` (a **`709×` per-worktree disk reduction**).
   - **Compiled `RuleDecisionCore.lean` + mechanized proofs (`0` `sorry`):** Compiled the unmodified `450`-line Aeneas output (`0` generated axioms, mechanically diff-checked on every `./scripts/check.sh --all` run) and proved **`theorem1_escalate_only_lattice`**, **`theorem2_default_deny_network_boundary`**, and **`mutant_M1_violates_aeneas_monotonicity`** directly over `rule_decision_core`'s `Aeneas.Std.Result` monadic functions in [`aeneas-lean/`](../../starter-rule-decision/aeneas-lean/) (`9.34s` cold per-worktree build, **`1.23s`** warm incremental build, **`20.87s`** full `./scripts/check.sh --all` across pure Lean + 4 mutants + Cargo + compiled Aeneas + Verus; audited `#print axioms` $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$).

2. **Aeneas hits a sharp, structural wall on unmodified `capsem-config` (`1,844` LoC, `89` functions):**
   - **Whole-crate & module-level extraction (`0 / 3` modules):** Running `charon cargo --preset aeneas` on the full `capsem-config` crate gets **`SIGKILL`ed (OOM) at `120.67s`**; stock `.cargo/config.toml` `rustc-workspace-wrapper` breaks `charon-driver` in `0.30s`; and `--start-from` on any of the three unmodified modules (`condition.rs`, `sigma.rs`, `security_rule_profile.rs`) aborts with **`aeneas_rc = 2` (`0` Lean lines emitted)** — even with 16 external and stdlib modules (`regex`, `serde`, `serde_json`, `serde_saphyr`, `toml`, `BTreeMap`, `LazyLock`, `core::fmt`, `core::str`, `core::iter`) marked `--opaque`.
   - **Exhaustive 89-function census (`29 / 89 = 32.6%` clean `OK` by count, but only `261 / 1,354 = 19.3%` by function-body LoC):**
     - `condition.rs` (`631` file LoC, `531` fn LoC, `26` fns): **`5 / 26` (`19.2%`) `OK`** (**`37 / 531 = 7.0%`** fn LoC, `0` zero-axiom), `9` `PARTIAL_RC1` (`223` fn LoC), `12` `ABORT_RC2` (`271` fn LoC).
     - `security_rule_profile/sigma.rs` (`273` file LoC, `206` fn LoC, `10` fns, Live Bug `B1`): **`2 / 10` (`20.0%`) `OK`** (**`11 / 206 = 5.3%`** fn LoC, `0` zero-axiom), `5` `PARTIAL_RC1` (`105` fn LoC), `3` `ABORT_RC2` (`90` fn LoC).
     - `security_rule_profile.rs` (`940` file LoC, `617` fn LoC, `53` fns): **`22 / 53` (`41.5%`) `OK`** (**`213 / 617 = 34.5%`** fn LoC; `12` with **`0` external axioms** = `85` fn LoC / `6.3%` overall), `5` `PARTIAL_RC1` (`73` fn LoC), `26` `ABORT_RC2` (`331` fn LoC).
   - **Why `--opaque` flags cannot rescue unmodified parser/collection code:** Failing functions account for **`60 / 89` (`67.4%`)** of functions and **`1,093 / 1,354` (`80.7%`)** of function-body LoC (`23` direct-only = `452` LoC, `13` direct+transitive = `399` LoC, `24` purely transitive = `242` LoC). Nearly all break on **idiomatic safe Rust control-flow and stdlib trait/signature patterns** rather than third-party crates: by exclusive primary blocker, loop `?`/early `return` leads (`20` fns, `451` fn LoC), followed by outer-loop `break`/`continue` (`9` fns, `142` LoC), `str::Pattern`/`&str[a..b]` (`7` fns, `107` LoC), iterator adapter chains (`6` fns, `49` LoC), and `bytes[i] as char` `match` (`5` fns, `115` LoC). Across untruncated traces, **100% (`41 / 41`) of `ABORT_RC2` hard crashes** stem from just two fatal `SymbolicToPureTypes` `CFailure` exceptions — `core::str::pattern::Pattern` (`23` fatal aborts; `34` fns / `611` LoC hit) and `core::iter::traits::iterator::Iterator` (`18` fatal aborts; `18` fns / `325` LoC hit) — neither of which `--opaque` can hide because opaque items still require type/trait signature translation. **All 3 functions involved in Live Bug `B1` fail unmodified Aeneas extraction.**

---

## 2. Shared `mathlib4` + `Aeneas` Cache Measurements

Measured live on an x86\_64 Linux runner (`/dev/root` `969G` total, `86.2 GiB -> 78.8 GiB` free):

| Metric / Tradeoff | Pure Lean 4 (`RuleDecision/`) | Shared Aeneas + `mathlib4` Cache (`aeneas-lean/`) | Per-Worktree Duplicated `.lake` (Avoided) | Monolithic Bazel / Remote-CAS LTS Toolchain (`v4.33.1`) |
| :--- | :--- | :--- | :--- | :--- |
| **Lean / `mathlib4` Version** | Upstream **`v4.36.0`** | Upstream **`v4.36.0`** (`fc4f59e577fe`) | Upstream `v4.36.0` | Pinned **`v4.33.1`** (3 minor versions behind) |
| **Compressed Cache Store** | `0 B` | **`458 MB`** (`~/.cache/mathlib/`, `9,117` `.ltar` files; `0` network downloads needed) | `458 MB` | Remote CAS store |
| **Unpacked Shared `.lake` Size** | `0 B` | **`7.8 GB`** once (`436 MB` `Aeneas` `.olean`s + `66 MB` archive + `7.3 GB` `mathlib4` & 7 deps) | `7.8 GB × N` (`10` worktrees = `78 GB` $\to$ disk full!) | `0 B` local for CLI builds; IDE still needs unpacked `.lake` |
| **Per-Worktree `.lake` Delta** | `~1.8 MB` | **`11 MB`** (via `ensure-aeneas-cache.sh` symlinks) | `7.8 GB` (`709×` larger) | Hermetic per-file build actions |
| **One-Time Machine Cache Init** | `0s` | **`53.59s`** (`lake exe cache get` local `.ltar` decompress `23.22s` + git checkout) + **`3.44s`** `lake build Aeneas` | `~57s` per worktree | `0s` for Bazel; breaks `lake exe cache get` |
| **Cold Worktree `lake build`** | **`1.44s`** | **`9.34s`** (`3,622` jobs: `RuleDecisionCore` + `Spec` + `Proofs` + `Audit`) | `~66s` | Seconds remotely, **but** no OCaml `aeneas` binary |
| **Warm Incremental `lake build`** | **`0.4s`** | **`1.23s`** (full `check.sh --all`: **`20.87s`**) | `1.23s` | Seconds remotely |
| **End-to-End Rust $\to$ Aeneas CI** | Manual model | **Works end-to-end** (`0.12s` Charon + `0.81s` Aeneas + `9.34s`/`1.23s` Lean) | Works, bloats disk | **Blocked** when OCaml `aeneas` is absent from the LTS mirror |

> **Kernel Axiom Note (`Pure Lean` vs. `Aeneas Lean`):** Pure Lean `theorem1_escalate_only_lattice` uses only `[propext]`, whereas proving the same theorem over Aeneas's `RuleDecisionCore.lean` uses `[propext, Classical.choice, Quot.sound]` because `Aeneas.Std.UScalar` (`0#u8 >= 1#u8` in `SecurityDecisionKind.merge`) imports Mathlib classical decidability/quotient infrastructure. Both use **zero `sorryAx`** and **zero custom/Aeneas axioms**.

---

## 3. Unmodified `capsem-config` Target Inventory & Multi-Pass Matrix

### 3.1 Verified Unmodified Target Files

Tested against live `google/capsem` (`HEAD = e4ff44402aedcda4ca4073617a7fd64d69e69d33`, cross-checked against `upstream-main = c1018eacbcfb1de12aaadb56b1a388d107ef074d`):

| File (`crates/capsem-config/src/...`) | `HEAD` File LoC (`e4ff44402aed`) | `HEAD` Fn LoC | `HEAD` SHA-256 | `upstream-main` File LoC (`c1018eacbcfb`) | Functions (`HEAD` / `upstream-main`) |
| :--- | ---: | ---: | :--- | ---: | ---: |
| `condition.rs` | **`631`** | `531` | `8f55bdf92e5f9dc5...` | `609` (`+22` LoC: `references_field_matching`, `references_any_field`, `ConditionAtom::field`) | **`26` / `23`** |
| `security_rule_profile/sigma.rs` | **`273`** | `206` | `a74a8669807aba01...` | `273` (byte-identical; hosts **Live Bug `B1`**) | **`10` / `10`** |
| `security_rule_profile.rs` | **`940`** | `617` | `68214bb97a2d3669...` | `931` (`+9` LoC: `CompiledSecurityRule::{references_any_field, references_model_response_stage_field}`) | **`53` / `51`** |
| **Total** | **`1,844`** | **`1,354`** | — | `1,813` (`1,328` fn LoC) | **`89` / `84`** |

*Drift note:* `check_complexity` (`condition.rs:L8–14`) is already present in `upstream-main` (`c1018eacbcfb`). The `+31` file LoC (`+26` fn LoC, `5` helper methods marked `†` in §4.4) between `upstream-main` and `HEAD` (`e4ff44402aed`) yields `2 OK` (`references_field_matching`, `ConditionAtom::field`, `16` fn LoC) and `3 PARTIAL_RC1` (`10` fn LoC). On pure `upstream-main` (`84` functions, `1,328` fn LoC), the totals are **`27 / 84` (`32.1%`) `OK`** (`245` fn LoC = `18.4%`; `12` zero-axiom = `85` fn LoC), **`16 / 84` (`19.0%`) `PARTIAL_RC1`** (`391` fn LoC = `29.4%`), and **`41 / 84` (`48.8%`) `ABORT_RC2`** (`692` fn LoC = `52.1%`).

Toolchain versions:
- `charon`: `0.1.322 (9e193f0317dacc822cc864c1798b117c70dcf7df)` (Rust `nightly-2026-09-17`)
- `aeneas`: `nightly-2026.11.21-2e3d448`
- `lean`: `Lean 4.36.0 (commit 611c117bfaf7, Release)`

### 3.2 Multi-Pass Extraction & Compilation Results

Common `--opaque` flag set (`OPAQUE_EXT`):
```text
--opaque core::fmt --opaque alloc::fmt --opaque serde --opaque serde_json
--opaque serde_saphyr --opaque toml --opaque regex --opaque std::sync::lazy_lock
--opaque alloc::collections::btree --opaque capsem_proto
```
Extended stdlib `--opaque` set (`OPAQUE_MAX` = `OPAQUE_EXT` + `--opaque core::str --opaque alloc::str --opaque alloc::string --opaque core::iter --opaque alloc::vec --opaque alloc::slice`).

| Pass | Scope & CLI Flags | Charon (`rc`, Time, `.llbc`) | Aeneas (`rc`, Time) | Errors | Generated Lean | Lean `v4.36.0` `lake build` | Primary Failure / Outcome |
| :--- | :--- | :--- | :--- | ---: | :--- | :--- | :--- |
| **Pass 0** | `condition.rs` w/ stock `.cargo/config.toml` | `rc=101`, **`0.30s`**, `0 B` | — | — | `0` LoC | — | Cargo invokes `charon-driver <rustc-workspace-wrapper.sh> <rustc> -`; `charon-driver` treats `<rustc>` as a second input file (`multiple input filenames provided`). Passing `--config build.rustc-workspace-wrapper="/usr/bin/env"` fails the exact same way because Cargo always nests `RUSTC_WORKSPACE_WRAPPER` inside `RUSTC_WRAPPER`. Requires omitting `rustc-workspace-wrapper` + `RUSTFLAGS="--cap-lints=allow"`. |
| **Pass 1** | Whole `capsem-config` (`--preset aeneas`) | `rc=101`, **`120.67s`**, `0 B` | — | — | `0` LoC | — | `charon-driver` **OOM `SIGKILL` (`signal: 9`)** extracting full crate (`settings_metadata.rs` + transitive `serde`/`toml`/`regex`/`url`/`icu_*` MIR). |
| **Pass 2a** | `condition.rs` raw (`--start-from capsem_config::condition`) | `rc=0`, **`4.16s`**, `6.69 MB` | `rc=2`, **`1.66s`** | `12` | `0` LoC | — | Prepass rejects `parse_clauses`, `parse_string_literal` (loop early returns) & `CompiledCondition::evaluate` (outer-loop `continue`); fatal `CFailure` at `SymbolicToPureTypes.ml:392` on `core::str::pattern::Pattern` + `LazyLock` arrow types. |
| **Pass 2b** | `condition.rs` + `OPAQUE_EXT` + `--exclude core::fmt::_` | `rc=0`, **`2.59s`**, `6.61 MB` | `rc=2`, **`0.77s`** | `1` | `0` LoC | — | **New finding (`--exclude` ICE):** `--exclude core::fmt::_` crashes `PrePasses.ml:166` (`update_array_default`) on `#[derive(Debug)]` (`condition.rs:16`) and `format!` arrays `[core::fmt::rt::Argument; N]`. Use `--opaque core::fmt` *without* `--exclude` on real crates! |
| **Pass 2c / 2d** | `condition.rs` + `OPAQUE_EXT` / `OPAQUE_MAX` (no `--exclude`) | `rc=0`, **`1.72s`–`1.77s`**, `6.6 MB` | `rc=2`, **`1.17s`–`1.26s`** | `13` | `0` LoC | — | Even with `core::str`, `alloc::string`, `core::iter`, `alloc::vec` marked `--opaque`, Aeneas still aborts (`rc=2`) on `condition.rs` loops, `LazyLock` fn pointers, and `str::Pattern` trait impls. |
| **Pass 3a** | `sigma.rs` raw (`--start-from ...::sigma`) | `rc=0`, **`3.92s`**, `24.79 MB` | `rc=2`, **`7.36s`** | `14` | `0` LoC | — | Rejects `sigma_condition_to_security_event_match` & `selection_clauses` loops, `serde_json::Value`, higher-ranked lifetime in `validate_security_event_field`, and crashes at `SymbolicToPureTypes.ml:1005` (`core::iter::Iterator`). |
| **Pass 3c / 3d** | `sigma.rs` + `OPAQUE_EXT` / `OPAQUE_MAX` | `rc=0`, **`2.37s`–`2.42s`**, `24.6 MB` | `rc=2`, **`4.67s`–`4.68s`** | `15` | `0` LoC | — | Same hard abort (`rc=2`, `0` Lean lines). |
| **Pass 4a** | `security_rule_profile.rs` raw | `rc=0`, **`6.28s`**, `88.84 MB` | `rc=2`, **`17.00s`** | `30` | `0` LoC | — | `9` loop-CFG rejections across `validate`/`compile`/`parse_sigma_yaml`/`validate_managed_targets_unique` + `str::Pattern` fatal abort (`SymbolicToPureTypes.ml:392`). |
| **Pass 4c / 4d** | `security_rule_profile.rs` + `OPAQUE_EXT` / `OPAQUE_MAX` | `rc=0`, **`4.68s`–`5.11s`**, `88.5 MB` | `rc=2`, **`16.61s`–`17.69s`** | `31` | `0` LoC | — | Same hard abort (`rc=2`, `0` Lean lines). |
| **Pass 5** | **Pure priority & complexity leaf core** inside unmodified `capsem-config` (`7` `--start-from` targets) | `rc=0`, **`1.11s`**, `0.94 MB` | `rc=0`/`1`, **`0.91s`** | `0` (w/o `--exclude`) | **`446` LoC** (`19`–`20` `def`s, `5`–`6` `axiom`s) | **`rc=0` (`21.16s`, `0` errors)** | **Compiles cleanly in Lean `v4.36.0`!** Extracts `check_complexity`, `CORP_PRIORITY_*`/`USER_PRIORITY_*`, `SecurityRulePriority::{resolve,is_named_default}`, `SecurityRuleSource::default_priority`, `SecurityPluginConfig::active_detection_level`, `validate_priority_for_source`, and `SecurityRule::effective_priority` directly from unmodified `capsem-config`. |

---

## 4. Exhaustive 89-Function Census, LoC Rankings & Concrete Error Taxonomy

Running [`scripts/function_census.py`](scripts/function_census.py) (`--start-from <fn>` with `OPAQUE_MAX` across every function/method in all three files, plus `--analyze` for exact Rust line spans and untruncated error classification) separates module-level cascade aborts from each function's intrinsic translatability.

### 4.1 Per-File Scorecard (Function Count & Function-Body LoC)

Across the `1,844` total file lines, **`1,354` lines (`73.4%`)** belong to the `89` function/method definitions (`start_line..end_line` inclusive) and `490` lines (`26.6%`) are imports, constants, `struct`/`enum` declarations, attributes, comments, and blank lines. Measuring by function-body LoC exposes how strongly clean extraction skews toward tiny getters and `as_str()` matchers:

| File | File LoC | Fn LoC | Total Fns | Clean `OK` (`rc=0`) | `PARTIAL_RC1` (`rc=1`, body dropped) | `ABORT_RC2` (`rc=2`, `0` Lean LoC) | Clean `OK` (`0`-Axiom Subset) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `condition.rs` | `631` | `531` | `26` | **`5`** (`19.2%`) / **`37` LoC (`7.0%`)** | `9` (`34.6%`) / `223` LoC (`42.0%`) | `12` (`46.2%`) / `271` LoC (`51.0%`) | `0` (`0` LoC) |
| `security_rule_profile/sigma.rs` | `273` | `206` | `10` | **`2`** (`20.0%`) / **`11` LoC (`5.3%`)** | `5` (`50.0%`) / `105` LoC (`51.0%`) | `3` (`30.0%`) / `90` LoC (`43.7%`) | `0` (`0` LoC) |
| `security_rule_profile.rs` | `940` | `617` | `53` | **`22`** (`41.5%`) / **`213` LoC (`34.5%`)** | `5` (`9.4%`) / `73` LoC (`11.8%`) | `26` (`49.1%`) / `331` LoC (`53.6%`) | **`12`** (`22.6%`) / **`85` LoC (`13.8%`)** |
| **Combined (`HEAD`)** | **`1,844`** | **`1,354`** | **`89`** | **`29` (`32.6%`) / `261` LoC (`19.3%`)** | **`19` (`21.3%`) / `401` LoC (`29.6%`)** | **`41` (`46.1%`) / `692` LoC (`51.1%`)** | **`12` (`13.5%`) / `85` LoC (`6.3%`)** |

**Direct vs. Transitive Failure Split (`60` failing functions, `1,093` fn LoC = `80.7%` of all function LoC):**
- **Direct-only (`23` fns, `452` fn LoC, `41.4%` of failing LoC):** The function's own body or direct stdlib call hits an unsupported Aeneas feature; no `capsem-config` callee fails.
- **Direct + Transitive (`13` fns, `399` fn LoC, `36.5%` of failing LoC):** The function's own body directly hits one or more unsupported features *and* calls failing callees (stacked blockers — fixing only one feature does not unlock extraction).
- **Purely Transitive (`24` fns, `242` fn LoC, `22.1%` of failing LoC):** The function's own body has no direct Aeneas error, but `--start-from` pulls its transitive callee closure into Charon's `.llbc`, so downstream failures abort or taint the caller.

### 4.2 Root-Cause Failure Breakdown (Deduplicated Primary vs. Inclusive & Fatal-Crash Impact)

Because complex functions hit multiple blockers in a single Aeneas run, ranking features requires **both** a deduplicated primary-blocker partition (each failing function counted once, summing strictly to `60` functions / `1,093` fn LoC) and an inclusive untruncated-trace view (showing secondary hits and which two features cause all `41/41` `ABORT_RC2` crashes).

#### Table 4.2a — Exclusive Primary-Blocker Ranking (Deduplicated: Sums to `60` Fns / `1,093` Fn LoC)

| Rank (Count / LoC) | Problematic Rust Feature | Failing Fns (`60`) | Has Direct Blocker / Purely Transitive | Deduplicated Fn LoC (`1,093`) | `ABORT_RC2` / `PARTIAL_RC1` | Why `--opaque` Cannot Bypass It |
| :-: | :--- | ---: | :---: | ---: | :---: | :--- |
| **1 / 1** | **Early `return` / `?` inside loops with `Drop` locals** | **`20`** (`33.3%`) | `10` / `10` | **`451`** (`41.3%`) | `18` / `2` | `PrePasses.ml` runs on the target crate's own MIR before opacity; `?` / `return` inside `for`/`while` holding `Drop` locals branches to cleanup blocks unsupported by Aeneas's loop reconstructor. |
| **2 / 2** | **Nested loops with outer `break` / `continue` / `?`** | **`9`** (`15.0%`) | `4` / `5` | **`142`** (`13.0%`) | `8` / `1` | Multi-level loop exits (`CompiledCondition::evaluate`, `selection_clauses`, `validate_managed_targets_unique`) fail `PrePasses.ml` CFG structuring inside the target function's own body. |
| **3 / 4** | **`str::Pattern` trait & `&str[a..b]` range slicing** | **`7`** (`11.7%`) | `6` / `1` | **`107`** (`9.8%`) | `7` / `0` | `--opaque core::str` hides bodies, **not** trait signatures; `Pattern` carries associated `type Searcher<'a>: Searcher<'a>`, crashing `SymbolicToPureTypes.ml:392` (`CFailure`). |
| **4 / 7** | **Iterator adapter chains (`.iter().filter().collect()`)** | **`6`** (`10.0%`) | `5` / `1` | **`49`** (`4.5%`) | `6` / `0` | `--opaque core::iter` still requires translating `Iterator::Item` + closure adapter signatures (`Filter<Copied<Iter<...>>, closure>`), crashing `SymbolicToPureTypes.ml:1005` (`CFailure`). |
| **5 / 3** | **Byte-to-`char` cast `match` scrutinees (`bytes[i] as char`)** | **`5`** (`8.3%`) | `2` / `3` | **`115`** (`10.5%`) | `0` / `5` | Multi-arm `SwitchInt` over `u8 as char` inside `split_top_level_operator` (`65` LoC) and `outer_parens_wrap` (`41` LoC) lives in the crate's own MIR (`Unsupported switch scrutinee`). |
| **6 / 5** | **Loop borrow fixed-point & mutable `mem::take` join** | **`3`** (`5.0%`) | `2` / `1` | **`86`** (`7.9%`) | `0` / `3` | State-machine loops mutating `Option<char>`/`bool` (`find_operator`, `36` LoC) or calling `mem::take(&mut current)` (`tokenize_sigma_condition`, `33` LoC) exceed Aeneas's 2-iteration borrow join. |
| **7 / 8** | **`FnMut` closures capturing borrowed slices / chains** | **`3`** (`5.0%`) | `2` / `1` | **`34`** (`3.1%`) | `0` / `3` | Closure `|field| fields.contains(&field)` and chained `.filter().map().flat_map()` hit internal closure `call_mut` translation errors in the target crate. |
| **8 / 8** | **Borrowed `&serde_json::Value` enum projection (`B1` locus)** | **`3`** (`5.0%`) | `1` / `2` | **`34`** (`3.1%`) | `0` / `3` | `sigma_scalar_to_string` (`L238`) matches borrowed variants of external recursive `serde_json::Value`, failing symbolic borrow projection even with `--opaque serde_json`. |
| **9 / 6** | **`LazyLock<Regex, fn() -> Regex>` arrow types** | **`2`** (`3.3%`) | `2` / `0` | **`51`** (`4.7%`) | `2` / `0` | `LazyLock<T, F = fn() -> T>` embeds a raw function-pointer type parameter `fn() -> Regex` in its **type signature**, triggering `Arrow types are not supported yet` even with `--opaque std::sync::lazy_lock`. |
| **10 / 10** | **`f64` `RangeInclusive` constant (`0.0..=1.0`)** | **`1`** (`1.7%`) | `1` / `0` | **`20`** (`1.8%`) | `0` / `1` | IEEE-754 float range constant in `ProviderDiscovery::validate` (`L690`) triggers `Improperly typed constant value` on `core::ops::range::RangeInclusive`. |
| **11 / 11** | **Higher-ranked `for<'a> FnOnce(&'a str)` fn-item coercions** | **`1`** (`1.7%`) | `1` / `0` | **`4`** (`0.4%`) | `0` / `1` | Passing fn items (`is_model_response_stage_cel_field`, `validate_security_event_field`, `str::to_owned`) synthesizes higher-ranked `for<'_> FnOnce` trait impls unsupported by Aeneas. |
| **Total** | **All `11` categories (exclusive, zero double-counting)** | **`60`** (`100%`) | `36` / `24` | **`1,093`** (`100%`) | **`41` / `19`** | — |

#### Table 4.2b — Inclusive Any-Hit Impact, Fatal `ABORT_RC2` Causes & Direct Root-Cause Footprint

Inspecting **untruncated** Aeneas logs reveals two critical facts hidden by primary-error-only counting:
1. **All `41 / 41` `ABORT_RC2` (`0` Lean lines) hard crashes** come from just **two** fatal OCaml `CFailure` exceptions in `SymbolicToPureTypes.ml`: **`str::Pattern` (`23` crashes)** and **`core::iter::Iterator` (`18` crashes)**. Every other category (`loop_early_return`, `outer_loop_break_continue`, `byte_to_char_switch`, `loop_borrow_fixpoint_join`, `fnmut_closure_capture`, `&serde_json::Value`, `f64`, `hrtb_fn_item_coercion`) is recoverable per-function (`PARTIAL_RC1`) unless the call graph also touches `Pattern` or `Iterator`.
2. **Higher-ranked `for<'a> FnOnce(&'a str)` fn-item coercions** are the primary error for only `1` function (`4` LoC), yet appear in **`23` failing functions (`366` fn LoC)** as a secondary blocker (`validate_security_event_field` passed to `F: Fn(&str)` and `Option::map(str::to_owned)` in `ConditionAtom::evaluate`).

| Feature Category | Inclusive Fns Hit | Inclusive Fn LoC | Fatal `ABORT_RC2` Crashes (`41` total) | Direct Root-Cause Fns (Own Body) | Direct Root-Cause Fn LoC |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **`str::Pattern` trait & `&str[a..b]` slicing** | **`34`** | **`611`** (`55.9%`) | **`23`** (`56.1%`) | **`9`** | `200` |
| **Early `return` / `?` inside loops with `Drop` locals** | **`24`** | **`504`** (`46.1%`) | `0` | **`6`** | **`256`** |
| **Higher-ranked `for<'a> FnOnce(&'a str)` fn-item coercions** | **`23`** | **`366`** (`33.5%`) | `0` | `5` | `64` |
| **Iterator adapter chains (`.iter().filter().collect()`)** | **`18`** | **`325`** (`29.7%`) | **`18`** (`43.9%`) | `6` | `77` |
| **Nested loops with outer `break` / `continue` / `?`** | **`14`** | **`247`** (`22.6%`) | `0` | `3` | `68` |
| **`LazyLock<Regex, fn() -> Regex>` arrow types** | **`8`** | **`109`** (`10.0%`) | `0` | `1` | `3` |
| **Byte-to-`char` cast `match` scrutinees** | **`5`** | **`115`** (`10.5%`) | `0` | `2` | `106` |
| **Loop borrow fixed-point & `mem::take` join** | **`4`** | **`124`** (`11.3%`) | `0` | `2` | `69` |
| **`FnMut` closures capturing borrowed slices / chains** | **`3`** | **`34`** (`3.1%`) | `0` | `2` | `31` |
| **Borrowed `&serde_json::Value` enum projection** | **`3`** | **`34`** (`3.1%`) | `0` | `1` | `8` |
| **`f64` `RangeInclusive` constant (`0.0..=1.0`)** | **`1`** | **`20`** (`1.8%`) | `0` | `1` | `20` |

### 4.3 The 29 Functions That Extracted Cleanly (`OK`, `aeneas_rc = 0`) & Axiom Counts

1. **Zero-axiom pure algebraic / enum functions (`12` functions, `85` fn LoC = `6.3%` of all fn LoC, `0` axioms each — ready for Lean kernel proofs as-is):**
   - `security_rule_profile.rs`: `SecurityRuleAction::as_str` (`10` LoC), `SecurityPluginMode::as_str` (`9`), `SecurityPluginConfig::active_detection_level` (`9`), `DetectionLevel::as_str` (`9`), `SecurityRuleSource::default_priority` (`9`), `SecurityRuleManagedTarget::target_kind` (`8`), `SecurityRuleManagedTarget::category` (`7`), `Default::default` (`SecurityPluginConfig`, `7`), `SecurityRulePriority::resolve` (`6`), `SecurityRuleManagedOperation::as_str` (`5`), `SecurityRulePriority::is_named_default` (`3`), `default_plugin_detection_level` (`3`).
2. **Low-axiom numeric / validation / structural functions (`17` functions, `176` fn LoC = `13.0%` of all fn LoC, `1`–`12` external axioms from `String`, `Chars`, `BTreeMap`, `Slice`, `Option::unwrap_or_else`, `fmt`):**
   - `condition.rs` (`5` fns, `37` LoC): `take_hex` (`11` LoC, `5` axioms), `CompiledCondition::references_field_matching` (`8`, `3`), `ConditionAtom::field` (`8`, `2`), `check_complexity` (`7`, `1` — `<String as From<&str>>::from` on the error literal), `char_from_code` (`3`, `6`).
   - `sigma.rs` (`2` fns, `11` LoC): `join_grouped` (`8` LoC, `6` axioms), `cel_string_literal` (`3`, `4`).
   - `security_rule_profile.rs` (`10` fns, `128` LoC): `validate_priority_for_source` (`60` LoC, `5` axioms — the **only** clean function over `16` LoC in all three files!), `SecurityRuleManagedTarget::identity_key` (`16`, `5`), `track_managed_target` (`16`, `12` — `BTreeMap::insert`), `SecurityRuleManagedTarget::target_key` (`8`, `5`), `SecurityRuleSet::new` (`8`, `4` — `slice::sort_by` + `Ord`), `SecurityRule::effective_priority` (`8`, `9`), `SecurityRuleGroup::is_empty` (`3`, `3`), `SecurityRuleSet::rules` (`3`, `1`), `SecurityRuleEvaluation::matched_rules` (`3`, `1`), `validate_rule_name` (`3`, `10`).

### 4.4 Complete 89-Function Census Ranked by LoC

*(Sorted descending by function-body LoC `start..end`, then file and start line. `†` marks the 5 helper methods present on `HEAD` `e4ff44402aed` and absent from `upstream-main` `c1018eacbcfb`.)*

| Rank | LoC | File & Lines | Function | Outcome | Axioms | Blocker Scope | Primary Blocker (Secondary / Fatal) |
| :-: | ---: | :--- | :--- | :--- | ---: | :--- | :--- |
| 1 | `69` | `condition.rs:L98–166` | `parse_clauses` | **`ABORT_RC2`** | `—` | Direct + Transitive | Loop `?`/early `return` *(+`str::Pattern` / `&str[a..b]`)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 2 | `65` | `condition.rs:L310–374` | `split_top_level_operator` | `PARTIAL_RC1` | `16` | Direct | `bytes[i] as char` `match` |
| 3 | `60` | `security_rule_profile.rs:L785–844` | `validate_priority_for_source` | `OK` | `5` | — | — |
| 4 | `54` | `condition.rs:L178–231` | `ConditionAtom::parse_with` | **`ABORT_RC2`** | `—` | Direct + Transitive | Loop `?`/early `return` *(+`str::Pattern` / `&str[a..b]`)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 5 | `52` | `condition.rs:L561–612` | `parse_string_literal` | `PARTIAL_RC1` | `9` | Direct | Loop `?`/early `return` |
| 6 | `48` | `condition.rs:L233–280` | `ConditionAtom::evaluate` | **`ABORT_RC2`** | `—` | Direct + Transitive | `LazyLock` fn-ptr arrow *(+`str::Pattern` / `&str[a..b]`; Higher-ranked `FnOnce` item)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 7 | `42` | `security_rule_profile.rs:L417–458` | `SecurityRuleProfile::validate` | **`ABORT_RC2`** | `—` | Direct + Transitive | Loop `?`/early `return` *(+Outer-loop `break`/`continue`; Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`; Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 8 | `41` | `condition.rs:L390–430` | `outer_parens_wrap` | `PARTIAL_RC1` | `5` | Direct | `bytes[i] as char` `match` |
| 9 | `39` | `security_rule_profile.rs:L460–498` | `SecurityRuleProfile::compile` | **`ABORT_RC2`** | `—` | Direct + Transitive | Loop `?`/early `return` *(+Outer-loop `break`/`continue`; Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`; Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 10 | `38` | `sigma.rs:L127–164` | `sigma_condition_to_security_event_match` | `PARTIAL_RC1` | `15` | Direct + Transitive | Loop `?`/early `return` *(+Loop borrow fixpoint / `mem::take`)* |
| 11 | `36` | `condition.rs:L497–532` | `find_operator` | `PARTIAL_RC1` | `3` | Direct | Loop borrow fixpoint / `mem::take` |
| 12 | `34` | `sigma.rs:L52–85` | `SigmaRule::into_security_rule` | **`ABORT_RC2`** | `—` | Transitive | Outer-loop `break`/`continue` *(+Loop `?`/early `return`; Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`; Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 13 | `33` | `sigma.rs:L166–198` | `tokenize_sigma_condition` | `PARTIAL_RC1` | `13` | Direct | Loop borrow fixpoint / `mem::take` |
| 14 | `32` | `sigma.rs:L87–118` | `SigmaRule::selection_clauses` | **`ABORT_RC2`** | `—` | Direct + Transitive | Outer-loop `break`/`continue` *(+Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 15 | `31` | `security_rule_profile.rs:L566–596` | `SecurityRuleProfile::compile_group` | **`ABORT_RC2`** | `—` | Transitive | Loop `?`/early `return` *(+Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`; Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 16 | `31` | `security_rule_profile.rs:L710–740` | `SecurityRule::validate` | **`ABORT_RC2`** | `—` | Direct + Transitive | Loop `?`/early `return` *(+Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`; Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 17 | `29` | `security_rule_profile.rs:L536–564` | `SecurityRuleProfile::compile_default_rules` | **`ABORT_RC2`** | `—` | Transitive | Loop `?`/early `return` *(+Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`; Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 18 | `28` | `security_rule_profile.rs:L507–534` | `SecurityRuleProfile::reject_user_corp_locks` | `PARTIAL_RC1` | `17` | Direct | `FnMut` closure capture |
| 19 | `24` | `sigma.rs:L250–273` | `derive_sigma_rule_key` | **`ABORT_RC2`** | `—` | Direct | `str::Pattern` / `&str[a..b]` [fatal: `str::Pattern` / `&str[a..b]`] |
| 20 | `21` | `sigma.rs:L200–220` | `sigma_field_clause` | `PARTIAL_RC1` | `22` | Transitive | `&serde_json::Value` match |
| 21 | `20` | `security_rule_profile.rs:L687–706` | `ProviderDiscovery::validate` | `PARTIAL_RC1` | `13` | Direct | `f64` `RangeInclusive` |
| 22 | `18` | `condition.rs:L65–82` | `CompiledCondition::evaluate` | **`ABORT_RC2`** | `—` | Direct + Transitive | Outer-loop `break`/`continue` *(+`LazyLock` fn-ptr arrow; `str::Pattern` / `&str[a..b]`; Higher-ranked `FnOnce` item)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 23 | `18` | `security_rule_profile.rs:L862–879` | `validate_managed_targets_unique` | `PARTIAL_RC1` | `14` | Direct | Outer-loop `break`/`continue` |
| 24 | `17` | `condition.rs:L479–495` | `parse_comparison` | `PARTIAL_RC1` | `10` | Transitive | Loop borrow fixpoint / `mem::take` |
| 25 | `16` | `security_rule_profile.rs:L147–162` | `SecurityRuleManagedTarget::identity_key` | `OK` | `5` | — | — |
| 26 | `16` | `security_rule_profile.rs:L400–415` | `SecurityRuleProfile::parse_sigma_yaml` | **`ABORT_RC2`** | `—` | Direct + Transitive | Loop `?`/early `return` *(+Outer-loop `break`/`continue`; Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`; Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 27 | `16` | `security_rule_profile.rs:L881–896` | `track_managed_target` | `OK` | `12` | — | — |
| 28 | `15` | `condition.rs:L432–446` | `parse_method_call` | **`ABORT_RC2`** | `—` | Direct | `str::Pattern` / `&str[a..b]` [fatal: `str::Pattern` / `&str[a..b]`] |
| 29 | `15` | `condition.rs:L448–462` | `parse_zero_arg_method_call` | **`ABORT_RC2`** | `—` | Direct | `str::Pattern` / `&str[a..b]` [fatal: `str::Pattern` / `&str[a..b]`] |
| 30 | `15` | `security_rule_profile.rs:L617–631` | `SecurityRuleSet::evaluate` | **`ABORT_RC2`** | `—` | Transitive | Outer-loop `break`/`continue` *(+`LazyLock` fn-ptr arrow; `str::Pattern` / `&str[a..b]`; Higher-ranked `FnOnce` item)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 31 | `15` | `security_rule_profile.rs:L913–927` | `validate_security_event_field` | **`ABORT_RC2`** | `—` | Direct | `str::Pattern` / `&str[a..b]` [fatal: `str::Pattern` / `&str[a..b]`] |
| 32 | `13` | `condition.rs:L376–388` | `strip_outer_grouping` | **`ABORT_RC2`** | `—` | Direct | `str::Pattern` / `&str[a..b]` [fatal: `str::Pattern` / `&str[a..b]`] |
| 33 | `13` | `condition.rs:L536–548` | `validate_field_name` | **`ABORT_RC2`** | `—` | Direct | `str::Pattern` / `&str[a..b]` [fatal: `str::Pattern` / `&str[a..b]`] |
| 34 | `12` | `security_rule_profile.rs:L190–201` | `SecurityRuleManagedTarget::validate` | **`ABORT_RC2`** | `—` | Transitive | `str::Pattern` / `&str[a..b]` [fatal: `str::Pattern` / `&str[a..b]`] |
| 35 | `12` | `security_rule_profile.rs:L655–666` | `SecurityRuleEvaluation::preprocess_rules` | **`ABORT_RC2`** | `—` | Direct | Iterator adapter chain [fatal: Iterator adapter chain] |
| 36 | `12` | `security_rule_profile.rs:L672–683` | `SecurityRuleEvaluation::enforcement_rules` | **`ABORT_RC2`** | `—` | Direct | Iterator adapter chain [fatal: Iterator adapter chain] |
| 37 | `11` | `condition.rs:L614–624` | `take_hex` | `OK` | `5` | — | — |
| 38 | `10` | `condition.rs:L54–63` | `CompiledCondition::parse_with` | **`ABORT_RC2`** | `—` | Transitive | Loop `?`/early `return` *(+`str::Pattern` / `&str[a..b]`)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 39 | `10` | `security_rule_profile.rs:L225–234` | `SecurityRuleAction::as_str` | **`OK` (0-axiom)** | `0` | — | — |
| 40 | `9` | `security_rule_profile.rs:L275–283` | `SecurityPluginMode::as_str` | **`OK` (0-axiom)** | `0` | — | — |
| 41 | `9` | `security_rule_profile.rs:L307–315` | `SecurityPluginConfig::active_detection_level` | **`OK` (0-axiom)** | `0` | — | — |
| 42 | `9` | `security_rule_profile.rs:L334–342` | `DetectionLevel::as_str` | **`OK` (0-axiom)** | `0` | — | — |
| 43 | `9` | `security_rule_profile.rs:L353–361` | `SecurityRuleSource::default_priority` | **`OK` (0-axiom)** | `0` | — | — |
| 44 | `8` | `condition.rs:L84–91` | `CompiledCondition::references_field_matching` † | `OK` | `3` | — | — |
| 45 | `8` | `condition.rs:L169–176` | `ConditionAtom::field` † | `OK` | `2` | — | — |
| 46 | `8` | `security_rule_profile.rs:L172–179` | `SecurityRuleManagedTarget::target_kind` | **`OK` (0-axiom)** | `0` | — | — |
| 47 | `8` | `security_rule_profile.rs:L181–188` | `SecurityRuleManagedTarget::target_key` | `OK` | `5` | — | — |
| 48 | `8` | `security_rule_profile.rs:L600–607` | `SecurityRuleSet::new` | `OK` | `4` | — | — |
| 49 | `8` | `security_rule_profile.rs:L742–749` | `SecurityRule::effective_priority` | `OK` | `9` | — | — |
| 50 | `8` | `security_rule_profile.rs:L929–936` | `known_fields_for_root` | **`ABORT_RC2`** | `—` | Direct | Iterator adapter chain [fatal: Iterator adapter chain] |
| 51 | `8` | `sigma.rs:L228–235` | `join_grouped` | `OK` | `6` | — | — |
| 52 | `8` | `sigma.rs:L237–244` | `sigma_scalar_to_string` | `PARTIAL_RC1` | `6` | Direct | `&serde_json::Value` match |
| 53 | `7` | `condition.rs:L8–14` | `check_complexity` | `OK` | `1` | — | — |
| 54 | `7` | `condition.rs:L290–296` | `evaluate_condition_with` | **`ABORT_RC2`** | `—` | Transitive | Outer-loop `break`/`continue` *(+Loop `?`/early `return`; `LazyLock` fn-ptr arrow; `str::Pattern` / `&str[a..b]`; Higher-ranked `FnOnce` item)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 55 | `7` | `security_rule_profile.rs:L164–170` | `SecurityRuleManagedTarget::category` | **`OK` (0-axiom)** | `0` | — | — |
| 56 | `7` | `security_rule_profile.rs:L297–303` | `Default::default` (`SecurityPluginConfig`) | **`OK` (0-axiom)** | `0` | — | — |
| 57 | `7` | `security_rule_profile.rs:L639–645` | `SecurityRuleEvaluation::detections` | **`ABORT_RC2`** | `—` | Direct | Iterator adapter chain [fatal: Iterator adapter chain] |
| 58 | `7` | `security_rule_profile.rs:L647–653` | `SecurityRuleEvaluation::rules_for_action` | **`ABORT_RC2`** | `—` | Direct | Iterator adapter chain [fatal: Iterator adapter chain] |
| 59 | `7` | `security_rule_profile.rs:L846–852` | `validate_rule_group` | **`ABORT_RC2`** | `—` | Transitive | Loop `?`/early `return` *(+Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`; Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 60 | `7` | `security_rule_profile.rs:L854–860` | `validate_default_rules` | **`ABORT_RC2`** | `—` | Transitive | Loop `?`/early `return` *(+Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`; Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 61 | `6` | `condition.rs:L283–288` | `validate_condition_with` | **`ABORT_RC2`** | `—` | Transitive | Loop `?`/early `return` *(+`str::Pattern` / `&str[a..b]`)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 62 | `6` | `security_rule_profile.rs:L245–250` | `SecurityRulePriority::resolve` | **`OK` (0-axiom)** | `0` | — | — |
| 63 | `6` | `security_rule_profile.rs:L759–764` | `SecurityRule::matches_security_event` | **`ABORT_RC2`** | `—` | Transitive | Outer-loop `break`/`continue` *(+Loop `?`/early `return`; `LazyLock` fn-ptr arrow; Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 64 | `6` | `security_rule_profile.rs:L768–773` | `CompiledSecurityRule::matches_security_event` | **`ABORT_RC2`** | `—` | Transitive | Outer-loop `break`/`continue` *(+`LazyLock` fn-ptr arrow; `str::Pattern` / `&str[a..b]`; Higher-ranked `FnOnce` item)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 65 | `6` | `security_rule_profile.rs:L906–911` | `evaluate_security_event_match` | **`ABORT_RC2`** | `—` | Direct + Transitive | Outer-loop `break`/`continue` *(+Loop `?`/early `return`; `LazyLock` fn-ptr arrow; Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 66 | `5` | `security_rule_profile.rs:L205–209` | `SecurityRuleManagedOperation::as_str` | **`OK` (0-axiom)** | `0` | — | — |
| 67 | `5` | `security_rule_profile.rs:L394–398` | `SecurityRuleProfile::parse_toml` | **`ABORT_RC2`** | `—` | Transitive | Loop `?`/early `return` *(+Outer-loop `break`/`continue`; Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`; Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 68 | `5` | `sigma.rs:L222–226` | `sigma_scalar_compare` | `PARTIAL_RC1` | `17` | Transitive | `&serde_json::Value` match |
| 69 | `4` | `security_rule_profile.rs:L779–782` | `CompiledSecurityRule::references_model_response_stage_field` † | `PARTIAL_RC1` | `4` | Direct | Higher-ranked `FnOnce` item |
| 70 | `3` | `condition.rs:L93–95` | `CompiledCondition::references_any_field` † | `PARTIAL_RC1` | `4` | Direct | `FnMut` closure capture |
| 71 | `3` | `condition.rs:L298–300` | `split_disjunction` | `PARTIAL_RC1` | `16` | Transitive | `bytes[i] as char` `match` |
| 72 | `3` | `condition.rs:L302–304` | `split_conjunction` | `PARTIAL_RC1` | `16` | Transitive | `bytes[i] as char` `match` |
| 73 | `3` | `condition.rs:L306–308` | `contains_top_level_operator` | `PARTIAL_RC1` | `16` | Transitive | `bytes[i] as char` `match` |
| 74 | `3` | `condition.rs:L469–471` | `looks_like_pii` | **`ABORT_RC2`** | `—` | Direct | `LazyLock` fn-ptr arrow *(+`str::Pattern` / `&str[a..b]`)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 75 | `3` | `condition.rs:L626–628` | `char_from_code` | `OK` | `6` | — | — |
| 76 | `3` | `security_rule_profile.rs:L58–60` | `SecurityRuleGroup::is_empty` | `OK` | `3` | — | — |
| 77 | `3` | `security_rule_profile.rs:L252–254` | `SecurityRulePriority::is_named_default` | **`OK` (0-axiom)** | `0` | — | — |
| 78 | `3` | `security_rule_profile.rs:L318–320` | `default_plugin_detection_level` | **`OK` (0-axiom)** | `0` | — | — |
| 79 | `3` | `security_rule_profile.rs:L609–611` | `SecurityRuleSet::compile_profile` | **`ABORT_RC2`** | `—` | Transitive | Loop `?`/early `return` *(+Outer-loop `break`/`continue`; Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`; Iterator adapter chain)* [fatal: Iterator adapter chain] |
| 80 | `3` | `security_rule_profile.rs:L613–615` | `SecurityRuleSet::rules` | `OK` | `1` | — | — |
| 81 | `3` | `security_rule_profile.rs:L635–637` | `SecurityRuleEvaluation::matched_rules` | `OK` | `1` | — | — |
| 82 | `3` | `security_rule_profile.rs:L668–670` | `SecurityRuleEvaluation::postprocess_rules` | **`ABORT_RC2`** | `—` | Transitive | Iterator adapter chain [fatal: Iterator adapter chain] |
| 83 | `3` | `security_rule_profile.rs:L751–753` | `SecurityRule::validate_match` | **`ABORT_RC2`** | `—` | Transitive | Loop `?`/early `return` *(+Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 84 | `3` | `security_rule_profile.rs:L755–757` | `SecurityRule::compile_match` | **`ABORT_RC2`** | `—` | Transitive | Loop `?`/early `return` *(+Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 85 | `3` | `security_rule_profile.rs:L775–777` | `CompiledSecurityRule::references_any_field` † | `PARTIAL_RC1` | `4` | Transitive | `FnMut` closure capture |
| 86 | `3` | `security_rule_profile.rs:L898–900` | `validate_security_event_match` | **`ABORT_RC2`** | `—` | Direct + Transitive | Loop `?`/early `return` *(+Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 87 | `3` | `security_rule_profile.rs:L902–904` | `compile_security_event_match` | **`ABORT_RC2`** | `—` | Direct + Transitive | Loop `?`/early `return` *(+Higher-ranked `FnOnce` item; `str::Pattern` / `&str[a..b]`)* [fatal: `str::Pattern` / `&str[a..b]`] |
| 88 | `3` | `security_rule_profile.rs:L938–940` | `validate_rule_name` | `OK` | `10` | — | — |
| 89 | `3` | `sigma.rs:L246–248` | `cel_string_literal` | `OK` | `4` | — | — |

---

## 5. Strategic Conclusions for Pilot Architecture

1. **Do NOT pitch unmodified Aeneas extraction on string/YAML/CEL parsers (`C-01` `condition.rs` + `sigma.rs`):**
   - On unmodified `condition.rs` and `sigma.rs`, Aeneas reaches only `19–20%` of functions (mostly leaf helpers) and **cannot extract a single function participating in Live Bug `B1`** (`sigma_field_clause`, `selection_clauses`, `ConditionAtom::evaluate`) or the recursive DNF compiler (`parse_clauses`, `split_top_level_operator`). Rewriting 904 lines of idiomatic Rust loops, iterators, and `&str` slices into `Copy`/index-only loops purely to appease Aeneas's MIR loop reconstructor would degrade Capsem code readability and create severe upstream maintenance friction.
   - **Recommended stack for `C-01` (`condition.rs` + `sigma.rs` `B1`):** Model CEL + Sigma 3-valued (`Option<String>`) semantics cleanly in **Lean 4 + Z3 (`QF_S`)**, expose and fix `B1`, and bind the Lean/Z3 reference evaluator to unmodified `capsem-config` via **10,000+ `proptest!` differential vectors** (Track 4), while using Aeneas specifically on `check_complexity`'s `usize` arithmetic ceiling if desired.
2. **Where Compiled Aeneas + Shared `mathlib4` Cache *Does* Win (`C-02` Priority Algebra & Thin Decision Cores):**
   - With the shared `7.8 GB` `v4.36.0` cache (`11 MB` per worktree, **`1.23s`** warm builds), compiling Aeneas output in Lean 4 is fast and rock-solid **whenever the Rust target is an algebraic/enum/integer core** (`rule_decision_core` at `0` axioms; `SecurityRuleSource::default_priority`, `SecurityRulePriority::resolve`, and `validate_priority_for_source` in `security_rule_profile.rs`).
   - Pairing **sealed Rust priority newtypes (`CorpPriority` / `UserPriority`, Track 1)** with **compiled Aeneas or Lean proofs** on the priority/decision core gives compile-time unrepresentability + kernel-checked lattice dominance at near-zero churn tax.

---

## 6. Reproducing All Measurements

```bash
# 1. Verify starter-rule-decision (pinned charon v0.1.322 + shared mathlib4/Aeneas cache + compiled Theorem 1 & 2)
cd starter-rule-decision
./scripts/check.sh --all

# 2. Syntax-check stress-test harness (or pass --live on a host with Aeneas + sibling capsem to re-run all passes)
cd ../probes/aeneas-stress-test
./scripts/check.sh
# Full live re-run:
# ./scripts/check.sh --live
# python3 ./scripts/function_census.py
# Offline LoC & feature-ranking analysis on a saved census.json:
# python3 ./scripts/function_census.py --analyze /path/to/census.json --capsem-root ../capsem
```
