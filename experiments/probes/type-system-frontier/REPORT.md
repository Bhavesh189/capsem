# Track 1 Report: Rust Type-System-First Hardening & the Formal Verification Frontier on Capsem

*Prepared 2026-11-26 (Track 1 of the 4-way parallel verification shootout). Empirically compile-tested and unit-tested against `google/capsem` `upstream-main` (`c1018eacbcfb1d`, 31 workspace crates) on an x86\_64 Linux runner (`0` skipped tests across all runs), paired with standalone negative `rustc` compile-fail probes in [`probes/type-system-frontier/`](.).*

---

## 1. Executive Summary

Before investing days of theorem-prover engineering per module, **how much real Capsem attack surface can Rust's own type system + Citadel source-shape guards (`1E` + `6A`) eliminate *by construction* at zero ongoing proof-maintenance cost — and where exactly do Rust types hit a mathematical wall?**

To answer this empirically rather than in the abstract, we built, compile-checked across the full workspace (`cargo check --locked --workspace --exclude capsem-app --all-targets`), and unit-tested **four live `google/capsem` refactors** (`patches/01a` through `04`), alongside a standalone zero-dependency Rust crate and **5 negative `rustc` compile-fail gates** (`./scripts/check.sh`, `0.63s` incremental / `1.26s` cold):

| Prototype / Patch (`c1018eacbcfb`) | Target & Design | Files Touched & Diffstat | Live Verification (`0` Skipped) | Bug / Mutant Class Eliminated |
| :--- | :--- | :--- | :--- | :--- |
| **[`01a-ask-id-minimal-fix.patch`](patches/01a-ask-id-minimal-fix.patch)** | Value-level clear-on-`Block` across **all 6** escalation sites + `rule_emission` spurious-pending-ask fix (keeps `Copy` `SecurityEnforcementAction`) | `8` files (`7` prod, `1` test)<br>**`+74 / -5`** (`+26 / -5` prod) | `309` `capsem-core` + `130` `capsem-process` + `29` Citadel = **`468 passed, 0 failed, 0 ignored`** | Fixes live orphaned `Pending` `SecurityAskEvent` row + stale `ask_id` on `Block`, **but Mutant `M3` still compiles**. |
| **[`01b-ask-id-sum-type.patch`](patches/01b-ask-id-sum-type.patch)** | Type-level `SecurityEnforcementAction::Ask { ask_id }` + separate `resolved_ask_id` audit provenance | `26` files (`17` prod, `8` test, `1` `gate.toml`)<br>**`+149 / -77`** (`+80 / -55` prod) | Full workspace check (`30` crates) + `513` `capsem-core` + `208` `capsem-process` + `29` Citadel = **`750 passed, 0 failed, 0 ignored`** | **Kills Mutant `M3` at `rustc` compile time (`E0559` / `E0609`)**; surfaced `ask_ledger.rs:45` & `mcp_response.rs:190` provenance split. |
| **[`02-sealed-priority-newtypes.patch`](patches/02-sealed-priority-newtypes.patch)** | Sealed `CorpPriority` (`-1000..=-10`), `UserPriority` (`10..=1000`), `DefaultPriority` (`1001`), `NonCorpPriority`, `CompiledRulePriority` | `6` files (**only `3` prod**, `3` test)<br>**`+255 / -74`** (`security_rule_profile.rs` shrank `-68/+9`) | Full workspace check (`30` crates) + `92` `capsem-config` + `515` `capsem-core` + `120` `capsem-admin` + `29` Citadel = **`756 passed, 0 failed, 0 ignored`** | **Kills priority-band confusion & dead-zone (`-9..=9`) construction (`E0308` / `E0423`)** across 100% of `capsem-config` in `<1s`. |
| **[`03-virtiofs-contained-dir.patch`](patches/03-virtiofs-contained-dir.patch)** | Root-anchored `ContainedDir` (`OwnedFd` + `openat`) + 40-hop stack-bounded `resolve_in_root` replacing FUSE `canonicalize()` + `OpenOptions::open(&path)` | `8` files (`6` prod, `1` test, `1` Citadel TOML)<br>**`+501 / -192`** (`ops_file.rs` shrank `361 -> 311` LoC) | Full workspace check (`30` crates) + `42` `capsem-foundation` + `559` `capsem-core::hypervisor` + `39` Citadel = **`640 passed, 0 failed, 0 ignored`** | **Closes Live TOCTOU Gap `B4`** at `O(1)` steady-state FD cost while preserving intra-workspace symlinks & checkpoint/restore. |
| **[`04-combined-all-three.patch`](patches/04-combined-all-three.patch)** | Combined `01b + 02 + 03` stack (zero overlapping files, zero merge conflicts) | `40` files<br>**`+905 / -343`** | Full workspace check (`30` crates, `44.34s`) + full `tests/citadel` (`1,856 passed` in `69.81s`, `0` skipped) | Simultaneously enforces all three invariants in stock `rustc` with **zero external TCB**. |

### Three Headline Lessons for the Verification Architecture

1. **Actually compiling and testing type-level refactors exposed real bugs and hidden invariants that prose inspection missed:**
   - Auditing all 103 `SecurityEnforcementAction` sites revealed **five additional stale-`ask_id` / ledger-desync paths** beyond the two initially identified sites — including a **live ledger bug in `rule_emission.rs:153,227` + `network/ledger.rs:74`** where an `Ask` rule overridden by a `Block` plugin still writes an unresolvable `status = 'pending'` row to `security_ask_events` and re-attaches `Some(ask_id)` onto a `Block` decision!
   - Even better, running the full test suite and workspace check on `01b` caught **two subtle post-resolution provenance dependencies** (`ask_ledger.rs:45` and `mcp_response.rs:190`) where downstream code legitimately inspects whether an `Allow` or `Block` verdict originated from a resolved human `Ask`. A naive `Allow | Ask { ask_id } | Block` sum type that discards `ask_id` on resolution **silently breaks MCP response approval provenance in `mcp_response.rs:190`**; separating consumable `Ask { ask_id }` from read-only `resolved_ask_id` satisfies both invariants cleanly.
2. **Rust types + Citadel outperform formal provers on *structural state, range/band partitioning, and capability handle provenance*:**
   - In Track 2 ([`../aeneas-stress-test/REPORT.md`](../aeneas-stress-test/REPORT.md)), unmodified Charon + Aeneas aborted on `31/53` functions in `security_rule_profile.rs` (`41/89` across `capsem-config`) and required a `7.8 GB` shared Mathlib/Aeneas `.lake` cache. By contrast, Prototype `02` (`priority.rs`, 3 production files) enforces corporate priority-band dominance (`Corp < User < Default`) across all 30 workspace crates in stock `rustc` with **zero proof-churn tax**.
   - Paired with Citadel's `test_unix_boundary.py` (which SHA-256-ratchets every raw `nix::`/`libc::` reference outside `capsem-foundation::unix`), Prototype `03` (`ContainedDir` in `virtio_fs`) makes uncontained host-path opens structurally impossible across `ops_file.rs`, `ops_meta.rs`, `ops_dir.rs`, and `file_handles.rs`.
3. **The Type-System Wall is sharp and mathematically exact:**
   - Safe Rust types (without dependent/refinement indices or linear ghost state) **cannot express universally quantified semantic relations across multiple functions, stream partitions, or dynamic collection sums**. In [`src/prover_frontier.rs`](src/prover_frontier.rs), we construct four 100%-safe, newtype-hardened Rust modules that compile with zero warnings yet harbor **Live Bugs `B1` (Sigma 3-valued negation), `B2` (multi-member gzip truncation), `B3` (`%2f`/`+` query secret leak), and `C-09` (`held_bytes` sum drift)**. Deductive/SMT tools (`Z3`, `Kani`, `Verus`, `Lean 4`) should be aimed squarely at *this* frontier — never wasted re-proving invariants that `rustc` can enforce natively.

---

## 2. Deep Dive on the Three Live Capsem Prototypes

### 2.1 Target 1: `SecurityEnforcementAction::Ask { ask_id }` (`01b`) vs. Minimal Clear-on-`Block` (`01a`)

#### What Code Inspection + `rustc` Uncovered
Initial code inspection identified two functions (`rule_decision.rs:44` and `security_engine/mod.rs:152`) that escalate `enforcement.action` to `Block` without clearing `enforcement.ask_id`. Auditing every reference across `capsem-core` (`89` matches) and `capsem-process` (`14` matches) surfaced **five additional sites** — including a live `session.db` bug:

1. **Live Spurious-Pending-Ask Bug (`rule_emission.rs:123,153` & `196,227`)**:
   In `emit_security_boundary_with_plugins` (`mod.rs:124-129`) and `NetworkSecurity::evaluate_and_record` (`network/ledger.rs:35-75`), pre- and post-rule plugins execute *before* `emit_matching_security_rules_with_decision` and can escalate `event.decision.effective` to `SecurityDecisionKind::Block`. Inside `emit_rule_rows`, however, `security_enforcement_decision(selected_rule, &mut enriched_event)` inspects only `selected_rule.action` (`Ask`), ignoring `decision_state.effective == Block`. Consequently, `emit_rule_rows` (`L153`) **writes an orphaned `WriteOp::SecurityAskEvent` (`status = 'pending'`) to `session.db`** for an already-blocked operation that will never prompt the user, and sets `enforcement.ask_id = Some(ask_id)`.
2. **Post-Escalation Overwrite (`network/ledger.rs:39, 74`)**:
   `evaluate_and_record` runs `apply_event_decision_to_enforcement(&event, &mut decision)` at `L39` (escalating `decision.action` to `Block`), and then at `L74` executes `decision.ask_id = emission.enforcement.ask_id;` — **unconditionally re-attaching `Some(ask_id)` onto a `Block` decision** even if `rule_decision.rs:44` cleared it!
3. **Three Post-Approval Policy-Drift Escalations (`proxy_engine.rs:189`, `mcp_frame.rs:862`, `exec_dispatch.rs:123`)**:
   All three re-check whether the policy snapshot changed while human approval was pending and mutate `.enforcement.action = SecurityEnforcementAction::Block;` directly via public struct fields.

#### Why Separating `Ask { ask_id }` from `resolved_ask_id` Matters (`ask_ledger.rs:45` & `mcp_response.rs:190`)
When we initially cleared `ask_id: None` inside `with_ask_resolution`, `capsem-core`'s test suite immediately caught `proxy_pending_approval_is_flushed_and_emitted_through_shared_telemetry` (`ask_ledger.rs:45`), and when we removed `.ask_id` from `SecurityEnforcementDecision` in `01b`, `rustc` immediately flagged **`crates/capsem-core/src/net/mitm_proxy/mcp_response.rs:190`**:

```rust
let denied = !evaluation.enforcement.is_allowed();
let decision = if denied || evaluation.enforcement.resolved_ask_id.is_some() {
    context.decision.with_evaluation(&evaluation)
} else {
    context.decision
};
```

In `mcp_response.rs`, an MCP response that matched an `Ask` rule and was **approved by the human** returns `action == Allow` (`denied == false`) *with* a consumed ask provenance! Had we dropped `ask_id` on `Allow` without introducing `resolved_ask_id: Option<SecurityEventId>`, `mcp_response.rs:190` would have silently erased human-approval provenance on allowed MCP responses.

Splitting the overloaded field into:
- **`SecurityEnforcementAction::Ask { ask_id: Option<SecurityEventId> }`** (active, consumable pending approval capability), and
- **`SecurityEnforcementDecision::resolved_ask_id: Option<SecurityEventId>`** (post-resolution read-only audit correlation ID, never read by `with_ask_resolution`)

makes **Mutant `M3` a compile-time error** under `rustc` (verified mechanically in `./scripts/check.sh`):
- `compile_fail/m3_block_with_ask_id.rs` $\to$ `error[E0559]: variant SecurityEnforcementAction::Block has no field named ask_id`
- `compile_fail/m3_omit_ask_guard.rs` (literal `starter-rule-decision` Mutant `M3` omitting the `Ask` pattern match in `with_ask_resolution`) $\to$ `error[E0609]: no field ask_id on type &SecurityEnforcementDecision`

#### Upstream PR Trade-Off: `01a` vs. `01b`
- **`01a` (`+74/-5`, 8 files)**: Preserves `Copy` on `SecurityEnforcementAction` (`1` byte) and touches zero call-site pattern matches, but leaves `{ action: Block, ask_id: Some(..) }` representable via public fields.
- **`01b` (`+149/-77`, 26 files — net `+24` prod lines, shrinking `security_engine/mod.rs` from `1,834` to `1,824` lines)**: Drops `Copy` on `SecurityEnforcementAction` (since `SecurityEventId(String)` is `Clone`), replacing `== SecurityEnforcementAction::Ask` with `.is_ask()` / `Ask { .. }` across 17 production files and 8 test files. **Verdict:** `01b` is genuinely small enough (`26` files, `+80/-55` prod LoC) to ship directly as an upstream `google/capsem` PR, eliminating both the live `rule_emission.rs` bug and the `M3` state class permanently.

---

### 2.2 Target 2: Sealed `CorpPriority` / `UserPriority` / `DefaultPriority` Newtypes (`02`)

#### Design & Invariants Enforced by Construction
Previously, `CompiledSecurityRule` stored `pub priority: i32`, relying on a 60-line procedural check `validate_priority_for_source` (`security_rule_profile.rs:776-835`) to keep corporate rules in `-1000..=-10`, user/provider rules in `10..=1000`, and built-in/named defaults at `1001`. Nothing prevented downstream code from constructing out-of-band `CompiledSecurityRule` values, inhabiting the dead zone `-9..=9`, or confusing corporate and user priorities.

In [`02-sealed-priority-newtypes.patch`](patches/02-sealed-priority-newtypes.patch), we introduced `crates/capsem-config/src/security_rule_profile/priority.rs` (`221` LoC, deleting `68` lines from `security_rule_profile.rs` and touching **only 3 production files** across the entire workspace):
- **`CorpPriority(i32)`**, **`UserPriority(i32)`**, and **`DefaultPriority(())`**: Tuple structs with **private inner fields** implementing a private `sealed::Sealed` `PriorityBand` trait. Outside `priority.rs`, values can *only* be minted through `CorpPriority::try_new` (`-1000..=-10`), `UserPriority::try_new` (`10..=1000`), and `DefaultPriority::VALUE` (`1001`).
- **`NonCorpPriority { User(UserPriority), Default(DefaultPriority) }`**: Return type of `CompiledRulePriority::resolve_non_corp`. Because `CorpPriority` is absent from `NonCorpPriority`, non-corporate source compilation **cannot mint a corporate-band priority even under a logic bug**.
- **`CompiledRulePriority { Corp(CorpPriority), User(UserPriority), Default(DefaultPriority) }`**: Derives `Ord`. In Rust, `#[derive(Ord)]` compares enum variants in declaration order (`Corp < User < Default`) *before* comparing inner payloads. Thus `left.priority.cmp(&right.priority)` (`security_rule_profile.rs:493, 602`) guarantees corporate dominance **structurally by enum discriminant**, even before looking at `-10 < 10`!
- **Read-only ergonomic projections (`Serialize`, `From<CompiledRulePriority> for i32`, `PartialEq<i32>`, `PartialOrd<i32>`)**: Forensic JSON serialization (`forensics.rs:42`) and numeric test assertions (`assert_eq!(rule.priority, -10)`) continue to work with zero boilerplate while construction remains 100% sealed (`compile_fail/p1_user_in_corp_band.rs` $\to$ `E0308`; `compile_fail/p2_forge_corp_field.rs` $\to$ `E0423`).

#### Architectural Nuance Surfaced by Tests (`security_rule_profile/tests.rs:1141, 1199`)
Existing tests in `capsem-core` (`corp_rules_are_locked_by_namespace_even_without_corp_locked_field`) intentionally pass a combined `SecurityRuleProfile` containing `[corp.rules.*]` to `.compile(SecurityRuleSource::User)` and expect `[corp.rules.*]` to compile as `Corp` (`-10`, `corp_locked = true`). In production, `SettingsFile` callers (`builder.rs:251-255` and `settings_policy.rs:224-228`) stay safe only because they manually copy `{ default, profiles, ..Default::default() }` and strip `.corp` before calling `.compile(SecurityRuleSource::User)`. Follow-up hardening recommendation: split `UserRuleProfile` (no `corp` field) from `CombinedRuleProfile` so forgetting to strip `.corp` on a user `SettingsFile` becomes a compile error too.

---

### 2.3 Target 3: Capability-Typed `ContainedDir` Confinement in `virtio_fs` (`03`, Live Gap `B4`)

#### Anatomy of Live Gap `B4` & Deterministic Counterexample
In `upstream-main` (`ops_file.rs:39-65`), `FuseProcessor::do_open` validates `let path = self.inodes.contained_target(&path)?;` (which calls `path.canonicalize()`) and then opens `std::fs::OpenOptions::new()...custom_flags(O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC).open(&path)`.
- Because `O_NOFOLLOW` applies **only to the final pathname component**, `open(&path, O_NOFOLLOW)` re-walks every intermediate directory from `/`.
- Under Capsem's single-threaded FUSE worker, a guest alone cannot race itself mid-syscall, **but** any concurrent host writer, shared parent mount, or future multi-queue VirtioFS worker Pool (`max_background = 16` is already advertised in `ops_meta.rs:26`!) swapping an intermediate directory `<share>/sub` for a symlink to `/outside` between `canonicalize()` and `open()` escapes the share completely (reproduced deterministically in `contained_fuse::tests::legacy_path_canonicalize_then_open_suffers_b4_intermediate_swap_toctou`).
- Furthermore, `ops_meta.rs:141-145` (`FATTR_SIZE` truncate) and `file_handles.rs:254-260` (`FileHandleTable::restore`) also invoked raw `std::fs::OpenOptions::open(&path)`, and `ops_dir.rs:20-27` (`do_opendir`) invoked path-based `std::fs::read_dir(&path)` + `std::fs::metadata(&path)`.

#### Architecture Trade-Off: Per-Inode `O_PATH` Handles vs. Root-Anchored `ContainedDir`

| Design Option | Steady-State Host FDs | `MAX_CHECKPOINT_INODES` (`1,048,576`) | Snapshot / Restore Impact | `B4` Intermediate-Swap Safety |
| :--- | :--- | :--- | :--- | :--- |
| **Option 3A — Per-Inode `OwnedFd` (`O_PATH`) Table** *(virtiofsd style)* | $O(N_{\text{cached\_inodes}})$ (`10k–100k+` during guest `cargo`/`git` walks) | **Hits host `RLIMIT_NOFILE` (`EMFILE`)** unless paired with FD eviction cache or `/proc/self/fd` assumptions | High churn: must reopen up to `1M` `O_PATH` FDs on restore | Immune (kernel tracks open inode directly; caveat: moved directories remain reachable if unlinked) |
| **Option 3B — Root-Anchored `ContainedDir` + Stack-Bounded `resolve_in_root` (`03` ★)** | **`O(1)` (`1` `OwnedFd` per VM share)** + `O(depth)` ephemeral FDs during a single FUSE op | **Scales to `1,048,576` inodes with `1` host FD** | **Zero wire/snapshot format change** (`InodeTableSnapshot` byte-compatible) | **Immune at every hop** (`openat(..., O_DIRECTORY \| O_NOFOLLOW)` + `readlinkat` against held `Vec<ContainedDir>` stack) |

#### How Prototype `03` (`+501/-192`, 8 files) Works & Exact Intra-Workspace Symlink Semantics
1. **Root capability + replaced-root guard**: `InodeTable::new` and `InodeTable::restore` open `root_dir: ContainedDir` via `ContainedDir::open_root` and record `(root_dev, root_ino)` from descriptor `fstat`. Before every walk, `active_root()` verifies `symlink_metadata(&self.root_canonical)` still matches `(is_dir, root_dev, root_ino)`, preserving `inode_table::tests::root_entry_is_contained_until_replaced_by_an_outside_symlink`.
2. **User-space descriptor-stack symlink resolution (`ContainedDir::resolve_in_root`)**:
   - Maintains an explicit stack `dir_stack: Vec<ContainedDir>` initialized to `[root_dir.try_clone()?]`.
   - Each normal segment inspects `current.read_link(&seg)` (`readlinkat`). Non-symlinks descend via `current.descend(&seg)` (`openat` with `O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`).
   - Intra-workspace relative symlinks (e.g., `../b/target.txt`, up to `MAX_CONTAINED_SYMLINK_HOPS = 40`) pop/push `dir_stack` in user space — **never passing `".."` to the OS kernel**. Attempting `..` at `dir_stack.len() == 1` or any symlink target outside `self.path` immediately returns `EACCES` (`PermissionDenied`).
   - Final regular files open via `parent_dir.open_direct_regular_file` (`openat` with `O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK`, rejecting `O_RDONLY | O_TRUNC` with `EINVAL`/`EROFS` and verifying `file.metadata()?.is_file()` on the opened descriptor so FIFOs/devices never block or open).
3. **Eliminating path opens across FUSE**: `ops_file.rs` (`361 -> 311` LoC, `-50` net lines), `ops_meta.rs` (`FATTR_SIZE`), `ops_dir.rs` (`do_opendir` via `dir.fuse_entries()`, `do_unlink` via `unlinkat`, `do_rename` via `renameat`, `do_readlink` via `readlinkat`), and `file_handles.rs` (`restore`) now contain **zero `std::fs::OpenOptions::open` calls**.

---

## 3. Synergy Between Rust's Type System and Citadel Source-Shape Guards

A core architectural finding of Track 1 is that **Rust types alone have a module-boundary blind spot**: a sealed capability like `ContainedDir` prevents callers from forging a `ContainedDir`, *unless* another crate simply calls `std::fs::OpenOptions::open` or `libc::open` directly and ignores `ContainedDir`!

Capsem's **Citadel** suite (`tests/citadel/`, running in `<2s` before any build) closes that exact global quantification gap:

| Citadel Guard | Syntactic / Global Invariant Enforced | How Rust Types Complete It (`1E` Synergy) |
| :--- | :--- | :--- |
| **`test_unix_boundary.py` + `unix_boundary_debt.toml`** | Forbids raw `nix::`, `libc::`, `extern "C"`, or Cargo `nix`/`libc` deps anywhere outside `crates/capsem-foundation/src/`, SHA-256-ratcheting exact lines in `DOMAIN_ABI_FILES`. | Moving FUSE file/dir opens into `capsem-foundation::unix::contained::ContainedDir` (`03`) **shrinks** raw Unix debt in `ops_file.rs` and `file_handles.rs` while `ContainedDir`'s private `OwnedFd` enforces `O_NOFOLLOW` per hop. |
| **`test_guest_share_never_by_path.py`** | Bans `guest_share_dir(` / `.join("guest")` across all runtime crates except the 3 allowlisted hypervisor/sandbox root handoffs. | Prototype `03` carries that descriptor-only discipline *inside* the VirtioFS hypervisor backend itself, closing the final `canonicalize()` loophole. |
| **`test_system_overlay_outside_share.py`** | Ensures only `session/overlay.rs` spells `system/rootfs.img` and keeps `adopt_system_overlay` / `remove_symlink`. | `ContainedDir::create_new_private_file` + `validate_private` enforce `0o700`/`0o600`, `uid`, and `nlink == 1` on the opened descriptor. |
| **`test_single_security_rail.py`** | Ensures only `capsem-logger` opens SQLite event tables and network mechanics never return shadow `allow`/`ask`/`block` verdicts. | Prototypes `01b` (`Ask { ask_id }`) and `02` (`CompiledRulePriority`) guarantee that every verdict entering that single rail obeys `Block`-ask non-downgrade and `Corp < User < Default` ordering. |
| **`test_shape_boundaries.py` (`config/gate.toml`)** | Enforces the `1,000`-line ceiling on Rust files and exact line-count ratchets on legacy oversized modules (`security_engine/mod.rs = 1834`). | Moving `impl SecurityEnforcementAction` into `rule_decision.rs` (`01b`) lowered the `mod.rs` ratchet from `1834 -> 1824`, and isolating `priority.rs` (`221` LoC) shrank `security_rule_profile.rs` (`931 -> 863` LoC). |

---

## 4. The Exact Formal Boundary: Where Rust's Type System Stops & Why Provers Matter

Standard Rust has an **affine, non-dependent type system** (types cannot be indexed by runtime string contents, decoded byte sequences, or dynamic map aggregations without external SMT/refinement extensions). Consequently, Rust types + Citadel can enforce **local state-space inhabitants** ($\text{bad state} \notin T$) and **capability provenance** ($v : \text{Cap} \implies v \text{ produced by trusted constructor}$), **but fail on four exact classes of universally quantified semantic properties** (each demonstrated as a compiling, zero-`unsafe`, newtype-hardened counterexample in [`src/prover_frontier.rs`](src/prover_frontier.rs)):

| Bug / Target | Formal Property Shape | Why Safe Rust Types Compile the Bug Cleanly | Minimal Right-Sized Tool |
| :--- | :--- | :--- | :--- |
| **1. Compiler / Translator Equivalence (`B1`: CEL-DNF & Sigma Negation, `condition.rs` + `sigma.rs`)** | $\forall \sigma : \text{Field} \rightharpoonup \text{Str},\; \llbracket \text{compile}(e) \rrbracket(\sigma) = \llbracket e \rrbracket_{\text{spec}}(\sigma)$ | `sigma_negate_buggy` returns a syntactically valid, strongly-typed `CelExpr` (`CelAtom::Ne`), yet under partial valuations ($\sigma(\text{http.method}) = \bot$) both `==` and `!=` evaluate to `false`, breaking Boolean involution ($\llbracket \text{not } S \rrbracket \neq \neg \llbracket S \rrbracket$). | **Z3 SMT (`QF_S` / 3-valued logic)** for instant counterexample discovery & Track 2 `#SAT`/MUC + **Lean 4** for inductive DNF cross-product soundness. |
| **2. Stream Partition Invariance & Framing (`B2a`/`B2b`: `decompression_hook.rs`, DNS wire codecs)** | $\forall B, \forall (c_1 \Vert \dots \Vert c_k = B),\; \text{stream}(c_1,\dots,c_k) = \text{batch}(B) \;\land\; \text{mem} \le M$ | `StreamDecoderState` is a clean sum type (`ReadingLen \| ReadingPayload \| FinishedFirstMember`), yet transitioning to terminal `FinishedFirstMember` after member 1 silently drops concatenated RFC 1952 member 2+, and `Vec::extend_from_slice` cannot bound unterminated `FNAME` headers in `rustc`. | **Kani** (bounded chunk/header harnesses + DNS `round_trip` fuzz lift) + **Verus** (inductive stream state machine). |
| **3. Codec / Sanitizer Round-Trip Completeness (`B3`: `credential_broker.rs` query redaction)** | $\forall q, s,\; s \subseteq \text{decode}(q) \implies s \not\subseteq \text{decode}(\text{redact}(q, s))$ | Wrapping secrets in `BrokerSecret(String)` prevents accidental `Display` logging, **but cannot relate two string functions**: `percent_decode` accepts lowercase `%2f` and `'+'`-as-space, whereas `percent_encode_query_value` only emits uppercase `%2F` and `%20`. | **Kani / Z3 (`QF_S` / bitvectors)** over 1–3 byte escape equivalence classes + **Verus** for stateful `GrantAuthority` generation admission. |
| **4. Dynamic Resource Conservation & Eventual Liveness (`C-09` `ApprovalBroker::held_bytes`; `C-08c` `FsMonitor::defer_overflow`)** | $\text{held\_bytes} = \sum_{(k,e) \in \text{entries}} e.\text{bytes} \le L$ and $\bigcup_{t=1}^{\lceil |\Delta|/10^5 \rceil} B_t = \Delta(S_0, S_t)$ | Rust's affine ownership prevents double-free of memory, **not arithmetic drift** between a cached `usize` counter and a `HashMap`/`BTreeMap` across overwrite, cancellation (`Drop`), or `100k`-event truncation/rewind paths. | **Verus** (ghost linear/tracked permissions & map-sum invariants) or **Lean 4** (inductivediff/rewind conservation proof on pure `defer_overflow`). |

---

## 5. Concrete Recommendations for Upstream `google/capsem` & Verification Pipeline

1. **Adopt a "Type-System + Citadel First, Provers Second" Gate**:
   - Frame Track 1's empirical result explicitly: **never spend Lean/Aeneas or Verus budget proving absence of stale fields (`M3`), integer priority-band disjointness (`C-02`), or raw-pathname FUSE opens (`B4` syntax) when ~25–300 LoC of idiomatic Rust types + Citadel enforce them across all 402k LoC in `<2s` with zero churn repair cost.**
   - Reserve formal provers strictly for the four relational/semantic classes in **§4** (`B1` CEL/Sigma Z3+Lean, `B2`/`C-05` DNS/MITM Kani+Verus, `B3`/`C-04` Credential redaction & grants Kani+Verus, and `C-08`/`C-09` POSIX/broker ghost invariants in Verus).
2. **Upstream Capsem PR Queue Readiness (3 Clean, Disjoint PRs off `upstream-main`)**:
   - **PR A (Ready now — `patches/01b-ask-id-sum-type.patch`, 26 files `+149/-77`)**: Fixes the live `rule_emission.rs` spurious-pending-ask bug + `network/ledger.rs:74` overwrite, separates `SecurityEnforcementAction::Ask { ask_id }` from `resolved_ask_id`, and lowers `security_engine/mod.rs`'s line ratchet (`1834 -> 1824`). *(If Elie prefers preserving `Copy` on `SecurityEnforcementAction`, `patches/01a-ask-id-minimal-fix.patch` fixes all 6 live escalation paths in 8 files `+74/-5`.)*
   - **PR B (Ready now — `patches/02-sealed-priority-newtypes.patch`, 6 files `+255/-74`)**: Replaces procedural `validate_priority_for_source` with sealed `CorpPriority` / `UserPriority` / `DefaultPriority` / `CompiledRulePriority` in 3 production files.
   - **PR C (Ready for maintainer design review — `patches/03-virtiofs-contained-dir.patch`, 8 files `+501/-192`)**: Migrates `InodeTable` and `FuseProcessor` (`ops_file`, `ops_meta`, `ops_dir`, `file_handles`) to root-anchored `ContainedDir` (`O(1)` steady-state FD, 40-hop user-space intra-workspace symlink stack), shrinking `ops_file.rs` by 50 lines and closing `B4` without hitting `RLIMIT_NOFILE` or altering checkpoint wire format.

---

## 6. Reproducibility

```bash
# Run standalone unit tests (10/10, 0 skipped), 5/5 negative rustc compile-fail gates,
# and git apply --check of all 5 patches against sibling ../capsem (or $CAPSEM_REPO) @ c1018eacbcfb:
./probes/type-system-frontier/scripts/check.sh
```
