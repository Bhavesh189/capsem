# Full Pilot C-08 Report: VirtioFS `ContainedDir` Confinement, `FuseProcessor` TOCTOU (`B4`), `FUSE_STATFS` Non-Interference, and `FsMonitor` `CORE` Liveness

*Prepared 2026-11-27 ET (Wave 1 Pilot C-08), updated 2026-12-04 ET with Slice 8D (`Spec_VirtioFsStatfsNonInterference`). Verified end-to-end on a 16-core x86\_64 Linux runner against `google/capsem` `upstream-main` (`c1018eacbcfb1de12aaadb56b1a388d107ef074d`) + Track 1 patch [`03-virtiofs-contained-dir.patch`](../../probes/type-system-frontier/patches/03-virtiofs-contained-dir.patch) using **Verus `0.2026.11.21.2c79db6`** (bundled **Z3 `4.16.0`**, Rust `1.100.0`) and **Cargo / `rustc 1.97.1`** (`proptest 1.12.0`).*

---

## 1. Executive Summary & Headline Metrics

Pilot **C-08** scales formal verification from pure policy functions (`rule_decision.rs`, `98` LoC) to Capsem's **`2,797`-LoC host-guest VirtioFS confinement & metadata isolation suite** across `capsem-foundation` and `capsem-core`:

1. **Slice 8A (`ContainedDir` + System Overlay, `857` prod LoC — [`verus/contained_ops.rs`](verus/contained_ops.rs), [`verus/overlay_session.rs`](verus/overlay_session.rs))**: Full multi-component capability confinement across `descend`, `walk`, `walk_creating` (`mkdir`), `open_direct_regular_file` (`open`), `open_create_new_regular_file` (`create`), `create_new_private_file` (`0o600`, `uid`, `nlink == 1`), `open_single_link_file`, `remove_non_directory` (`unlink`), `remove_symlink`, `rename_to` (`rename`), `hard_link_under_adversary` (with concurrent symlink-swap rollback), stack-bounded 40-hop intra-root symlink resolution (`resolve_in_root`), and `adopt_system_overlay` / `open_system_overlay`.
2. **Slice 8B (`FuseProcessor` + `InodeTable` Concurrency & Live Bug `B4`, `1,176` prod LoC — [`verus/fuse_b4.rs`](verus/fuse_b4.rs))**: Arbitrary-depth POSIX pathname model proving single-writer sufficiency (`theorem_legacy_fuse_safe_under_quiescent_ancestors`), constructing concrete 2-actor TOCTOU escapes for **both** `FuseProcessor::do_open` (host secret read) **and** `FuseProcessor::do_unlink` / `do_create` (host file deletion/creation via `InodeTable::child_path`), and proving the root-anchored `ContainedDir` refactor (`03-virtiofs-contained-dir.patch`) closes `B4` unconditionally under concurrent `adversarial_step` traces interleaved between *every* syscall hop.
3. **Slice 8C (`FsMonitor` Welder-`CORE` Bounded-Buffer Liveness, `530` prod LoC — [`verus/fs_monitor_core.rs`](verus/fs_monitor_core.rs))**: Executable and inductive proof that `reconciliation_events` + `defer_overflow` (`MAX_QUEUE_SIZE = 100,000`) converges under workspace quiescence in **exactly $\lceil |\Delta_0| / \text{max\_batch} \rceil$ scans**, emitting an **element-for-element sequence-identical** event stream to an unbounded single scan (`res.0@ =~= spec_reconciliation_prefix(...)`) so a `100k`-file `!flood_*` burst can never blind `.git/hooks/*` or `node_modules/*` persistence rows, alongside `ctime`/`ino` (`touch -r`) anti-forgery, deferred delete-then-recreate `Modified` semantics, and `.env` credential-brokering confinement.
4. **Slice 8D (`FUSE_STATFS` Cross-VM Non-Interference, `234` prod LoC `ops_meta.rs` — [`verus/statfs_noninterference.rs`](verus/statfs_noninterference.rs))**: Constructive counterexample proving unpatched `FuseProcessor::do_statfs` (`libc::statvfs`) leaks sibling-VM block and inode allocations (`Free disk space` and `Free file slots` storage covert channels), paired with machine-checked single-step and inductive multi-step proofs (`Spec_VirtioFsStatfsNonInterference`) that virtualized `VirtualStatfs::to_kstatfs` is strictly invariant across arbitrary host `statvfs` states while preserving all POSIX bounds (`0 < blocks`, `0 < files`, `bavail <= bfree <= blocks`, `ffree <= files`, `bsize == frsize == 4096`, `namelen == 255`, and `bfree == bavail == ffree == 0` on read-only shares).

### Measured Live Gate Results (`./scripts/check.sh`)

| Gate Stage | Artifact / Target | Measured Result | Latency |
| :--- | :--- | :--- | ---: |
| **`[1/5]` TCB & Hygiene Audit** | [`verus/syscall_tcb.rs`](verus/syscall_tcb.rs) + `7` untrusted Verus modules (`3,726` LoC) | **`76` LoC TCB** (`<= 80` limit, `8` `*at` contracts); **`0` `assume`/`admit`/`external_body`/`unsafe`** outside TCB | `< 0.1 s` |
| **`[2/5]` Verus `0.2026.11.21` Suite** | [`verus/main.rs`](verus/main.rs) (Slices `8A` + `8B` + `8C` + `8D`) | **`112 verified, 0 errors`** (`8,908,863` Z3 rlimit across 8 threads) | **`4.23 s`** (`2.78 s` SMT) |
| **`[3/5]` Seeded Mutant Gate** | `M1`–`M9` (`--cfg mutant_*`, two-phase compile + proof fail) | **`9 / 9` semantic mutants killed (`100%`)** (`>= 4` required; `0` syntax/stillborn mutants) | `~32 s` (`~3.5 s`/mutant) |
| **`[4/5]` Live `proptest!` Grounding** | [`rust-grounding/src/lib.rs`](rust-grounding/src/lib.rs) vs. live `capsem_foundation::ContainedDir` + Linux `statvfs` | **`9 / 9` passed, `0` skipped** (`256` multi-op FS traces, `500` `CORE` traces, `500` `statfs` cases, `100,007`-file `!flood`, live Linux VFS `sym_out/` + `B4` + `statvfs` sibling leak, `7` SHA-256 pins) | **`0.99 s`** |
| **`[5/5]` Patched Capsem + Citadel** | Detached `c1018eacbcfb` worktree + `03-virtiofs-contained-dir.patch` | **`254 / 254` Rust unit tests** (`42` `contained`, `6` `overlay`, `21` `fs_monitor`, `77` `fuse`, `108` `virtio_fs`) + **`19 / 19` Citadel tests**, **`0` skipped** | `~4.5 s` test exec |

---

## 2. Architecture, Audited `76`-LoC Syscall TCB & Spec/Proof Separation

Following our pilot anti-vacuity contract, the Verus suite strictly separates human-audited specifications and POSIX kernel axioms from untrusted proof/implementation code:

```text
pilots/virtiofs-contained-fsmonitor/
├── REPORT.md                         # This technical readout, findings, & reproducibility matrix
├── scripts/
│   └── check.sh                      # 5-stage mechanical gate (TCB, Verus, 9 mutants, proptest!, patched Capsem + Citadel)
├── verus/
│   ├── main.rs                 (  33 LoC) # Crate root wiring all modules
│   ├── spec.rs                 ( 788 LoC) # Human-audited FsState, RawName, FsMonitor & FUSE_STATFS specs (0 external_body)
│   ├── syscall_tcb.rs          (  76 LoC) # SOLE file with #[verifier::external_body] (8 POSIX *at syscall contracts)
│   ├── contained_ops.rs        ( 853 LoC) # Slice 8A: ContainedDir open/create/mkdir/rename/unlink/hard_link/resolve_in_root
│   ├── overlay_session.rs      ( 160 LoC) # Slice 8A+: adopt_system_overlay & open_system_overlay confinement
│   ├── fuse_b4.rs              ( 506 LoC) # Slice 8B: Legacy path B4 read/unlink counterexamples + PatchedFuseShare proof
│   ├── fs_monitor_core.rs      (1025 LoC) # Slice 8C: Inductive Welder-CORE bounded-buffer convergence + ctime + .env guard
│   └── statfs_noninterference.rs (361 LoC) # Slice 8D: Spec_VirtioFsStatfsNonInterference, legacy leak witness & bounds
└── rust-grounding/
    ├── Cargo.toml                         # Links live capsem-foundation, proptest 1, nix 0.29, libc 0.2, sha2 0.10
    └── src/lib.rs              (1212 LoC) # Differential proptest! oracle, Linux VFS trailing-slash/B4/statvfs demos, 100k flood
```

### The `8` Audited POSIX `*at` Contracts in [`verus/syscall_tcb.rs`](verus/syscall_tcb.rs) (`76` LoC)
Every `#[verifier::external_body]` declaration in the pilot lives in `syscall_tcb.rs`:
1. **`sys_openat`**: Models `openat(dir_fd, name, flags, mode)` including `O_DIRECTORY`, `O_NOFOLLOW`, `O_NONBLOCK`, `O_CLOEXEC`, `O_CREAT`, `O_EXCL`, `DotDot` stepping to `fs.parent_of[dir_ino]`, and POSIX.1-2008 §4.12 `TrailingSlash` directory resolution.
2. **`sys_fstat`**: Models descriptor `fstat(fd)` returning `EntryType` (`Dir`, `RegularFile { uid, mode, nlink }`, `Symlink`, `Special`).
3. **`sys_fstatat_nofollow`**: Models `fstatat(dir_fd, name, AT_SYMLINK_NOFOLLOW)`.
4. **`sys_readlinkat`**: Models `readlinkat(dir_fd, name)` returning `Option<ExecSymlinkTarget>` without following the link.
5. **`sys_mkdirat`**: Models `mkdirat(dir_fd, name, mode)` (returning `EEXIST` without following links if `name` already exists).
6. **`sys_unlinkat`**: Models `unlinkat(dir_fd, name, AT_REMOVEDIR | 0)` (removing symlinks as links, refusing directories when `remove_dir == false`).
7. **`sys_renameat`**: Models `renameat(from_fd, from_name, to_fd, to_name)` across arbitrary host directory FDs (forcing `ContainedDir::rename_to` to prove same-root capability membership `from_dir.root_id == to_dir.root_id`).
8. **`sys_linkat_nofollow`**: Models `linkat(from_fd, from_name, to_fd, to_name, AtFlags::empty())` without `AT_SYMLINK_FOLLOW`.

---

## 3. Deep Technical Findings & Subtle Edge Cases Surfaced

### 3.1 POSIX.1-2008 Trailing-Slash `O_NOFOLLOW` Bypass (`M3` + Live Linux Kernel Verification)
A subtle POSIX VFS hazard is that **`O_NOFOLLOW` only inhibits symlink resolution if the symlink is the *very last* component of the path** — and under POSIX.1-2008 §4.12 (*Pathname Resolution*), a trailing slash `"sym_out/"` is resolved as `"sym_out/."`, making `"sym_out"` an **intermediate** component!
- **Live Linux `6.x` kernel confirmation (`posix_trailing_slash_nofollow_bypass_vs_contained_dir_refusal` in `rust-grounding/src/lib.rs`)**: Calling raw `nix::fcntl::openat(Some(share_fd), "sym_out/", O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC, Mode::empty())` where `sym_out -> ../outside_etc` **succeeds on Linux** and returns an open descriptor to `outside_etc` (`st_ino == outside_ino`), bypassing `O_NOFOLLOW`!
- **Why `ContainedDir` is immune & `03-virtiofs-contained-dir.patch` nuance**:
  1. `ContainedDir::check_component` rejects any segment containing `'/'` (`InvalidInput`), which our Verus `spec_openat_post` (`RawName::TrailingSlash`) proves is *semantically required* (Mutant `M3` `mutant_allow_trailing_slash_file` fails Verus with 5 postcondition errors).
  2. **Refinement note for `03-virtiofs-contained-dir.patch` (`contained.rs` `resolve_in_root`)**: In Rust's standard library, `Path::new("file.txt/").components()` silently strips trailing slashes into `[Component::Normal("file.txt")]`. If a guest creates an intra-share symlink `ln -s "regular_file.txt/" link_with_slash`, `resolve_in_root` stays strictly confined inside the share (zero security escape), though POSIX `canonicalize` would return `ENOTDIR`. In `verus/contained_ops.rs:682`, we verified that pushing an explicit `RawName::Dot` when `target.has_trailing_slash` is true enforces strict POSIX `ENOTDIR` directory-only semantics while preserving the lexicographic termination bound `(MAX_CONTAINED_SYMLINK_HOPS + 1 - hops, pending.len())`.

### 3.2 Dynamic Inode Allocation vs. Frame Specifications (`outside_fs_unchanged`)
During Verus verification of `adopt_system_overlay` (`overlay.rs:47-85`), Verus flagged a subtle specification bug in our initial frame invariant:
- Quantifying directory invariance over `forall|d| !fs0.in_subtree.contains(d)` **falsely rejected multi-step creations** (`mkdirat("<session>/system")` followed by `renameat("guest/system/rootfs.img" -> "system/rootfs.img")`), because the newly allocated directory inode `new_ino` did not exist in `fs0.in_subtree` at $t_0$ and subsequently gained a child entry at $t_2$!
- Refining `outside_fs_unchanged(fs0, fs1)` (`verus/spec.rs:142-160`) to explicitly separate **(a) non-capture of existing host inodes** (`fs0.kind.dom().contains(ino) && !fs0.in_subtree.contains(ino) ==> !fs1.in_subtree.contains(ino)`) from **(b) invariance of all inodes/directories outside `fs1.in_subtree`** yielded a clean transitive preorder (`lemma_outside_unchanged_transitive`) across arbitrary `mkdir`/`create`/`rename`/`unlink` chains.

### 3.3 Live Bug `B4` Extends Beyond `do_open` to Destructive `do_unlink`, `do_create`, and `do_rename`
Previous notes focused on `FuseProcessor::do_open` (`ops_file.rs:39-65`). Formalizing `InodeTable` + `ops_{file,dir}.rs` in [`verus/fuse_b4.rs`](verus/fuse_b4.rs) (`theorem_b4_legacy_fuse_read_and_unlink_toctou_escape`) proved that **legacy `InodeTable::child_path` (`inode_table.rs:102-125`) creates the exact same intermediate-directory TOCTOU window for destructive namespace mutations**:
- `do_unlink` (`ops_dir.rs:167-171`) validates `child_path` (`canonicalize()`) and then calls `std::fs::remove_file(&path)`. If `<share>/sub` is swapped for `Symlink(/etc)` between `child_path` and `remove_file`, `unlink("/share/sub/passwd")` unlinks `/etc/passwd` on the host!
- `do_create` (`ops_file.rs:181-198`) and `do_rename` (`ops_dir.rs:231-239`) suffer the identical intermediate-component window, and `do_open` on a `read_only` share (`ops_file.rs:51`) checked `accmode != libc::O_RDONLY` without rejecting `O_RDONLY | O_TRUNC`.
- `PatchedFuseShare` (`verus/fuse_b4.rs:248-504`, modeling `03-virtiofs-contained-dir.patch`) proves that migrating `do_open`, `do_create`, `do_unlink`, `do_rename`, and `file_handles::restore` onto `ContainedDir` (`O(1)` steady-state FD) eliminates **all** of these escapes under arbitrary per-hop `adversarial_step` interleavings.

### 3.4 `FsMonitor` Welder-`CORE` Sequence Equivalence & `100k` Flood Resilience
In [`verus/fs_monitor_core.rs`](verus/fs_monitor_core.rs), we proved a stronger result than set-level eventual delivery for `FsMonitor` (`reconcile_quiescent_core`, `L775-935`):
- Because `reconciliation_events` sorts candidate paths strictly (`'!' = 0x21 < '.' = 0x2e < 'n' = 0x6e`) and `defer_overflow` rewinds `working_current[p] = previous[p]` for every path beyond `max_batch`, each quiescent scan resolves a contiguous lexicographic prefix `0 .. split_u_idx` to `disk_snapshot` (emitting `0` events on that prefix in subsequent scans) while preserving the exact initial baseline on `split_u_idx .. n`.
- Consequently, concatenating the real (non-`Overflow`) `QueuedEvent`s across all $K = \lceil |\Delta_0| / \text{max\_batch} \rceil$ scans is **element-for-element sequence-identical** (`res.0@ =~= spec_reconciliation_prefix(...)`) to a single scan with infinite queue capacity!
- We also formalized Capsem's documented non-quiescent trade-off (`fs_monitor.rs:227-233`) in `theorem_deferred_delete_then_recreate_surfaces_as_modified`: if a deleted path is deferred during an overflow window and re-created with new content/inode before the next scan, the next scan emits `FileAction::Modified` rather than dropping the event.

### 3.5 VirtioFS `FUSE_STATFS` Cross-VM Non-Interference & Platform Boundary (`Slice 8D`)
In [`verus/statfs_noninterference.rs`](verus/statfs_noninterference.rs), we extend Pilot C-08 from pathname confinement to cross-VM metadata observational non-interference:
- **Constructive leak on unpatched `ops_meta.rs` (`theorem_legacy_statfs_leaks_sibling_vm_allocations`)**: Forwarding host `libc::statvfs` (`f_blocks`, `f_bfree`, `f_bavail`, `f_files`, `f_ffree`) allows any co-resident VM writing blocks or creating/removing files on the shared host volume to modulate another VM's `FUSE_STATFS` response directly (`Free disk space` and `Free file slots` storage covert channels, confirmed on live Linux VFS in `live_linux_statvfs_leaks_sibling_allocations_vs_virtual_statfs`).
- **Virtualized per-VM `do_statfs` (`Spec_VirtioFsStatfsNonInterference`)**: Computing `FuseKStatfs` purely from per-VM bounded state (`VirtualStatfs::to_kstatfs` with `64 GiB` default capacity in 4 KiB blocks, `1,048,576` virtual inodes, `NAME_MAX = 255`, saturating subtraction of per-VM usage, and `0` free blocks/inodes on read-only shares) satisfies single-step non-interference (`theorem_virtual_statfs_non_interference`), inductive multi-step sibling-trace non-interference (`theorem_virtual_statfs_two_vm_trace_non_interference`), per-VM usage monotonicity (`theorem_virtual_statfs_monotonic_per_vm_usage`), and all POSIX validity bounds (`spec_kstatfs_valid`), while eliminating the `unsafe { libc::statvfs(...) }` call from `ops_meta.rs`.
- **Platform TCB boundary (Linux KVM vs. macOS `apple_vz`)**: On Linux KVM, Capsem's Rust `FuseProcessor::do_statfs` owns `FUSE_STATFS` directly, so this change closes the host-counter leak in the Rust TCB. On macOS `apple_vz` (`crates/capsem-core/src/hypervisor/apple_vz/machine.rs`), `attach_virtiofs_share` delegates directory sharing opaquely to Apple's closed-source `VZVirtioFileSystemDeviceConfiguration` / `VZSharedDirectory`; Rust cannot intercept `FUSE_STATFS` there, so macOS VirtioFS `statfs` isolation lies outside Capsem's Rust TCB (closing it on macOS requires per-VM disk images or a userspace FUSE server).

---

## 4. Seeded Semantic Mutant Anti-Vacuity Scoreboard (`9 / 9` Killed)

Every mutant below leaves `verus/spec.rs` and `verus/syscall_tcb.rs` untouched, compiles cleanly as well-typed Rust/VIR, and fails Verus verification on the expected theorem postconditions:

| ID | `--cfg` Flag | Slice | Injected Semantic Bug | Verus Result | Killed? |
| :-: | :--- | :---: | :--- | :--- | :-: |
| **`M1`** | `mutant_drop_nofollow` | `8A` / `8B` | Drop `O_NOFOLLOW` in `ContainedDir::dir_flags` & `open_direct_regular_file` | `110 verified, 2 errors` (`descend` & `open_direct_regular_file` postconditions fail) | **YES** |
| **`M2`** | `mutant_allow_dotdot_escape` | `8A` / `8B` | Allow `RawName::DotDot` (`..`) in `check_component` and above `root` in `resolve_in_root` | `107 verified, 5 errors` (`parent_of[root_ino]` escapes `in_subtree`) | **YES** |
| **`M3`** | `mutant_allow_trailing_slash_file` | `8A` / `8B` | Allow `RawName::TrailingSlash` (`"sym/"`) in `check_component` & `open_resolved_regular_file` | `107 verified, 5 errors` (POSIX trailing `/` traverses symlink despite `O_NOFOLLOW`) | **YES** |
| **`M4`** | `mutant_allow_cross_root_rename_hardlink` | `8A` / `8B` | Omit `from_dir.root_id == to_dir.root_id` in `rename_to` & `hard_link_under_adversary` | `110 verified, 2 errors` (`outside_fs_unchanged` & `in_subtree` violated) | **YES** |
| **`M5`** | `mutant_skip_defer_overflow_rewind` | `8C` | Truncate `batch` at `max_batch` in `defer_overflow` without rewinding `working_current` | `110 verified, 1 errors` (`reconcile_quiescent_core` loses deferred `.git/hooks/*` rows) | **YES** |
| **`M6`** | `mutant_omit_ctime_check` | `8C` | Omit `changed` (`ctime`) from `snapshot_entry_eq` (`touch -r` mtime forgery) | `110 verified, 2 errors` (`detect_mtime_forgery_witness` & `spec_snapshot_eq` fail) | **YES** |
| **`M7`** | `mutant_overlay_skip_remove_symlink` | `8A+` | Return `Ok` on `EntryType::Symlink` at `host/rootfs.img` in `adopt_system_overlay` | `111 verified, 1 errors` (`is_regular_entry` postcondition fails) | **YES** |
| **`M8`** | `mutant_statfs_leak_host_free` | `8D` | Read `host.f_bfree` / `host.f_ffree` in `exec_virtual_do_statfs` | `111 verified, 1 errors` (`Spec_VirtioFsStatfsNonInterference` postcondition fails) | **YES** |
| **`M9`** | `mutant_statfs_ro_nonzero_free` | `8D` | Report writable free blocks/inodes on read-only share in `exec_virtual_do_statfs` | `110 verified, 2 errors` (`spec_kstatfs_valid` read-only zero-free postcondition fails) | **YES** |

---

## 5. Audited Capsem Source Baseline (`upstream-main = c1018eacbcfb1d`)

Verified mechanically on every run by `live_capsem_source_sha256_pins_match_audited_baseline` in [`rust-grounding/src/lib.rs`](rust-grounding/src/lib.rs):

| Capsem Source File | Prod LoC | Audited `upstream-main` SHA-256 | Citadel Guard(s) |
| :--- | ---: | :--- | :--- |
| `crates/capsem-foundation/src/unix/contained.rs` | `759` | `84c793051d306f7d3a403dd63319ebd701d8877311f4e684dbd48858483c36d8` | `test_unix_boundary.py`, `test_guest_share_never_by_path.py` |
| `crates/capsem-core/src/session/overlay.rs` | `98` | `5597c690099e6b271078c783ead04aef40647d9666cd84b46e1771141f6f0f36` | `test_system_overlay_outside_share.py` |
| `crates/capsem-core/src/hypervisor/fuse/inode_table.rs` | `423` | `891ad6423b0453768bd54898c61b3baf8953ed708af697a8a47f1b33a735702b` | `test_unix_boundary.py` |
| `crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_file.rs` | `361` | `0a8ca18754d5de7247de897152a1888c43928836de7f18e446f876cbcea71ef6` | `test_unix_boundary.py` |
| `crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_dir.rs` | `392` | `1771641751ad0417fa349a7e9d178a6fc7a03de88b181a1d6a4576c4f3d9000f` | `test_unix_boundary.py` |
| `crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_meta.rs` | `234` | `ae7d743751a4d319331db560b631cb7bdd41babda06779508a87c8b4780a1502` | `test_unix_boundary.py` |
| `crates/capsem-core/src/fs_monitor.rs` | `530` | `ecb2376ea5bff8d57393e8f60f8b3a73cab33a19177ffd7aef7b30b35d2fd7c5` | `test_fs_monitor_has_no_exclusions.py`, `test_guest_share_never_by_path.py` |

---

## 6. Reproducibility

Run the complete 5-stage gate (with a sibling `../capsem` checkout or `$CAPSEM_ROOT` set):

```bash
./pilots/virtiofs-contained-fsmonitor/scripts/check.sh
```

`check.sh` uses isolated on-disk caches under `~/.cache/fv-tools/c08-pilot-cache` (never touching `/tmp` for Cargo artifacts, the sibling `capsem` working tree, or any shared host Cargo target cache).
