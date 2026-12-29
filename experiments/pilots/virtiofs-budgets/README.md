# Capsem `v0.8.0` VirtioFS `SpaceGate` & Memory-Budget Verification Pilot (`pilots/virtiofs-budgets`)

Zero-TCB Verus (`0.2026.11.21`), Kani (`0.68.0`), mutation-testing, and live `proptest!` differential grounding suite verifying Capsem `v0.8.0`'s VirtioFS disk-space backstop (`e0016e43d`, `space_gate.rs` + `host_disk.rs` + `ops_meta.rs`) and host memory budgets (`be6a9bb91`, `dir_listing.rs` + `file_handles.rs` + `inode_table.rs` + `checkpoint_state.rs`) against unmodified `upstream-main` (`6d4508018aad`).

## Components

- `verus/`: Zero-TCB (`0` `assume`, `0` `admit`, `0` `external_body`, `0` `unsafe`; `2,318` LoC, `98 verified, 0 errors`) unbounded Verus proofs:
  - `spec.rs`: Pure declarative specs of `DiskReserve`, `SpaceGate`, and `do_statfs` withholding / non-interference.
  - `space_gate.rs`: Clamping & overflow-freedom, `SpaceGate` saturation & fail-open-on-`Err`, inductive `< 64 MiB` bounded overshoot between rechecks, exact `statfs` withholding vs. `ENOSPC` alignment (distinguishing `W % F != 0` exact equivalence from the `W % F == 0` 1-block conservative boundary), constructive cross-VM `statfs` and `ENOSPC` threshold covert-channel counterexamples, and virtualized `statfs` reconciliation.
  - `dir_listing.rs`: Packed `64 MiB` `DirListing` buffer invariants, `iter_from` total bounds safety, `FileHandleTable` charge/release/idempotent-double-release conservation, atomic `ENOMEM`/`EMFILE` non-mutation, checkpoint-restore exact recomputation, and wire-size dominance.
  - `inode_table.rs`: `2 GiB` `InodeTable` path-index bijection (`entries <-> by_path`) across `new`/`lookup`/`forget`/`invalidate`/`rename_path`, `ENOMEM` atomicity (`ensure_room()` + `PATH_MAX` precondition), and constructive proofs of two upstream budget-bypass bugs (`rename_path` growing `charged_bytes > max_bytes`, and `restore` omitting `MAX_TABLE_BYTES`).
- `kani-harnesses/`: Zero-`unsafe`, zero-`kani::assume` CBMC harnesses (`1,446` LoC across `4` files; `6` harnesses with `31/31` `kani::cover!` non-vacuity checks SATISFIED and `7` seeded Kani mutants).
- `rust-grounding/`: Live `proptest!` differential grounding against unmodified `capsem-core` & `capsem-config` (`20,480` random cases + `12` SHA-256 source-file pins at `6d4508018aad` + `repro_bug1_rename_path_exceeds_max_bytes` reproducer).
- `scripts/audit_tcb.py`: Thin wrapper delegating to `../../scripts/audit_tcb.py --pilot virtiofs-budgets`.
- `scripts/check.sh`: Reproducible 6-stage verification gate (TCB audit, Verus, Kani, `18` seeded Verus+Kani mutants, `proptest!` grounding, and upstream `capsem-core` unit suites with `0` skipped tests).

## Usage

```bash
./pilots/virtiofs-budgets/scripts/check.sh
```
