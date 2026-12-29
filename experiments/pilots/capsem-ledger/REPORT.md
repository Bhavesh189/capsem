# Capsem Session Ledger Confinement & Codec Proof Pilot (`capsem-ledger` & `capsem_proto::ledger_control`)

Scoping and zero-TCB verification pilot targeting Capsem's dedicated per-session SQLite audit log owner (`crates/capsem-ledger/`) and coordinator control-frame wire codec (`crates/capsem-proto/src/ledger_control.rs`, `crates/capsem-proto/src/ledger.rs`) at pinned upstream commit `c1018eacbcfb1d`.

## 1. TCB Boundary & Architecture Summary

`capsem-ledger` separates pre-confinement host setup, OS confinement, coordinator control-plane admission, and SQLite/archive persistence:

| Component / Seam | Role | Verifiability & TCB Status |
| :--- | :--- | :--- |
| **Pure synchronous guards & wire codecs** (`session_directory`, `parse_generation`, `preinstall::validate_identity`, `capsem_proto::ledger_control`, `LedgerClientRole::permits`, `LedgerServer` `contains_ask_resolution` gate, `run_control` `CLIENT_LIMIT = 64` / `seen_ids` admission) | Path/generation validation, 32-byte `LG` control framing, `1`-FD attach & `0`-FD shutdown rules, non-replayable client admission, role capability matrix | **Directly verified** (zero-TCB Verus + Kani + `proptest!` differential grounding) |
| **Native archive codec wrapper** (`codec/implementation.rs`, `110` LoC) | Wraps `zstd::stream::raw::{Encoder, Decoder}` into `capsem_archive::BlockCodec`, enforcing `consumed == input.len() && written == raw_len && ended == finish` | **Runtime / C FFI TCB**: `zstd` (`libzstd`) compression/decompression sits in the TCB; integrity and extent framing are enforced by `capsem-archive` (XXH3-128) + `Decode` length/progress checks |
| **OS confinement & attestation** (`worker_sandbox::confine`, `attest_confinement`, `capsem_guard::watch_parent_or_exit`, `clear_inherited_environment`, `close_inherited_descriptors`) | Drops env/inherited FDs, applies Landlock ABI>=6 + seccomp (Linux) or Seatbelt `(deny default)` (macOS) scoped to canonical `session_dir`, probes denial before `Ready` | **OS kernel + libc TCB**: verified dynamically by `attest_confinement` and `tests/subprocess.rs` (note minor gap: `require_denied` accepts any `Err`, whereas `worker_sandbox::attest_descriptor_only` insists on `ErrorKind::PermissionDenied`) |
| **Storage & SQLite persistence** (`capsem_logger::ledger_server::LedgerServer`, `DbHandle`, `BodyArchive`, `rusqlite`, `capsem-archive`) | Serializes `Admit` / `AdmitBatch` / `Flush` / `Snapshot` / `Query` / `Retain` / `ExportWarc` over `UnixStream` IPC into in-memory SQLite + disk WAL + append-only `BodyLogWriter` | **Storage / IPC TCB**: `tokio::select!`, `UnixStream` SCM_RIGHTS (`router_channel`), `rusqlite` SQL transactions, and `BodyArchive` disk flushes |

## 2. Pilot Structure & Verified Properties

```text
pilots/capsem-ledger/
├── scripts/
│   ├── audit_tcb.py            # Enforces 0-LoC Verus TCB & audited Kani assumes
│   └── check.sh                 # Reproducible 6-stage verification gate (0 skipped)
├── verus/
│   ├── main.rs                  # Crate root (22 LoC)
│   ├── spec.rs                  # Protocol constants, types, hex/path specs (279 LoC)
│   ├── path_and_generation.rs   # session_directory_range, parse_generation + injectivity, validate_identity (469 LoC)
│   ├── control_codec.rs         # Panic-free 32-byte encode/decode round-trip & header/grant checks (704 LoC)
│   └── client_admission.rs      # CLIENT_LIMIT=64, seen_ids non-replay, role/ask gates (361 LoC)
├── kani-harnesses/              # Bounded CBMC model checking (824 LoC, 0 unsafe)
└── rust-grounding/              # Live capsem-proto + std::path::Path differential proptest! + 7 SHA-256 pins
```

### Key Proved Invariants

1. **Path & Generation Guards (`path_and_generation.rs`, `kani_session_directory_guards`, `kani_parse_generation_guards`)**:
   - `session_directory_range` faithfully matches Unix `std::path::Path::parent()` for `capsem-ledger::session_directory`: rejecting empty, relative (`./session.db`, `.//session.db`), non-`session.db` filenames, and root-equivalent `/` parents (`///session.db`, `/./session.db`, `/.//session.db`, `/././session.db`), normalizing trailing `/` and `/.` components (`/a/./session.db`, `/a/session.db/.` -> `/a`), and matching `std::path::Path`'s acceptance of arbitrary non-root parent bytes including embedded NULs (`/a\0/session.db` -> `/a\0`, which upstream rejects downstream at the OS `symlink_metadata` syscall boundary).
   - `parse_generation` requires exact 32-byte lowercase hex (`0-9a-f`, rejecting uppercase `A-F`), non-zero 16-byte generation, and lossless bijective decoding (`theorem_parse_generation_injective`).
   - `validate_identity` enforces `target_uid != 0 && target_uid == current_uid && target_uid == effective_uid && target_home_abs`.
2. **Control Framing (`control_codec.rs`, `kani_ledger_control_request_roundtrip_and_bounds`, `kani_ledger_control_event_roundtrip_and_reserved`)**:
   - Panic-freedom across all `2^256` possible 32-byte wire frames (`LEDGER_CONTROL_FRAME_SIZE == 32`, `LEDGER_CONTROL_MAX_FDS == 1`).
   - Exact round-trip (`decode(encode(m)) == Ok(m)`) for all valid `ControlRequest` and `ControlEvent` variants.
   - Fail-closed rejection of invalid magic (`!= b"LG"`), version (`!= 4`), zero generation, zero `client_id` on client-scoped messages, nonzero reserved `role`/`detail`/`client_id` bytes, and invalid enum discriminants.
3. **Coordinator Admission & Role Isolation (`client_admission.rs`, `kani_client_limit_64_and_replay_transitions`)**:
   - Inductive invariants `active_ids.len() <= CLIENT_LIMIT (64)`, `active_ids <= seen_ids`, and no duplicate IDs across arbitrary sequences of `Attach`, `client_finished`, and `Shutdown`.
   - `seen_ids` monotonicity guarantees disconnected `client_id`s remain permanently rejected with `DuplicateClient` (`theorem_disconnect_does_not_allow_replay`).
   - Stale generations (`req_gen != generation`) and invalid descriptor arity (`fds_len != 1` for `Attach`, `fds_len != 0` for `Shutdown`) leave state unchanged.
   - `authorize_command` and `theorem_role_capability_isolation` prove read/maintenance/supervisor roles never gain `Admit`/`Flush`, producer roles never gain `Shutdown`/`Read`/`Retain`/`Export`/`Snapshot`, and non-`Coordinator` roles cannot attest terminal `SecurityAskEvent` resolutions.

## 3. Reproducible Verification Gate (`./scripts/check.sh`)

Run against a clean detached worktree of `capsem` at `c1018eacbcfb1d` (with `0` skipped tests):

1. **Stage 1 (`audit_tcb.py`)**: 0-LoC Verus TCB (`0` `assume`, `0` `admit`, `0` `external_body`, `0` `unsafe`, `0` `todo!` across `1,835` LoC); `824` LoC in `kani-harnesses` with `0` `unsafe` and `4` audited bounded-domain `kani::assume` calls.
2. **Stage 2 (Verus `0.2026.11.21`)**: `75 verified, 0 errors`.
3. **Stage 3 (Kani `0.68.0` / CBMC `6.11.0`)**: `5/5` harnesses PASS (`21/21` `kani::cover!` `SATISFIED`, `0` `UNSATISFIABLE`) + `1/1` unit smoke test.
4. **Stage 4 (Semantic Mutants)**: `11/11` killed (`6/6` Verus `M1`–`M6`, `5/5` Kani `KM1`–`KM5`).
5. **Stage 5 (Live Cargo + `proptest!`)**: `6/6` tests PASS (`7` SHA-256 pins at `c1018eacbcfb1d`, constants/role-matrix parity, path/generation edge cases including `.`, `/.`, `/././`, and `\0`, and `12,288` randomized `proptest!` cases with `0` discrepancies).
6. **Stage 6 (Upstream Regression)**: `19/19` `capsem-ledger` unit tests + `2/2` `tests/preinstall.rs` + `2/2` `tests/subprocess.rs` + `32/32` `capsem-proto` ledger tests PASS (`55/55` upstream, `0` failed, `0` ignored).
