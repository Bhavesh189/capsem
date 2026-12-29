# Remaining Capsem Pilot Candidate Probes

*Prepared 2026-11-27. Executed empirically on a 16-core x86\_64 Linux runner against `google/capsem` `upstream-main = c1018eacbcfb`, **Verus `0.2026.11.21.2c79db6`** (bundled Z3 `4.16.0`), and **Kani `0.68.0`** (CBMC `6.11.0`, `nightly-2026-08-21`).*

---

## 1. Executive Summary & Scope

Following Wave 1 pilot selection (committing Wave 1 full pilots to `C-01`, `C-04`, and `C-08`), this suite runs Track-style executable probes on the **remaining three named subsystems** — **C-05 (DNS egress delta beyond Track 3)**, **C-06 (MITM streaming decompression & `B2`)**, and **C-07 (vsock host-guest state & control rings `B5`)** — plus a live `c1018eacbcfb`-grounded triage of the remaining survey candidates (**`C-02`**, **`C-03`**, **`C-09`**, **`C-10`**, **`S-11`**, **`S-12`**).

### Key Empirical Outcomes

| Target | Prover / Harness | Verified / Passed | Mutants Killed | Live Bug / Finding on `c1018eacbcfb` | Suitability Verdict |
| :--- | :--- | :---: | :---: | :--- | :--- |
| **C-05 (DNS Egress Delta)** | Verus `0.2026.11.21` + Kani `0.68.0` + Live Bridge | `13/13` Verus (`792 ms`), `3/3` Kani (`7/7` `cover!`), `2+2` Cargo | `5/5` (`MV1–MV3`, `MK1–MK2`) | Confirmed policy-before-redirect/cache/coalesce ordering, cross-family `A`/`AAAA` filtering, trailing-dot normalization, and guest `Question::is_answered_by`; confirmed no ICMP/raw-UDP bypass in `dns_proxy`/`switch.rs` | **Ready for Wave 2 Pilot** (**Verus** for server/cache/coalesce state machine + **Kani** for allocation-free wire/redirect slices; keep `hickory-proto` on `proptest!`) |
| **C-06 (MITM Decompression `B2`)** | Verus `0.2026.11.21` + Kani `0.68.0` + Live `ChunkDispatchBody` | `13/13` Verus (`731 ms`), `2/2` Kani (`11/11` `cover!`), `3` Live Cargo | `5/5` (`MV4–MV6`, `MK3–MK4`) | **Confirmed BOTH `B2a` & `B2b` live**: `DecompressionHook` drops RFC 1952 member 2 (`"EXFILTRATED_SECOND_MEMBER_BYPASS"`) while `MultiGzDecoder` decodes it; `FNAME` without `0x00` buffers `98,314 B` (`> 64 KiB`) in `header_buf` bypassing `cap_decoded` | **High-Value Wave 2 Pilot (Bug-Fix First)** (**Kani** on `parse_gzip_header` + `cap_decoded`, **Verus** on trailer-reset multi-member + bounded header cursor state machine) |
| **C-07 (Vsock Control & `B5`)** | Verus `0.2026.11.21` + Kani `0.68.0` + Live Bridge | `14/14` Verus (`816 ms`), `2/2` Kani (`5/5` `cover!`), `2` Live Cargo | `4/4` (`MV7–MV9`, `MK5`) | **Confirmed `B5` live** (`control_reader.rs:161-162`, `control_writer.rs:86-87` `.clear()` at `4,096` wipes `0..4095`); Kani caught `Ready`/`BootReady` rejection in `HostState::Running` (`0.22s`) | **Ready for Wave 2 Pilot** (**Kani** on `HostState` DAG/gate + **Verus** on FIFO `exec_done` ring & no-drop `pending_responses` backpressure) |
| **Gate Totals (`scripts/check.sh`)** | TCB Hygiene + Verus + Kani + Live Bridge | `40/40` Verus, `7/7` Kani (`23/23` `cover!`), `9/9` Cargo (`0` skipped) | **`14/14` (`100%`)** | `0` `assume`/`admit`/`external_body`/`unsafe` in Verus probes; `4/4` `c1018eacb` SHA-256 source pins verified | Zero-hang reproducible gate |

---

## 2. Detailed Probe Findings (`C-05`, `C-06`, `C-07`)

### 2.1 C-05 — DNS Egress Delta Beyond Track 3

#### What Track 3 Already Covered vs. What Remained Uncovered
In Track 3 ([`verus-kani-shootout/REPORT.md`](../verus-kani-shootout/REPORT.md)), we lifted the 4 `crates/capsem-core/fuzz/fuzz_targets/*.rs` harnesses (`parse_query`, `build_nxdomain`, `build_servfail`, `round_trip`) and `DomainMatcher` into Kani `0.68.0`, and established the `hickory-proto 0.26.3` compiler ICE (`kani-compiler/src/intrinsics.rs:243:17`). That left four critical DNS egress surfaces uncovered:
1. **`build_redirect_response` & `build_ptr_response` (`dns_parser.rs:111-164`)**: Cross-family IPv4/IPv6 filtering (an `A` query must emit only `RecordType::A` records, `AAAA` only `RecordType::AAAA`, and any other `qtype` zero address records).
2. **`NetworkMechanics::find_dns_redirect` (`policy.rs:84-91, 172-176`)**: Trailing-dot normalization on both rule pattern and `qname`, `qtype` matching, and first-match-wins precedence.
3. **`DnsHandler::handle_inner` + `DnsAnswerCache` + `InFlightLookups` (`net/dns/{server,cache,coalesce}.rs`)**: Complete mediation ordering ensuring malformed/multi-question/`QR=1` queries (`server.rs:390-394`) fail closed with `FormErr`, `evaluate_security_boundary` (`L401-452`) runs **before** `answer_private`, `is_capsem_local_nxdomain_name`, `find_dns_redirect`, `cache.get`, and `in_flight.join_or_lead` / `resolver.resolve_for_policy`, `cache.get` (`cache.rs:114-121`) invalidates on redirect policy tightening, `SERVFAIL` (`rcode == 2`) is never cached (`server.rs:564-573`), and `query.id` is patched into cached/coalesced responses (`cache.rs:139`, `server.rs:558`).
4. **Guest-side DNS forwarder (`capsem-agent/src/dns_proxy/wire.rs:33-96`) & ICMP/raw-UDP boundary**: `Question::is_answered_by` enforces `QR == 1` and exact `(id, opcode, lowercase wire labels, qtype, qclass)` matching while `parse_question` rejects compression pointers (`len > 63`). Grepping `crates/capsem-core/src/net/`, `crates/capsem-agent/src/`, and `crates/capsem-network/src/` at `c1018eacbcfb` confirmed zero ICMP handler or UDP proxy-bypass path in `capsem-core::net` (`capsem-dns-proxy` binds loopback `127.0.0.1:1053` for iptables-redirected UDP/TCP `:53`, while `capsem-network/src/switch.rs:135-156` checks L2 source MAC + IPv4/ARP sender IP and drops `0x8100`/`0x88a8` VLAN-tagged frames).

#### Probe Artifacts & Results
- **Verus (`c05-dns-egress/dns_egress_verus.rs`)**: **`13 verified, 0 errors`** (`792 ms` total, `18 ms` SMT, `80,072` rlimit). Proves `filter_redirect_record` / `build_redirect_answers` family purity, `handle_dns_query` complete mediation & `SERVFAIL` non-caching, and `theorem_policy_tightening_defeats_stale_cache`.
- **Kani (`c05-dns-egress/kani-egress/`)**:
  - `kani_c05_redirect_family_filter`: **PASS** (`3/3` `cover!` `SATISFIED`).
  - `kani_c05_redirect_trailing_dot_equivalence`: **PASS** (`1/1` `cover!` `SATISFIED`).
  - `kani_c05_guest_wire_is_answered_by`: **PASS** (`3/3` `cover!` `SATISFIED`). *Engineering lesson*: our first nested-loop `parse_wire_question` (`[u8; 20]`, `unwind(24)`) spun `>5 min` in CBMC (`2.8M` vars / `39.5M` clauses); flattening into a single-loop byte state machine over `[u8; 19]` (`unwind(10)`) verified cleanly.
- **Live Cargo (`live-capsem-bridge/tests/live_probes.rs`)**: `live_c05_build_redirect_response_cross_family_filtering` and `live_c05_network_mechanics_redirect_trailing_dot_and_order` both **PASS** against `c1018eacbcfb` `capsem-core`.
- **Mutants Killed (`5/5`)**: `MV1_c05_cross_family`, `MV2_c05_cache_before_sec`, `MV3_c05_cache_servfail`, `MK1_c05_cross_family`, `MK2_c05_skip_qr`.

---

### 2.2 C-06 — MITM Streaming `DecompressionHook` & Framing (`B2a`, `B2b`, UTF-8)

#### Live Source Inspection & Bug Confirmation (`c1018eacbcfb`)
Inspecting `crates/capsem-core/src/net/mitm_proxy/decompression_hook.rs` (`302` LoC) against `crates/capsem-core/src/net/decompress.rs` (`36` LoC) and `telemetry_hook.rs:531-534` confirms both `B2` failure modes live on `c1018eacbcfb`:
- **Live Bug `B2a` (Multi-member RFC 1952 silent truncation)**: `decompress.rs:24-26` uses `flate2::read::MultiGzDecoder` explicitly because *"RFC 1952 bodies may concatenate members. GzDecoder stops after the first and silently lost later application bytes before semantic inspection."* Yet `decompression_hook.rs:251` constructs raw `Decompress::new(false)` and `decompress_chunk` (`L178-179`) exits immediately on `Status::StreamEnd`, leaving `state.decoder` parked at `StreamEnd` without consuming the 8-byte CRC32+ISIZE trailer or resetting for a subsequent member. All bytes in member 2+ return `Bytes::new()` (`L272-277`).
- **Live Bug `B2b` (Unbounded `header_buf` OOM + $O(N^2)$ scan)**: When `buf[..3] == [0x1f, 0x8b, 0x08]` and `FLG` sets `FNAME` (`0x08`) or `FCOMMENT` (`0x10`) with no `0x00` byte, `parse_gzip_header` (`L88-99`) returns `HeaderParse::NeedMore` forever while `L232` runs `state.header_buf.extend_from_slice(chunk)` with **zero size cap** (bypassing `cap_decoded` / `MAX_DECOMPRESSED_BODY`) and rescans from `pos = 10` on every chunk ($O(N^2)$ CPU).
- **UTF-8 / Chunk-Split Behavior**: Byte-by-byte chunking of multi-byte UTF-8 (`"secret-€-token"`) through `DecompressionHook` reassembles bit-identically (`live_c06_utf8_multibyte_chunk_boundary_repro`). Downstream, `telemetry_hook.rs:531-534` (`lossy_text` $\to$ `String::from_utf8_lossy`) and `request_security.rs:19, 35` (`std::str::from_utf8`) run on post-`TrackedBody` captured previews (`body.rs:80-85`), where byte-offset truncation at `max_body_capture` (`4096`) can split a trailing multi-byte codepoint (`U+FFFD` in `lossy_text`, `None` in `from_utf8`).

#### Probe Artifacts & Results
- **Live `ChunkDispatchBody` + `Pipeline` Reproduction (`live-capsem-bridge/tests/live_probes.rs`)**:
  - `live_c06_repro_b2a_multimember_gzip_truncation`: **CONFIRMED LIVE** — feeding a 2-member gzip stream across 2 chunks yields **only member 1** (`"{\"ok\":true,\"note\":\"member1\"}"`) from `DecompressionHook`, whereas `MultiGzDecoder` decodes both members (`part1 || "EXFILTRATED_SECOND_MEMBER_BYPASS"`).
  - `live_c06_repro_b2b_unbounded_header_buf_oom`: **CONFIRMED LIVE** — feeding a 10-byte `FNAME` header + `24 x 4 KiB` chunks with no NUL terminator holds all **`98,314` bytes** (`> 64 KiB`) inside `state.header_buf` until EOF `take_response_tail` without ever hitting `cap_decoded`.
- **Verus (`c06-mitm-decompression/decompression_verus.rs`)**: **`13 verified, 0 errors`** (`731 ms` total, `20 ms` SMT, `113,695` rlimit). Proves `cap_decoded_len` saturation/non-overflow, constructive `B2b` witness (`theorem_b2b_unfixed_header_oom_witness` reaching `81,930 > 65,536` bytes while `!initialized`) vs. `MAX_GZIP_HEADER_LEN` + incremental `scan_cursor` repair (`O(N)` scan), and constructive `B2a` witness (`theorem_b2a_unfixed_drops_member2`) vs. trailer-reset multi-member transducer.
- **Kani (`c06-mitm-decompression/kani-probe/`)**:
  - `kani_c06_parse_gzip_header_no_panic`: **PASS** on verbatim `parse_gzip_header_verbatim_slice` (`8/8` `cover!` `SATISFIED` across `FEXTRA`, `FNAME`, `FCOMMENT`, `FHCRC`, `NotGzip`, `Malformed`, `NeedMore`).
  - `kani_c06_cap_decoded_bounds`: **PASS** (`3/3` `cover!` `SATISFIED`). *Bonus Kani catch*: our initial `cover!` expression `total + decoded_len == cap` panicked in `1.21s` when Kani set `total = cap = usize::MAX, decoded_len = 1` — reminding us that even test/harness witnesses must use `checked_add`.
- **Mutants Killed (`5/5`)**: `MV4_c06_unbounded_hdr`, `MV5_c06_latch_stream_end`, `MV6_c06_cap_off_by_one`, `MK3_c06_fextra_oob`, `MK4_c06_cap_off_by_one`.

---

### 2.3 C-07 — Vsock Host-Guest State & Control Rings (`host_state.rs` + `B5`)

#### Live Source Inspection & Bug Confirmation (`c1018eacbcfb`)
- **Stage A (`crates/capsem-core/src/host_state.rs`, `201` LoC, `0` `unsafe`, `0` `async`)**: Clean 8-state enum (`Created`, `Booting`, `VsockConnected`, `Handshaking`, `Running`, `ShuttingDown`, `Stopped`, `Error`) + `validate_host_msg` (`L158-178`) and `validate_guest_msg` (`L183-194`).
- **Stage B (`crates/capsem-agent/src/{control_reader,control_writer,shutdown}.rs`, `331 + 325 + 148 = 804` LoC + `73` LoC `control_writer/network.rs`)**:
  - **Live Bug `B5` (`control_reader.rs:161-162` & `control_writer.rs:86-87`)**: Both `exec_done` and `pending` (`PendingResponses`) enforce their `4,096`-entry cap with `if map.len() >= 4096 { map.clear(); }`. Inserting entry `4,096` wipes entries `0..4095` unconditionally — losing unacked responses `0..4095` across vsock reconnect (`pending_snapshot()`, `control_writer.rs:250`) and forgetting recent `exec_done` IDs (`control_reader.rs:118-130`, enabling duplicate execution on replay).
  - *TCB/dependency profile*: Stage B contains `6` `unsafe` `libc` calls (`ioctl(TIOCGPGRP)`/`kill` at `control_reader.rs:63-68`, `sync`/`open`/`ioctl(BLKFLSBUF)`/`fsync`/`close` at `control_reader.rs:277-297`, `shutdown` at `control_writer.rs:237-240`, `sync` at `shutdown.rs:142-144`) and `tokio::sync::{OwnedSemaphorePermit, Notify}` fields inside `Queued` (`control_writer.rs:33-34`), so Stage B should be factored into a pure ring/protocol core for verification.

#### Probe Artifacts & Results
- **Verus (`c07-vsock-control/vsock_control_verus.rs`)**: **`14 verified, 0 errors`** (`816 ms` total, `30 ms` SMT, `146,212` rlimit). Proves `HostState` strict DAG (`state_rank(from) < state_rank(to)`) + `Stopped` absorbing sink, `validate_guest_msg`/`validate_host_msg` phase isolation, constructive `B5` refutation (`theorem_b5_clear_drops_4095_vs_fifo_preserves`), repaired `4,096`-entry FIFO `exec_done` eviction preserving `4095`, and no-drop `pending_responses` backpressure (`admit_pending_no_drop` preserving all `4,096` unacked IDs).
- **Kani (`c07-vsock-control/kani-host-state/`)**:
  - `kani_c07_host_state_dag_and_sink`: **PASS** (`3/3` `cover!` `SATISFIED`, `0.62s`).
  - `kani_c07_message_phase_isolation`: **PASS** (`2/2` `cover!` `SATISFIED`). *Kani spec catch*: Kani rejected our initial `assert!(g_ok)` under `HostState::Running` in `0.22s` because `host_state.rs:185-190` intentionally rejects handshake-only `Ready` and `BootReady` once `Running` is reached!
- **Live Cargo (`live-capsem-bridge/tests/live_probes.rs`)**: `live_c07_host_state_machine_and_message_gate` and `live_c07_repro_b5_4096_clear_vs_fifo_ring` **PASS** against `c1018eacbcfb`.
- **Mutants Killed (`4/4`)**: `MV7_c07_stopped_to_running`, `MV8_c07_guest_file_handshake`, `MV9_c07_b5_keep_clear`, `MK5_c07_stopped_running`.

---

## 3. Surveyed Remainder Triage Against Live `c1018eacbcfb` (`C-02`, `C-03`, `C-09`, `C-10`, `S-11`, `S-12`)

Every remaining candidate from the Capsem pilot survey was audited directly against `c1018eacbcfb` for exact file LoC, `async`/`unsafe` counts, symbol lines, trait/crate blockers, and prover suitability:

| ID | `c1018eacbcfb` Files, LoC & Key Symbols Verified | Effect / Crate / Trait Blockers | Concrete Probe / Pilot Verdict & Prover Suitability |
| :--- | :--- | :--- | :--- |
| **C-02** | `capsem-config/src/security_rule_profile.rs` (`931` LoC vs `940` on `e4ff444`; `compile@L460`, `reject_user_corp_locks@L463`, `validate_priority_for_source@L747`), `resolver.rs` (`121` LoC; `resolve_settings@L15`, `resolve_value@L78`), `capsem-core/src/net/policy_config/builder.rs` (`386` LoC; `settings_to_guest_config@L27`, `compile_merged_security_rules@L242`) — **`1,438` LoC total** | `0` `unsafe`, `0` `async`. Blockers: `BTreeMap<String, _>` + `slice::sort_by` (`security_rule_profile.rs:492`), `serde`/`toml`/`serde-saphyr` deserializers, and `capsem-proto` `GuestConfig`. Direct Aeneas fails on `BTreeMap`/`String` unless extracted to a sorted-list slice (cf. Track 2: `29/89` `capsem-config` fns OK) | **HIGH ROI (Wave 2 Pure Bridge)** — **Pure Lean 4 + `10k proptest!` bridge** (composing directly with landed `C-01` & `starter-rule-decision`) or **Verus** (`0.8s`) for `BTreeMap` `by_rule_id` dominance (`corp_profile` overwrites `user_profile` at `builder.rs:265-267`) |
| **C-03** | `capsem-core/src/security_engine/rule_emission.rs` (`290` LoC; `emit_rule_rows@L109`, `plugin_execution_write@L252`), `security_engine/network.rs` (`486` LoC; `NetworkReport@L137`, `validate@L222`, `get@L316`) — **`776` LoC total** | `0` `unsafe`, `3` `async fn` (`rule_emission.rs` tail `futures::future::join_all` at `L169`), `DbWriter`, `Uuid::new_v4` (`L157`), `serde_json`. Lines `118-168` are already pure synchronous `Vec<WriteOp>` construction! Note Track 1 also flagged `rule_emission.rs:153,227` orphaned pending Ask risk | **HIGH ROI (Wave 2 Fast Win)** — Factor `L118-168` into `plan_rule_rows` (`fresh_ask_id`, `evidence_json` params) and prove `#203` + `NetworkReport` CEL non-interference in **Verus** (`<1s`) or **Pure Lean 4 + `proptest!`** |
| **C-09** | `security_engine/approval.rs` (`444` LoC; `ApprovalBroker@L70`, `reserve@L123`), `approval/enforcement.rs` (`198` LoC), `approval/client.rs` (`262` LoC), `ask_events.rs` (`119` LoC), `capsem-service/src/policy_mutation.rs` (`173` LoC; `PolicyMutationLock@L16`, `apply_policy_mutation@L65`) — **`1,196` LoC total** | `0` `unsafe`, **`13` `async fn`**, `std::sync::Mutex<State>`, `tokio::sync::{oneshot, watch, Mutex}` (`_guard: MutexGuard<'a, ()>` lifetime proof token in `PolicyMutation<'a>`), `ServiceState` off-worker blocking closure | **MEDIUM-HIGH ROI (Wave 2 Concurrency)** — **Verus** for synchronous `ApprovalBroker::State` `held_bytes` / `per_session` / `published` accounting invariants; **TLA+ / Lean 4 trace model** for `PolicyMutation` (`#202`) linearizability (skip Aeneas/Kani on `tokio::sync`) |
| **C-10** | `capsem-core/src/net/upstream_grant.rs` (`948` LoC; `ListenerLease@L98`, `UpstreamGrantClient@L111`), `upstream_grant/{approval,mcp}.rs` (`38 + 94` LoC), `container/seccomp.rs` (`220` LoC; `workload_seccomp@L79`, `socket_rules@L196`) — **`1,300` LoC total** | `0` `unsafe`, **`25` `async fn`** in `upstream_grant`, `capsem-foundation::DescriptorSender/Receiver` (`SCM_RIGHTS` FDs), `mpsc`/`oneshot`/`watch`, `serde_json` + `include_str!("seccomp/moby_default.json")` (`BLAKE3 = fb6eae60...`) | **SPLIT VERDICT** — **`seccomp.rs` (`220` LoC) is READY NOW** (executable **Lean 4** / **Z3** / **Verus** JSON-rule checker over vendored `moby_default.json`, confirming `SCMP_ARCH_X86`/`ARM` + `socketcall` + `NETLINK_NETFILTER` exclusion); **`upstream_grant` (`25` `async fn`) defer to Wave 2/3** protocol trace model + **Verus** linear `ListenerLease` drop |
| **S-11** | `capsem-network/src/{switch.rs (177), frames.rs (48)}` (`route@L127`), `capsem-gateway/src/{auth.rs (300), cors.rs (58)}` (`token_matches@L186`, `request_names_loopback_host@L199`), `capsem-guard/src/lib.rs` (`276` LoC; `parent_is_expected@L92`) — **`859` LoC total** | `0` `unsafe`, `4` `async fn` (`frames.rs`, `auth.rs` middleware). `switch.rs` uses `HashMap<Mac, P>` (easily parameterized as fixed array for Kani); `auth.rs` calls `http::uri::Authority::parse` & `capsem_crypto::secrets::constant_time_eq` (`subtle`); `capsem-guard` uses `flock`/`getppid` | **FAST KANI WIN (`0.5–1d`)** — **Kani `0.68.0`** directly verifies `switch::Table::route` port security (VLAN/MAC/ARP/IPv4 checks, documenting unchecked IPv6 `0x86DD` boundary at `L17`), `constant_time_eq` XOR fold + `@`/whitespace `Host` rejection, and `parent_is_expected` (`0`, `1` rejected) |
| **S-12** | `mitm_proxy/mcp_frame.rs` (`909`) + `mcp_frame/{dispatch.rs (83), memory.rs (53), wire.rs (265)}` (`read_next_frame@L47`, `send_response@L26`), `capsem-mcp-aggregator/src/{runtime.rs (439), server_manager.rs (898)}` (`write_bounded_response@L37`, `run@L67`) — **`2,647` LoC total** | `0` `unsafe` (in these files), **`28` `async fn`**, `tokio::sync::{mpsc(256), RwLock}`, `JoinSet`, `rmp-serde` MsgPack + `serde_json`, `PreparedMcpWorker` child confinement IPC | **DEFER TO WAVE 3** — Too large & Tokio-heavy for direct Rust verification; probe later with **Lean 4 / Verus** abstract request-ID bijection + frame-cap fallback (`write_bounded_response` `AggregatorFrameTooLarge -> Error`) state model |

*(Note: minor LoC drift confirmed between `c1018eacbcfb` and the earlier local `main = e4ff44402aed`: `security_rule_profile.rs` is `931` vs. `940` LoC and `telemetry_hook.rs` is `895` vs. `963` LoC; all other targeted files match line counts identically.)*

---

## 4. Reproducibility, Measurements & Source Pins

Run with Verus `0.2026.11.21` + Kani `0.68.0` and `$CAPSEM_ROOT` set (isolated cache `~/.cache/fv-probes/remaining-candidates/`, never modifying any shared host Cargo target cache or `/tmp` Cargo dirs):

```bash
./probes/remaining-candidates/scripts/check.sh
```

### Observed Verification Output Summary
- **`[1/5]` TCB & Hygiene Audit**: `0` `assume(`, `admit(`, `external_body`, `external_fn_specification`, `unsafe`, `todo!`/`unimplemented!` across all 3 Verus modules (`dns_egress_verus.rs`, `decompression_verus.rs`, `vsock_control_verus.rs`).
- **`[2/5]` Verus `0.2026.11.21.2c79db6`**:
  - `c05-dns-egress/dns_egress_verus.rs`: **`13 verified, 0 errors`** (`792 ms` wall, `18 ms` SMT, `80,072` rlimit).
  - `c06-mitm-decompression/decompression_verus.rs`: **`13 verified, 0 errors`** (`731 ms` wall, `20 ms` SMT, `113,695` rlimit).
  - `c07-vsock-control/vsock_control_verus.rs`: **`14 verified, 0 errors`** (`816 ms` wall, `30 ms` SMT, `146,212` rlimit).
  - Seeded Verus mutants killed: **`9/9`** (`MV1_c05_cross_family`, `MV2_c05_cache_before_sec`, `MV3_c05_cache_servfail`, `MV4_c06_unbounded_hdr`, `MV5_c06_latch_stream_end`, `MV6_c06_cap_off_by_one`, `MV7_c07_stopped_to_running`, `MV8_c07_guest_file_handshake`, `MV9_c07_b5_keep_clear`).
- **`[3/5]` Kani `0.68.0` (`CBMC 6.11.0`)**:
  - **`7/7` harnesses `VERIFICATION:- SUCCESSFUL`**, **`23/23` `kani::cover!` witnesses `SATISFIED`**, `0` `UNSATISFIABLE` (`3` in C-05 [`7` covers], `2` in C-06 [`11` covers], `2` in C-07 [`5` covers]).
  - Seeded Kani mutants killed: **`5/5`** (`MK1_c05_cross_family`, `MK2_c05_skip_qr`, `MK3_c06_fextra_oob`, `MK4_c06_cap_off_by_one`, `MK5_c07_stopped_running`).
- **`[4/5]` Live `c1018eacbcfb` Cargo & Differential Bridge**:
  - `kani-egress` unit tests: **`2/2` passed, `0` failed, `0` ignored**.
  - `remaining-candidates-live-bridge` (`live_probes.rs` linked directly to unmodified `capsem-core` + `capsem-proto` at `c1018eacbcfb`): **`7/7` passed, `0` failed, `0` ignored** (covering `C-05` redirect filtering & trailing-dot policy, `C-06` live `B2a` & `B2b` + UTF-8 chunking, `C-07` live `HostStateMachine` & `B5` `4096`-`.clear()` vs. FIFO ring).
- **`[5/5]` `c1018eacbcfb` Source SHA-256 Pins**:
  - `crates/capsem-core/src/net/parsers/dns_parser.rs` (`179` LoC): `6637c3b74814feb5a5007e94b9be65fbdf4183db71cf9e86edca35e5b3241c15`
  - `crates/capsem-core/src/net/mitm_proxy/decompression_hook.rs` (`302` LoC): `aa4a60974d5cfd69408e63b779d950f9d95567ae2ced96b82cbf676394992cfd`
  - `crates/capsem-core/src/host_state.rs` (`201` LoC): `fab11aedbd836260da8f508a7238f51b1f6ae4b5211c3d7cee74dc1b37b88bd7`
  - `crates/capsem-agent/src/control_reader.rs` (`331` LoC): `d4b6bf1990686b0e0091e22251e032aa67afdf538e7a2ae4894ec8e081c19140`
