# Capsem L2 Switch Formal Verification Pilot (`capsem-network::switch` & `capsem-router::switch`)

## 1. Executive Summary

`capsem-network::switch::Table` (`crates/capsem-network/src/switch.rs`, `177` LoC, `0` `async fn`) and its confined companion wrapper `capsem-router::switch` (`crates/capsem-router/src/switch.rs`, `361` LoC) implement Capsem's per-network Layer-2 Ethernet switch and port-security filter across private microVM networks. Because the entire data-plane routing and port-security logic sits in a pure synchronous 177-LoC core separated from Tokio socket I/O, it admits **zero-TCB unbounded SMT verification in Verus** (`0` `external_body`, `0` `assume`, `0` `unsafe`) alongside **bit-exact Kani bounded model checking** and **live `proptest!` differential grounding** against unmodified upstream `capsem` (`c1018eacbcfb1d`).

### Live Verification Scorecard (`scripts/check.sh`, `0` skipped tests)

| Stage | Tool / Gate | Result | Wall Time |
| :--- | :--- | :--- | :--- |
| **[1/6] Hygiene & TCB Audit** | `scripts/audit_tcb.py` | **0-LoC Verus TCB** (`0` `assume`/`admit`/`external_body`/`unsafe`/`todo!` across `1,387` LoC); `0` `unsafe` + `4` bounded-domain `kani::assume` calls across `665` LoC in `kani-harnesses` | `< 1s` |
| **[2/6] Unbounded Verus Proofs** | Verus `0.2026.11.21` (`--triggers-mode silent`) | **`72 verified, 0 errors`** across `spec.rs`, `switch_model.rs`, `router_control.rs` | `5.37s` (`3.57s` SMT) |
| **[3/6] Bounded Kani Proofs** | Kani `0.68.0` / CBMC `6.11.0` | **`4/4` harnesses PASS**, **`16/16` `kani::cover!` `SATISFIED`**, `0` `UNSATISFIABLE`; `1/1` unit smoke test | `0.29s–14.27s` / harness |
| **[4/6] Seeded Semantic Mutants** | `6` Verus + `5` Kani mutants | **`11/11` KILLED** (`6/6` Verus `71 verified, 1 errors`; `5/5` Kani `VERIFICATION:- FAILED`) | `~45s` |
| **[5/6] Live Differential Grounding** | `cargo test` + `proptest!` vs. unmodified `c1018eacbcfb1d` | **`4/4` tests PASS** (`3` SHA-256 source pins, `5`-case boundary matrix, `8,192` random cases, **`0` discrepancies**, `0` skipped) | `0.38s` (test) |
| **[6/6] Unmodified Upstream Tests** | `cargo test --locked -p capsem-network` & `-p capsem-router switch::tests::` | **`24/24` `capsem-network` + `13/13` `capsem-router` PASS** (`0` failed, `0` ignored) | `0.33s` (test) |

---

## 2. Proved Properties

### A. Data-Plane Port Security & Isolation (`capsem-network::switch::Table`, `verus/switch_model.rs` & `kani-harnesses`)

1. **Unbounded panic-freedom**: `Table::route(&self, own, frame)` never panics for arbitrary `frame: &[u8]` of any length (`0..=usize::MAX` in Verus; `0..=40` byte-exact in Kani) and arbitrary contents.
2. **Exact specification equivalence**: Executable `Table::route` equals the declarative reference function `spec_route(self@, own, frame@)` for every table, station, and frame.
3. **Complete port security (`theorem_routed_implies_port_security` & `kani_route_panic_free_and_port_security`)**: Any frame returning `Route::Unicast(_)` or `Route::Flood` is guaranteed to satisfy all of:
   - `frame.len() >= 14` (Ethernet II header complete);
   - `frame[6..12] == own.mac` (L2 source MAC matches leased port MAC);
   - ethertype $\notin \{\text{0x8100}, \text{0x88a8}\}$ (802.1Q VLAN and 802.1ad QinQ tags always drop with `DropReason::SourceAddress`);
   - if ethertype is ARP (`0x0806`): `frame.len() >= 32`, sender hardware address `frame[22..28] == own.mac`, and sender protocol address `frame[28..32] == own.address`;
   - if ethertype is IPv4 (`0x0800`): `frame.len() >= 30` and IPv4 source `frame[26..30] == own.address`.
4. **Isolation & forwarding (`theorem_unicast_isolation`, `theorem_unplug_blocks_unicast`, `Table::others`, `kani_route_isolation_and_others_exclusion`)**:
   - `Route::Unicast(p)` only targets a plugged non-group destination MAC `dest != own.mac`.
   - Self-addressed unicast frames (`dest == own.mac` with group bit `0`) and unplugged unicast destinations are always dropped (`DropReason::Unknown`).
   - `unplug(mac)` immediately removes `mac` so subsequent unicast frames to it drop.
   - `Table::others(&own.mac)` never yields `own.mac` and yields every other plugged port without duplicates.
5. **Station MAC derivation (`capsem_proto::privatelink::mac_of`)**:
   - `mac_of(addr) = [0x02, 0xca, a, b, c, d]` is proved **injective** (`mac_of(a) == mac_of(b) ==> a == b`), **always unicast** (`mac[0] & 1 == 0`), and **always locally administered** (`mac[0] & 2 == 2`).

### B. Control-Plane & Concurrency Invariants (`capsem-router::switch`, `verus/router_control.rs` & `kani-harnesses`)

1. **`port_id` / `port_generation` / `port_address` bijection**: `(u64::from(gen) << 32) | u64::from(addr.to_bits())` round-trips losslessly and is injective over `(u32, [u8; 4])`.
2. **`Storm::allow` broadcast cap (`1024/s`)**: Proved that `saturating_add(1)` prevents `u32` wraparound back below `1024` even at `u32::MAX` (`theorem_storm_saturates_no_wraparound`, `kani::cover! "storm_u32_max_saturates"`).
3. **`Ports` generation & limit state machine**:
   - Stale generations (`gen <= newest`) are always refused.
   - Inductive invariant `plugged ⊆ ports` proves `state.ports.len() - usize::from(replaced.is_some())` (`crates/capsem-router/src/switch.rs:274`) **never underflows**.
   - Inductive upper bound proves `ports.len() <= limit + 1` across all sequences of `plug`, `unplug`, and `complete`.
4. **`Published` (`RwLock` + `AtomicU64(Ordering::Relaxed)`) memory-ordering analysis**:
   - Proved (`theorem_published_relaxed_sound_with_rwlock`) that `Published::publish` / `Published::refresh` is **sound under the C++11/Rust memory model** even with `Ordering::Relaxed` on `version`, because `RwLock` imposes mutual exclusion between writer and reader (`W_unlock(Release) -sw-> R_lock(Acquire)` or `R_unlock(Release) -sw-> W_lock(Acquire)`), and Read-Write Coherence (CoRW) forbids `version.load(Relaxed)` from reading a write that happens-after it.

---

## 3. Audited Boundary Edge Cases (No Security Bugs Found)

Every audited boundary behavior was either confirmed sound or constructively witnessed in Verus/Kani and matched against live `capsem-network`:

| # | Location | Edge Case | Verdict & Analysis |
| :--- | :--- | :--- | :--- |
| **1** | `capsem-network/src/switch.rs:30-31, 135` | Non-standard / legacy VLAN ethertypes (`0x9100`, `0x9200`) and 802.3 LLC/SNAP | **Intended / Safe on Linux guests.** `witness_legacy_vlan_0x9100_passes` confirms `0x9100` passes when `src_mac == own.mac`. Linux's `eth_type_vlan()` only strips `0x8100` (`ETH_P_8021Q`) and `0x88a8` (`ETH_P_8021AD`), so standard guest kernels do not parse `0x9100` as VLAN-tagged IPv4/ARP. |
| **2** | `capsem-network/src/switch.rs:145-150` | IPv6 (`0x86dd`) and non-IPv4/ARP ethertypes | **Intended by design.** Explicitly documented (*"Other ethertypes cross unchecked"*) and unit-tested (`untagged_ethertypes_cross_after_source_checks`); `witness_ipv6_0x86dd_passes_with_src_mac_only` records that IPv6 gets L2 source-MAC enforcement only (no NDP/IPv6 source-address check). `capsem-agent/src/tun_pump.rs` configures IPv4 via `SIOCSIFADDR` without disabling IPv6 on `cable<N>`, which matches the documented trust model (*"The switch is a network, not a security boundary"*). |
| **3** | `capsem-network/src/switch.rs:138-156` | Truncated ARP frames (`28 <= len < 32`) | **Safe & deterministic.** `ARP_SENDER_HARDWARE` (`22..28`) is checked before `ARP_SENDER` (`28..32`), so a 29-byte ARP frame with spoofed `sha` drops as `DropReason::SourceMac` while valid `sha` drops as `DropReason::Short` (never routed). Verified in `rust-grounding` and Kani. |
| **4** | `capsem-network/src/switch.rs:157-164` | Multicast / group `own.mac` (`own.mac[0] & 1 == 1`) | **Safe in `capsem-router`; API nuance in `capsem-network`.** `witness_multicast_own_mac_floods_on_self_dest` shows that if a caller manually builds a `Station` with a group MAC and sends to `dest == own.mac`, `Table::route` returns `Route::Flood` before reaching `*destination != own.mac` (while `others(&own.mac)` still excludes `own.mac`). In `capsem-router`, `mac_of(addr)` sets byte 0 to `0x02`, statically precluding group MACs. |
| **5** | `capsem-router/src/switch.rs:49-62` | `Published::version` using `Ordering::Relaxed` alongside `RwLock` | **Sound today; fragile under future refactoring.** Soundness relies on `RwLock`'s mutual exclusion (`R_unlock -sw-> W_lock`) plus CoRW (`theorem_published_relaxed_sound_with_rwlock`). `witness_lockfree_relaxed_allows_stale_table` proves that swapping `RwLock` for a lock-free reader without upgrading `version` to `Release`/`Acquire` would admit stale `(version=1, table=T0)` reads on weak-memory CPUs (ARM64). |
| **6** | `capsem-router/src/switch.rs:78-92, 273-286` | `Storm` 2× window burst & `Ports` `limit + 1` replacement overshoot | **Bounded & benign.** Fixed-window `Storm` allows up to `2 * BROADCASTS_PER_SECOND` (`2048`) across a 1-second boundary (`witness_storm_fixed_window_2x_boundary_burst`, already acknowledged by upstream test `a_broadcast_storm_is_capped_and_counted`). On hot replacement at `ports.len() == limit`, `ports.len() - usize::from(replaced.is_some()) < limit` admits the new port before the replaced job exits (`witness_ports_limit_plus_one_overshoot`), briefly reaching `limit + 1` live+closing entries (proved strictly `<= limit + 1`, never unbounded, never underflowing). |

---

## 4. Seeded Semantic Mutant Gate (`11/11` Killed)

| ID | Engine | Seeded Fault | Outcome |
| :--- | :--- | :--- | :--- |
| `M1_skip_source_mac` | Verus | Omit `frame[6..12] != own.mac` check | **KILLED** (`71 verified, 1 errors`) |
| `M2_allow_vlan_8100` | Verus | Allow 802.1Q VLAN `0x8100` | **KILLED** (`71 verified, 1 errors`) |
| `M3_skip_arp_sha` | Verus | Omit ARP sender hardware address check | **KILLED** (`71 verified, 1 errors`) |
| `M4_skip_arp_spa` | Verus | Omit ARP sender protocol address check | **KILLED** (`71 verified, 1 errors`) |
| `M5_skip_ipv4_src` | Verus | Omit IPv4 source address check | **KILLED** (`71 verified, 1 errors`) |
| `M6_allow_self_unicast` | Verus | Omit `destination != own.mac` self-delivery check | **KILLED** (`71 verified, 1 errors`) |
| `KM1` | Kani | Omit L2 source MAC check | **KILLED** (`VERIFICATION:- FAILED`) |
| `KM2` | Kani | Allow 802.1ad QinQ `0x88a8` | **KILLED** (`VERIFICATION:- FAILED`) |
| `KM3` | Kani | Omit ARP `sha` check | **KILLED** (`VERIFICATION:- FAILED`) |
| `KM4` | Kani | Omit IPv4 source IP check | **KILLED** (`VERIFICATION:- FAILED`) |
| `KM5` | Kani | Omit unicast self-delivery check | **KILLED** (`VERIFICATION:- FAILED`) |

---

## 5. Reproducibility

```bash
CAPSEM_REPO=/path/to/capsem ./pilots/capsem-network-switch/scripts/check.sh
```

The script leaves the sibling `capsem` checkout untouched (using a temporary detached git worktree at `c1018eacbcfb1d`) and stores all Cargo target directories on disk under `~/.cache/fv-pilots/capsem-network-switch/cache/`.
