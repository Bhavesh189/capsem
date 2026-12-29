// Copyright 2026 Google LLC
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Control-plane verification models for `crates/capsem-router/src/switch.rs`:
//!   1. `port_id` / `port_generation` / `port_address` lossless bijection.
//!   2. `Storm::allow` broadcast cap (`1024/s`, `saturating_add` overflow safety,
//!      plus constructive witness of the fixed-window 2x boundary burst).
//!   3. `Ports` state machine: monotonic generation check, `plugged <= ports`
//!      invariant proving `ports.len() - usize::from(replaced.is_some())` never
//!      underflows, constructive witness of the `limit + 1` replacement overshoot,
//!      and inductive upper bound `ports.len() <= limit + 1`.
//!   4. `Published` (`RwLock` + `AtomicU64(Ordering::Relaxed)`) C++11/Rust memory-
//!      ordering soundness proof + lock-free counterexample witness.
//!
//! Zero TCB: ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe`.

use vstd::prelude::*;
use crate::spec::*;

verus! {

// ============================================================================
// 1. `port_id` / `port_generation` / `port_address` Bijection
// ============================================================================

pub fn port_id(generation: u32, address_bits: u32) -> (id: u64)
    ensures
        ((id >> 32u64) as u32) == generation,
        (id as u32) == address_bits,
{
    let id = ((generation as u64) << 32u64) | (address_bits as u64);
    assert((((generation as u64) << 32u64) | (address_bits as u64)) >> 32u64 == (generation as u64))
        by (bit_vector);
    assert(((((generation as u64) << 32u64) | (address_bits as u64)) as u32) == address_bits)
        by (bit_vector);
    id
}

pub fn port_generation(id: u64) -> (gen: u32)
    ensures gen == ((id >> 32u64) as u32)
{
    (id >> 32u64) as u32
}

pub fn port_address_bits(id: u64) -> (addr: u32)
    ensures addr == (id as u32)
{
    id as u32
}

pub proof fn lemma_port_id_injective(g1: u32, a1: u32, g2: u32, a2: u32)
    requires (((g1 as u64) << 32u64) | (a1 as u64)) == (((g2 as u64) << 32u64) | (a2 as u64))
    ensures g1 == g2 && a1 == a2
{
    assert(
        (((g1 as u64) << 32u64) | (a1 as u64)) == (((g2 as u64) << 32u64) | (a2 as u64))
            ==> g1 == g2 && a1 == a2
    ) by (bit_vector);
}

// ============================================================================
// 2. `Storm` Broadcast Rate Limiter (Fixed 1-Second Window, `1024/s`)
// ============================================================================

pub struct Storm {
    pub window_ms: u64,
    pub floods: u32,
}

impl Storm {
    pub open spec fn spec_allow_result(self, now_ms: u64) -> (bool, Storm) {
        if now_ms >= self.window_ms && now_ms - self.window_ms >= 1000 {
            let next_floods: u32 = 1;
            (next_floods <= BROADCASTS_PER_SECOND, Storm { window_ms: now_ms, floods: next_floods })
        } else {
            let next_floods: u32 = if self.floods == u32::MAX { u32::MAX } else { (self.floods + 1) as u32 };
            (next_floods <= BROADCASTS_PER_SECOND, Storm { window_ms: self.window_ms, floods: next_floods })
        }
    }

    pub fn allow(&mut self, now_ms: u64) -> (allowed: bool)
        requires now_ms >= old(self).window_ms
        ensures
            (allowed, *final(self)) == old(self).spec_allow_result(now_ms),
            final(self).floods >= 1,
            allowed <==> final(self).floods <= BROADCASTS_PER_SECOND,
    {
        if now_ms - self.window_ms >= 1000 {
            self.window_ms = now_ms;
            self.floods = 0;
        }
        self.floods = self.floods.saturating_add(1);
        self.floods <= BROADCASTS_PER_SECOND
    }
}

/// Saturation safety: once `floods >= BROADCASTS_PER_SECOND` within the same
/// 1-second window, `allow()` stays `false` forever (even at `u32::MAX`) and
/// never wraps around to re-enable flooding.
pub proof fn theorem_storm_saturates_no_wraparound(s: Storm, now_ms: u64)
    requires
        now_ms >= s.window_ms,
        now_ms - s.window_ms < 1000,
        s.floods >= BROADCASTS_PER_SECOND,
    ensures
        !s.spec_allow_result(now_ms).0,
        s.spec_allow_result(now_ms).1.floods >= BROADCASTS_PER_SECOND,
{}

/// Constructive witness of fixed-window 2x boundary burst: after 1024 allowed
/// floods at `t = 999 ms`, the very next millisecond (`t = 1000 ms`) resets the
/// window and admits another 1024 floods (2048 floods within 2 ms).
pub proof fn witness_storm_fixed_window_2x_boundary_burst()
    ensures ({
        let at_999 = Storm { window_ms: 0, floods: 1023 };
        let (allow_1024th, s_after_999) = at_999.spec_allow_result(999);
        let (deny_1025th, _) = s_after_999.spec_allow_result(999);
        let (allow_at_1000, s_at_1000) = s_after_999.spec_allow_result(1000);
        allow_1024th && !deny_1025th && allow_at_1000 && s_at_1000.floods == 1
    })
{}

// ============================================================================
// 3. `Ports` Control-Plane State Machine (Limit, Generations, Overshoot Bound)
// ============================================================================

/// Abstract state of `capsem_router::switch::Ports`.
pub struct PortsState {
    pub limit: nat,
    /// Active + closing port IDs -> MAC.
    pub ports: Map<u64, Mac>,
    /// Currently routed MAC -> port ID.
    pub plugged: Map<Mac, u64>,
    /// Newest accepted generation per MAC.
    pub generations: Map<Mac, u32>,
}

impl PortsState {
    pub open spec fn well_formed(self) -> bool {
        // Every plugged port is tracked in `ports` with matching MAC.
        (forall|m: Mac| self.plugged.dom().contains(m) ==> (
                self.ports.dom().contains(self.plugged[m])
                    && self.ports[self.plugged[m]] == m
            ))
            // `plugged` is injective on port IDs (since `ports[port] == m`).
            && (forall|m1: Mac, m2: Mac|
                self.plugged.dom().contains(m1)
                    && self.plugged.dom().contains(m2)
                    && self.plugged[m1] == self.plugged[m2]
                ==> m1 == m2)
            // Every tracked port's MAC has a recorded generation >= port's generation.
            && (forall|p: u64| self.ports.dom().contains(p) ==> (
                self.generations.dom().contains(self.ports[p])
                    && ((p >> 32u64) as u32) <= self.generations[self.ports[p]]
            ))
            // Replacement at `ports.len() == limit` can overshoot by at most +1.
            && self.ports.dom().len() <= self.limit + 1
    }

    pub open spec fn init(limit: nat) -> Self {
        PortsState {
            limit,
            ports: Map::empty(),
            plugged: Map::empty(),
            generations: Map::empty(),
        }
    }

    pub open spec fn can_plug(self, port: u64, mac: Mac) -> bool {
        let generation = (port >> 32u64) as u32;
        let stale = self.generations.dom().contains(mac) && generation <= self.generations[mac];
        let replaced_some = self.plugged.dom().contains(mac);
        let effective_len: int = self.ports.dom().len() as int - if replaced_some { 1int } else { 0int };
        !stale && effective_len < self.limit as int
    }

    pub open spec fn step_plug(self, port: u64, mac: Mac) -> Self {
        if !self.can_plug(port, mac) {
            self
        } else {
            let generation = (port >> 32u64) as u32;
            PortsState {
                limit: self.limit,
                ports: self.ports.insert(port, mac),
                plugged: self.plugged.insert(mac, port),
                generations: self.generations.insert(mac, generation),
            }
        }
    }

    pub open spec fn step_unplug(self, port: u64) -> Self {
        if !self.ports.dom().contains(port) {
            self
        } else {
            let mac = self.ports[port];
            let new_plugged = if self.plugged.dom().contains(mac) && self.plugged[mac] == port {
                self.plugged.remove(mac)
            } else {
                self.plugged
            };
            PortsState {
                limit: self.limit,
                ports: self.ports, // Stays in `ports` until job finishes!
                plugged: new_plugged,
                generations: self.generations,
            }
        }
    }

    pub open spec fn step_complete(self, port: u64) -> Self {
        if !self.ports.dom().contains(port) {
            self
        } else {
            let mac = self.ports[port];
            let new_plugged = if self.plugged.dom().contains(mac) && self.plugged[mac] == port {
                self.plugged.remove(mac)
            } else {
                self.plugged
            };
            PortsState {
                limit: self.limit,
                ports: self.ports.remove(port),
                plugged: new_plugged,
                generations: self.generations,
            }
        }
    }
}

/// Proves `state.ports.len() - usize::from(replaced.is_some())` in
/// `capsem-router/src/switch.rs:274` can NEVER underflow when `well_formed`.
pub proof fn theorem_ports_subtraction_never_underflows(s: PortsState, mac: Mac)
    requires
        s.well_formed(),
        s.plugged.dom().contains(mac),
    ensures
        s.ports.dom().len() >= 1
{
    let p = s.plugged[mac];
    assert(s.ports.dom().contains(p));
    assert(s.ports.dom().remove(p).len() + 1 == s.ports.dom().len());
}

/// Inductive preservation of `PortsState::well_formed` across `init`, `plug`,
/// `unplug`, and `complete` — including the tight upper bound `ports.len() <= limit + 1`.
pub proof fn theorem_ports_init_wf(limit: nat)
    ensures
        PortsState::init(limit).well_formed(),
        ports_mac_consistent(PortsState::init(limit)),
{
    assert(Map::<u64, Mac>::empty().dom() =~= Set::empty());
    assert(Map::<Mac, u64>::empty().dom() =~= Set::empty());
}

/// Strengthened invariant matching `capsem-router/src/switch.rs:266-267`: every
/// `port` in `ports` maps to `mac_of(port_address(port))`.
pub open spec fn spec_port_mac(port: u64) -> Mac {
    let bits = port as u32;
    spec_mac_of(Ipv4 {
        a: ((bits >> 24u32) & 0xffu32) as u8,
        b: ((bits >> 16u32) & 0xffu32) as u8,
        c: ((bits >> 8u32) & 0xffu32) as u8,
        d: (bits & 0xffu32) as u8,
    })
}

pub open spec fn ports_mac_consistent(s: PortsState) -> bool {
    forall|p: u64| s.ports.dom().contains(p) ==> s.ports[p] == spec_port_mac(p)
}

pub proof fn theorem_ports_plug_consistent_preserves_wf(s: PortsState, port: u64)
    requires
        s.well_formed(),
        ports_mac_consistent(s),
    ensures
        s.step_plug(port, spec_port_mac(port)).well_formed(),
        ports_mac_consistent(s.step_plug(port, spec_port_mac(port))),
{
    let mac = spec_port_mac(port);
    if s.can_plug(port, mac) {
        let next = s.step_plug(port, mac);
        let generation = (port >> 32u64) as u32;
        assert(!s.ports.dom().contains(port)) by {
            if s.ports.dom().contains(port) {
                assert(s.ports[port] == mac);
                assert(s.generations.dom().contains(mac));
                assert(generation <= s.generations[mac]);
            }
        };
        assert(next.ports.dom() =~= s.ports.dom().insert(port));
        assert(next.plugged.dom() =~= s.plugged.dom().insert(mac));
        if s.plugged.dom().contains(mac) {
            assert(s.ports.dom().len() <= s.limit);
        } else {
            assert(s.ports.dom().len() < s.limit);
        }
        assert(next.ports.dom().len() <= s.limit + 1);
    }
}

pub proof fn theorem_ports_unplug_preserves_wf(s: PortsState, port: u64)
    requires
        s.well_formed(),
        ports_mac_consistent(s),
    ensures
        s.step_unplug(port).well_formed(),
        ports_mac_consistent(s.step_unplug(port)),
{}

pub proof fn theorem_ports_complete_preserves_wf(s: PortsState, port: u64)
    requires
        s.well_formed(),
        ports_mac_consistent(s),
    ensures
        s.step_complete(port).well_formed(),
        ports_mac_consistent(s.step_complete(port)),
{
    if s.ports.dom().contains(port) {
        let next = s.step_complete(port);
        assert(next.ports.dom() =~= s.ports.dom().remove(port));
        assert(next.ports.dom().len() <= s.ports.dom().len());
    }
}

/// Constructive witness of the `limit + 1` replacement overshoot in
/// `crates/capsem-router/src/switch.rs:274`: with `limit == 1`, plugging
/// `(gen=1, A)` fills `ports` to `1`, and replacing with `(gen=2, A)` before
/// `(gen=1, A)`'s job closes is ADMITTED and leaves `ports.len() == 2 == limit + 1`.
/// A subsequent replacement `(gen=3, A)` before `(gen=1, A)` finishes is REFUSED.
pub proof fn witness_ports_limit_plus_one_overshoot()
    ensures ({
        let a_bits: u32 = 0x0a80_0002u32; // 10.128.0.2
        let p1: u64 = (1u64 << 32u64) | (a_bits as u64);
        let p2: u64 = (2u64 << 32u64) | (a_bits as u64);
        let p3: u64 = (3u64 << 32u64) | (a_bits as u64);
        let mac = spec_port_mac(p1);
        let s0 = PortsState::init(1);
        let s1 = s0.step_plug(p1, mac);
        let s2 = s1.step_plug(p2, mac);
        s0.can_plug(p1, mac)
            && s1.ports.dom().len() == 1
            && s1.can_plug(p2, mac)
            && s2.ports.dom().len() == 2
            && !s2.can_plug(p3, mac)
    })
{
    let a_bits: u32 = 0x0a80_0002u32;
    let p1: u64 = (1u64 << 32u64) | (a_bits as u64);
    let p2: u64 = (2u64 << 32u64) | (a_bits as u64);
    let p3: u64 = (3u64 << 32u64) | (a_bits as u64);
    assert(((1u64 << 32u64) | (0x0a80_0002u32 as u64)) != ((2u64 << 32u64) | (0x0a80_0002u32 as u64))) by (bit_vector);
    assert(((((1u64 << 32u64) | (0x0a80_0002u32 as u64)) >> 32u64) as u32) == 1u32) by (bit_vector);
    assert(((((2u64 << 32u64) | (0x0a80_0002u32 as u64)) >> 32u64) as u32) == 2u32) by (bit_vector);
    assert(((((3u64 << 32u64) | (0x0a80_0002u32 as u64)) >> 32u64) as u32) == 3u32) by (bit_vector);
    assert(
        ((((1u64 << 32u64) | (0x0a80_0002u32 as u64)) as u32) == 0x0a80_0002u32)
            && ((((2u64 << 32u64) | (0x0a80_0002u32 as u64)) as u32) == 0x0a80_0002u32)
            && ((((3u64 << 32u64) | (0x0a80_0002u32 as u64)) as u32) == 0x0a80_0002u32)
    ) by (bit_vector);
    let mac = spec_port_mac(p1);
    let s0 = PortsState::init(1);
    assert(s0.ports.dom() =~= Set::empty());
    let s1 = s0.step_plug(p1, mac);
    assert(s1.ports.dom() =~= Set::empty().insert(p1));
    assert(s1.ports.dom().len() == 1);
    let s2 = s1.step_plug(p2, mac);
    assert(s2.ports.dom() =~= s1.ports.dom().insert(p2));
    assert(!s1.ports.dom().contains(p2));
    assert(s2.ports.dom().len() == 2);
}

// ============================================================================
// 4. `Published` Memory-Ordering Model (`RwLock` + `AtomicU64(Relaxed)`)
// ============================================================================

/// Abstract execution of one `publish(T1)` (`RwLock::write(T1); version.fetch_add(1, Relaxed)`)
/// concurrent with one `refresh()` (`v = version.load(Relaxed); if v != 0 { read(table) }`).
pub struct PublishedExec {
    /// Did `refresh`'s `version.load(Relaxed)` observe `W4` (`version == 1`)?
    pub r_reads_new_version: bool,
    /// Relative order of `RwLock` critical sections (total due to `RwLock` mutual exclusion):
    /// `true` iff Writer's `W_unlock(Release) -sw-> R_lock(Acquire)`;
    /// `false` iff Reader's `R_unlock(Release) -sw-> W_lock(Acquire)`.
    pub writer_lock_before_reader_lock: bool,
    /// Table snapshot observed by Reader (`0` = stale `T0`, `1` = new `T1`).
    pub observed_table_ver: nat,
}

/// C++11 / Rust memory-model admissibility axioms for `Published` with `RwLock`:
///   - Axiom 1 (RwLock write-to-read visibility): if `W_unlock -sw-> R_lock`, then
///     `W_write_table -hb-> R_read_table`, so `observed_table_ver >= 1`.
///   - Axiom 2 (CoRW / Write-Read coherence): if `R_unlock -sw-> W_lock`, then
///     `R_load_version -sb-> R_unlock -sw-> W_lock -sb-> W_fetch_add`, hence
///     `R_load_version -hb-> W_fetch_add`, which forbids `R_load_version` from
///     reading from `W_fetch_add` (`!r_reads_new_version`).
pub open spec fn spec_published_rwlock_admissible(e: PublishedExec) -> bool {
    (e.writer_lock_before_reader_lock ==> e.observed_table_ver >= 1)
        && (!e.writer_lock_before_reader_lock ==> !e.r_reads_new_version)
}

/// Soundness theorem: under C++11/Rust with `RwLock` mutual exclusion, even
/// though `Published::version` uses `Ordering::Relaxed`, a reader that sees the
/// new version ALWAYS observes a table at least that new (`observed_table_ver >= 1`).
pub proof fn theorem_published_relaxed_sound_with_rwlock(e: PublishedExec)
    requires
        spec_published_rwlock_admissible(e),
        e.r_reads_new_version,
    ensures
        e.observed_table_ver >= 1
{}

/// Fragility counterexample: if `table` were refactored to a non-mutually-exclusive
/// lock-free read (dropping the `R_unlock -sw-> W_lock` edge while keeping
/// `Ordering::Relaxed` on `version`), observing `(version == 1, table == T0)`
/// becomes admissible under weak memory (ARM64 / C++11).
pub open spec fn spec_published_lockfree_relaxed_admissible(e: PublishedExec) -> bool {
    // Only `W_write -hb-> R_read` forces `observed_table_ver >= 1`; without `RwLock`
    // mutual exclusion or `Release`/`Acquire` on `version`, CoRW no longer rules out
    // `r_reads_new_version && !writer_lock_before_reader_lock`.
    e.writer_lock_before_reader_lock ==> e.observed_table_ver >= 1
}

pub proof fn witness_lockfree_relaxed_allows_stale_table()
    ensures ({
        let bad = PublishedExec {
            r_reads_new_version: true,
            writer_lock_before_reader_lock: false,
            observed_table_ver: 0,
        };
        spec_published_lockfree_relaxed_admissible(bad)
            && bad.r_reads_new_version
            && bad.observed_table_ver == 0
    })
{}

} // verus!
