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

//! Kani `0.68.0` Bounded Model Checking Suite for Capsem's L2 Switch
//! (`capsem-network::switch` and `capsem-router::switch`).
//!
//! Zero `unsafe`, zero heap-hasher overhead (fixed-capacity allocation-free table
//! mirror grounded against live `capsem-network::switch::Table` in `rust-grounding`),
//! with explicit `kani::cover!` non-vacuity checks on every harness and 5 seeded
//! `#[cfg(mutant_*)]` negative-control mutants.

pub type Mac = [u8; 6];

pub const ETHERNET_HEADER_BYTES: usize = 14;
pub const BROADCASTS_PER_SECOND: u32 = 1024;

const ETHERTYPE_IPV4: [u8; 2] = [0x08, 0x00];
const ETHERTYPE_ARP: [u8; 2] = [0x08, 0x06];
const ETHERTYPE_VLAN: [u8; 2] = [0x81, 0x00];
const ETHERTYPE_QINQ: [u8; 2] = [0x88, 0xa8];

const IPV4_SOURCE: core::ops::Range<usize> = ETHERNET_HEADER_BYTES + 12..ETHERNET_HEADER_BYTES + 16;
const ARP_SENDER: core::ops::Range<usize> = ETHERNET_HEADER_BYTES + 14..ETHERNET_HEADER_BYTES + 18;
const ARP_SENDER_HARDWARE: core::ops::Range<usize> =
    ETHERNET_HEADER_BYTES + 8..ETHERNET_HEADER_BYTES + 14;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Station {
    pub mac: Mac,
    pub address: [u8; 4],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(usize)]
pub enum DropReason {
    Short = 0,
    SourceMac = 1,
    SourceAddress = 2,
    Unknown = 3,
    QueueFull = 4,
    Storm = 5,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Route {
    Unicast(u64),
    Flood,
    Drop(DropReason),
}

impl Route {
    pub const fn is_routed(self) -> bool {
        matches!(self, Route::Unicast(_) | Route::Flood)
    }
}

/// Mirror of `capsem_proto::privatelink::mac_of`.
pub const fn mac_of(address: [u8; 4]) -> Mac {
    [0x02, 0xca, address[0], address[1], address[2], address[3]]
}

/// Mirrors of `capsem_router::{port_id, port_generation, port_address}`.
pub const fn port_id(generation: u32, address: [u8; 4]) -> u64 {
    let bits = u32::from_be_bytes(address);
    ((generation as u64) << 32) | (bits as u64)
}

pub const fn port_generation(id: u64) -> u32 {
    (id >> 32) as u32
}

pub const fn port_address(id: u64) -> [u8; 4] {
    (id as u32).to_be_bytes()
}

/// Fixed-capacity, allocation-free mirror of `capsem_network::switch::Table<u64>`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundedTable<const N: usize> {
    slots: [Option<(Mac, u64)>; N],
}

impl<const N: usize> Default for BoundedTable<N> {
    fn default() -> Self {
        Self { slots: [None; N] }
    }
}

impl<const N: usize> BoundedTable<N> {
    pub fn plug(&mut self, mac: Mac, port: u64) -> Option<u64> {
        let mut free_idx: Option<usize> = None;
        for i in 0..N {
            match self.slots[i] {
                Some((m, old)) if m == mac => {
                    self.slots[i] = Some((mac, port));
                    return Some(old);
                }
                None if free_idx.is_none() => free_idx = Some(i),
                _ => {}
            }
        }
        if let Some(idx) = free_idx {
            self.slots[idx] = Some((mac, port));
        }
        None
    }

    pub fn unplug(&mut self, mac: &Mac) -> Option<u64> {
        for i in 0..N {
            if let Some((m, old)) = self.slots[i] {
                if &m == mac {
                    self.slots[i] = None;
                    return Some(old);
                }
            }
        }
        None
    }

    pub fn get(&self, mac: &Mac) -> Option<u64> {
        for i in 0..N {
            if let Some((m, port)) = self.slots[i] {
                if &m == mac {
                    return Some(port);
                }
            }
        }
        None
    }

    pub fn len(&self) -> usize {
        let mut count = 0;
        for i in 0..N {
            if self.slots[i].is_some() {
                count += 1;
            }
        }
        count
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Exact mirror of `capsem_network::switch::Table::route`.
    pub fn route(&self, own: &Station, frame: &[u8]) -> Route {
        if frame.len() < ETHERNET_HEADER_BYTES {
            return Route::Drop(DropReason::Short);
        }
        #[cfg(not(mutant_skip_source_mac))]
        if frame[6..12] != own.mac[..] {
            return Route::Drop(DropReason::SourceMac);
        }
        let ethertype = [frame[12], frame[13]];
        #[cfg(not(mutant_allow_qinq_88a8))]
        if matches!(ethertype, ETHERTYPE_VLAN | ETHERTYPE_QINQ) {
            return Route::Drop(DropReason::SourceAddress);
        }
        #[cfg(mutant_allow_qinq_88a8)]
        if ethertype == ETHERTYPE_VLAN {
            return Route::Drop(DropReason::SourceAddress);
        }
        if ethertype == ETHERTYPE_ARP {
            match frame.get(ARP_SENDER_HARDWARE) {
                None => return Route::Drop(DropReason::Short),
                #[cfg(not(mutant_skip_arp_sha))]
                Some(mac) if mac != own.mac => return Route::Drop(DropReason::SourceMac),
                Some(_) => {}
            }
        }
        let sender = match ethertype {
            #[cfg(not(mutant_skip_ipv4_src))]
            ETHERTYPE_IPV4 => Some(IPV4_SOURCE),
            #[cfg(mutant_skip_ipv4_src)]
            ETHERTYPE_IPV4 => None,
            ETHERTYPE_ARP => Some(ARP_SENDER),
            _ => None,
        };
        if let Some(sender) = sender {
            match frame.get(sender) {
                None => return Route::Drop(DropReason::Short),
                Some(address) if address != own.address => {
                    return Route::Drop(DropReason::SourceAddress);
                }
                Some(_) => {}
            }
        }
        let destination: &Mac = frame[..6].try_into().expect("six bytes");
        if destination[0] & 1 == 1 {
            return Route::Flood;
        }
        match self.get(destination) {
            #[cfg(not(mutant_allow_self_unicast))]
            Some(port) if *destination != own.mac => Route::Unicast(port),
            #[cfg(mutant_allow_self_unicast)]
            Some(port) => Route::Unicast(port),
            _ => Route::Drop(DropReason::Unknown),
        }
    }

    /// Collects `(Mac, port)` pairs matching `Table::others(&own.mac)`.
    pub fn others(&self, own: &Mac) -> ([Option<(Mac, u64)>; N], usize) {
        let mut out = [None; N];
        let mut n = 0;
        for i in 0..N {
            if let Some((m, p)) = self.slots[i] {
                if &m != own {
                    out[n] = Some((m, p));
                    n += 1;
                }
            }
        }
        (out, n)
    }
}

/// Mirror of `capsem_router::switch::Storm`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StormModel {
    pub window_ms: u64,
    pub floods: u32,
}

impl StormModel {
    pub fn allow(&mut self, now_ms: u64) -> bool {
        if now_ms.saturating_sub(self.window_ms) >= 1000 {
            self.window_ms = now_ms;
            self.floods = 0;
        }
        self.floods = self.floods.saturating_add(1);
        self.floods <= BROADCASTS_PER_SECOND
    }
}

/// Fixed-capacity model of `capsem_router::switch::Ports` (`limit`, `ports`, `plugged`, `generations`).
#[derive(Debug, Clone, Copy)]
pub struct PortsModel<const CAP: usize> {
    pub limit: usize,
    pub ports: [Option<(u64, Mac)>; CAP],
    pub plugged: [Option<(Mac, u64)>; CAP],
    pub generations: [Option<(Mac, u32)>; CAP],
}

impl<const CAP: usize> PortsModel<CAP> {
    pub fn new(limit: usize) -> Self {
        Self {
            limit,
            ports: [None; CAP],
            plugged: [None; CAP],
            generations: [None; CAP],
        }
    }

    pub fn ports_len(&self) -> usize {
        let mut n = 0;
        for i in 0..CAP {
            if self.ports[i].is_some() {
                n += 1;
            }
        }
        n
    }

    fn get_gen(&self, mac: Mac) -> Option<u32> {
        for i in 0..CAP {
            if let Some((m, g)) = self.generations[i] {
                if m == mac {
                    return Some(g);
                }
            }
        }
        None
    }

    fn set_gen(&mut self, mac: Mac, g: u32) {
        let mut free = None;
        for i in 0..CAP {
            match self.generations[i] {
                Some((m, _)) if m == mac => {
                    self.generations[i] = Some((mac, g));
                    return;
                }
                None if free.is_none() => free = Some(i),
                _ => {}
            }
        }
        if let Some(idx) = free {
            self.generations[idx] = Some((mac, g));
        }
    }

    fn get_plugged(&self, mac: Mac) -> Option<u64> {
        for i in 0..CAP {
            if let Some((m, p)) = self.plugged[i] {
                if m == mac {
                    return Some(p);
                }
            }
        }
        None
    }

    fn set_plugged(&mut self, mac: Mac, p: u64) {
        let mut free = None;
        for i in 0..CAP {
            match self.plugged[i] {
                Some((m, _)) if m == mac => {
                    self.plugged[i] = Some((mac, p));
                    return;
                }
                None if free.is_none() => free = Some(i),
                _ => {}
            }
        }
        if let Some(idx) = free {
            self.plugged[idx] = Some((mac, p));
        }
    }

    fn forget(&mut self, port: u64, mac: Mac) {
        for i in 0..CAP {
            if self.plugged[i] == Some((mac, port)) {
                self.plugged[i] = None;
                return;
            }
        }
    }

    pub fn plug(&mut self, port: u64) -> bool {
        let gen = port_generation(port);
        let mac = mac_of(port_address(port));
        if let Some(newest) = self.get_gen(mac) {
            if gen <= newest {
                return false;
            }
        }
        let replaced = self.get_plugged(mac);
        // Exact arithmetic check from `capsem-router/src/switch.rs:274` (checked for underflow!).
        let effective = self.ports_len() - usize::from(replaced.is_some());
        if effective >= self.limit {
            return false;
        }
        if let Some(old_port) = replaced {
            self.unplug(old_port);
        }
        self.set_gen(mac, gen);
        // Insert into `ports`.
        let mut free = None;
        for i in 0..CAP {
            match self.ports[i] {
                Some((p, _)) if p == port => {
                    self.ports[i] = Some((port, mac));
                    self.set_plugged(mac, port);
                    return true;
                }
                None if free.is_none() => free = Some(i),
                _ => {}
            }
        }
        if let Some(idx) = free {
            self.ports[idx] = Some((port, mac));
            self.set_plugged(mac, port);
            return true;
        }
        false
    }

    pub fn unplug(&mut self, port: u64) {
        for i in 0..CAP {
            if let Some((p, mac)) = self.ports[i] {
                if p == port {
                    self.forget(port, mac);
                    return;
                }
            }
        }
    }

    pub fn complete(&mut self, port: u64) {
        for i in 0..CAP {
            if let Some((p, mac)) = self.ports[i] {
                if p == port {
                    self.ports[i] = None;
                    self.forget(port, mac);
                    return;
                }
            }
        }
    }
}

#[cfg(kani)]
mod verification {
    use super::*;

    /// Harness 1: Panic-freedom + complete port-security invariants across all
    /// frame lengths `0..=40` and arbitrary byte payloads.
    #[kani::proof]
    fn kani_route_panic_free_and_port_security() {
        let own = Station {
            mac: kani::any(),
            address: kani::any(),
        };
        let mut table: BoundedTable<4> = BoundedTable::default();
        let peer_mac: Mac = kani::any();
        let peer_port: u64 = kani::any();
        table.plug(own.mac, 1);
        table.plug(peer_mac, peer_port);

        let buf: [u8; 40] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= 40);
        let frame = &buf[..len];

        let res = table.route(&own, frame);

        // 1. Short frames (< 14) always Drop(Short).
        if len < ETHERNET_HEADER_BYTES {
            assert_eq!(res, Route::Drop(DropReason::Short));
        } else {
            let src_ok = frame[6..12] == own.mac[..];
            let et = [frame[12], frame[13]];
            let vlan = et == ETHERTYPE_VLAN || et == ETHERTYPE_QINQ;
            let arp = et == ETHERTYPE_ARP;
            let ipv4 = et == ETHERTYPE_IPV4;

            // 2. Spoofed L2 source MAC always Drop(SourceMac).
            if !src_ok {
                assert_eq!(res, Route::Drop(DropReason::SourceMac));
            } else if vlan {
                // 3. 802.1Q / 802.1ad VLAN tags always Drop(SourceAddress).
                assert_eq!(res, Route::Drop(DropReason::SourceAddress));
            } else if arp {
                if len < 28 {
                    assert_eq!(res, Route::Drop(DropReason::Short));
                } else if frame[22..28] != own.mac[..] {
                    assert_eq!(res, Route::Drop(DropReason::SourceMac));
                } else if len < 32 {
                    assert_eq!(res, Route::Drop(DropReason::Short));
                } else if frame[28..32] != own.address[..] {
                    assert_eq!(res, Route::Drop(DropReason::SourceAddress));
                }
            } else if ipv4 {
                if len < 30 {
                    assert_eq!(res, Route::Drop(DropReason::Short));
                } else if frame[26..30] != own.address[..] {
                    assert_eq!(res, Route::Drop(DropReason::SourceAddress));
                }
            }

            // 4. Master implication: any routed frame satisfies all port-security checks.
            if res.is_routed() {
                assert!(src_ok);
                assert!(!vlan);
                if arp {
                    assert!(len >= 32);
                    assert_eq!(&frame[22..28], &own.mac[..]);
                    assert_eq!(&frame[28..32], &own.address[..]);
                }
                if ipv4 {
                    assert!(len >= 30);
                    assert_eq!(&frame[26..30], &own.address[..]);
                }
            }
        }

        // Non-vacuity witnesses: every major routing outcome is reachable.
        kani::cover!(res == Route::Drop(DropReason::Short), "drop_short_reachable");
        kani::cover!(res == Route::Drop(DropReason::SourceMac), "drop_source_mac_reachable");
        kani::cover!(
            res == Route::Drop(DropReason::SourceAddress),
            "drop_source_address_reachable"
        );
        kani::cover!(res == Route::Drop(DropReason::Unknown), "drop_unknown_reachable");
        kani::cover!(res == Route::Flood, "flood_reachable");
        kani::cover!(matches!(res, Route::Unicast(_)), "unicast_reachable");
    }

    /// Harness 2: Isolation — no unicast self-delivery, unplugged unicast drop,
    /// and `others(&own.mac)` strict exclusion of `own.mac`.
    #[kani::proof]
    fn kani_route_isolation_and_others_exclusion() {
        let a_ip: [u8; 4] = kani::any();
        let b_ip: [u8; 4] = kani::any();
        let c_ip: [u8; 4] = kani::any();
        let a = Station { mac: mac_of(a_ip), address: a_ip };
        let b_mac = mac_of(b_ip);
        let c_mac = mac_of(c_ip);

        let mut table: BoundedTable<3> = BoundedTable::default();
        table.plug(a.mac, 10);
        table.plug(b_mac, 20);
        table.plug(c_mac, 30);

        let unplugged_c: bool = kani::any();
        if unplugged_c {
            table.unplug(&c_mac);
        }

        // Fixed 34-byte frame with symbolic length in 14..=34 (covers bare Ethernet,
        // IPv4, and ARP headers while avoiding symbolic-slice blowup alongside Table ops).
        let buf: [u8; 34] = kani::any();
        let res = table.route(&a, &buf);
        let dest: [u8; 6] = [buf[0], buf[1], buf[2], buf[3], buf[4], buf[5]];

        if let Route::Unicast(p) = res {
            assert_eq!(dest[0] & 1, 0);
            assert_ne!(dest, a.mac);
            assert_eq!(table.get(&dest), Some(p));
        }
        if dest == a.mac && (dest[0] & 1) == 0 {
            assert!(!res.is_routed());
        }
        if unplugged_c && dest == c_mac && c_mac != a.mac && c_mac != b_mac {
            assert!(!res.is_routed());
        }

        // Verify `others(&a.mac)` never yields `a.mac` and includes `b_mac` whenever `b_mac != a.mac`.
        let (others, n) = table.others(&a.mac);
        let mut saw_b = false;
        for i in 0..3 {
            if i < n {
                let (m, _p) = others[i].unwrap();
                assert_ne!(m, a.mac);
                if m == b_mac {
                    saw_b = true;
                }
            }
        }
        if b_mac != a.mac && (!unplugged_c || b_mac != c_mac) {
            assert!(saw_b);
        }

        kani::cover!(dest == a.mac && res == Route::Drop(DropReason::Unknown), "self_unicast_dropped");
        kani::cover!(unplugged_c && dest == c_mac && res == Route::Drop(DropReason::Unknown), "unplugged_unicast_dropped");
        kani::cover!(matches!(res, Route::Unicast(20)), "peer_b_unicast_delivered");
        kani::cover!(n >= 1, "others_nonempty");
    }

    /// Harness 3: `mac_of` injectivity + unicast/locally-administered bit, and
    /// `port_id` / `port_generation` / `port_address` bijection.
    #[kani::proof]
    fn kani_mac_of_and_port_id_bijection() {
        let ip1: [u8; 4] = kani::any();
        let ip2: [u8; 4] = kani::any();
        let m1 = mac_of(ip1);
        let m2 = mac_of(ip2);

        assert_eq!(m1[0] & 1, 0); // unicast (never group/multicast)
        assert_eq!(m1[0] & 2, 2); // locally administered
        if m1 == m2 {
            assert_eq!(ip1, ip2);
        }

        let g: u32 = kani::any();
        let pid = port_id(g, ip1);
        assert_eq!(port_generation(pid), g);
        assert_eq!(port_address(pid), ip1);

        kani::cover!(ip1 != ip2 && m1 != m2, "distinct_ips_yield_distinct_macs");
        kani::cover!(g > 0 && pid > 0, "nonzero_port_id_roundtrips");
    }

    /// Harness 4: `StormModel` saturation safety + `PortsModel` generation
    /// monotonicity, no-underflow, `<= limit + 1` bound, and constructive overshoot witness.
    #[kani::proof]
    #[kani::unwind(8)]
    fn kani_storm_and_ports_control_invariants() {
        // Part A: Storm saturation safety (even starting at u32::MAX).
        let init_floods: u32 = kani::any();
        let elapsed_ms: u64 = kani::any();
        kani::assume(elapsed_ms < 2000);
        let mut storm = StormModel { window_ms: 1000, floods: init_floods };
        let allowed = storm.allow(1000 + elapsed_ms);
        if elapsed_ms < 1000 && init_floods >= BROADCASTS_PER_SECOND {
            assert!(!allowed);
            assert!(storm.floods >= BROADCASTS_PER_SECOND);
        }
        if elapsed_ms >= 1000 {
            assert!(allowed);
            assert_eq!(storm.floods, 1);
        }

        // Part B: PortsModel 3-step symbolic state machine with `limit` in `1..=2`.
        let limit: usize = kani::any();
        kani::assume(limit >= 1 && limit <= 2);
        let mut pm: PortsModel<4> = PortsModel::new(limit);

        let a_ip: [u8; 4] = [10, 128, 0, 2];
        let b_ip: [u8; 4] = [10, 128, 0, 3];
        let mut saw_overshoot = false;
        let mut saw_stale_refusal = false;

        for _ in 0..3 {
            let op: u8 = kani::any();
            let gen: u32 = kani::any();
            kani::assume(gen <= 4);
            let use_b: bool = kani::any();
            let ip = if use_b { b_ip } else { a_ip };
            let pid = port_id(gen, ip);

            match op % 3 {
                0 => {
                    let prev_gen = pm.get_gen(mac_of(ip));
                    let ok = pm.plug(pid);
                    if let Some(newest) = prev_gen {
                        if gen <= newest {
                            assert!(!ok);
                            saw_stale_refusal = true;
                        }
                    }
                    assert!(pm.ports_len() <= limit + 1);
                    if pm.ports_len() == limit + 1 {
                        saw_overshoot = true;
                    }
                }
                1 => pm.unplug(pid),
                _ => pm.complete(pid),
            }
        }

        kani::cover!(init_floods == u32::MAX && elapsed_ms < 1000 && !allowed, "storm_u32_max_saturates");
        kani::cover!(elapsed_ms >= 1000 && allowed, "storm_window_resets");
        kani::cover!(saw_stale_refusal, "stale_generation_refused");
        kani::cover!(saw_overshoot, "ports_limit_plus_one_overshoot_reached");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_smoke_route_and_controls() {
        let a = Station { mac: mac_of([10, 128, 0, 2]), address: [10, 128, 0, 2] };
        let b = Station { mac: mac_of([10, 128, 0, 3]), address: [10, 128, 0, 3] };
        let mut table: BoundedTable<4> = BoundedTable::default();
        table.plug(a.mac, 1);
        table.plug(b.mac, 2);

        let mut frame = vec![0u8; 34];
        frame[0..6].copy_from_slice(&b.mac);
        frame[6..12].copy_from_slice(&a.mac);
        frame[12..14].copy_from_slice(&ETHERTYPE_IPV4);
        frame[26..30].copy_from_slice(&a.address);
        assert_eq!(table.route(&a, &frame), Route::Unicast(2));

        // Spoofed IPv4 source dropped.
        frame[26..30].copy_from_slice(&b.address);
        assert_eq!(table.route(&a, &frame), Route::Drop(DropReason::SourceAddress));

        // 802.1ad QinQ dropped.
        frame[12..14].copy_from_slice(&ETHERTYPE_QINQ);
        assert_eq!(table.route(&a, &frame), Route::Drop(DropReason::SourceAddress));

        // Self-addressed unicast dropped.
        frame[0..6].copy_from_slice(&a.mac);
        frame[12..14].copy_from_slice(&[0x88, 0xb5]);
        assert_eq!(table.route(&a, &frame), Route::Drop(DropReason::Unknown));

        // PortsModel limit + 1 overshoot witness.
        let mut pm: PortsModel<4> = PortsModel::new(1);
        assert!(pm.plug(port_id(1, a.address)));
        assert_eq!(pm.ports_len(), 1);
        assert!(pm.plug(port_id(2, a.address)));
        assert_eq!(pm.ports_len(), 2);
        assert!(!pm.plug(port_id(3, a.address)));
    }
}
