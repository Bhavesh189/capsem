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

//! Executable Verus model and proofs for `capsem-network::switch::Table` and
//! `capsem_proto::privatelink::mac_of`.
//!
//! Zero TCB: ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe`.
//!
//! Supports 6 seeded semantic mutants (activated via `--cfg mutant_*`) to prove
//! the verification gate catches every dropped security or isolation check:
//!   - `mutant_skip_source_mac`
//!   - `mutant_allow_vlan_8100`
//!   - `mutant_skip_arp_sha`
//!   - `mutant_skip_arp_spa`
//!   - `mutant_skip_ipv4_src`
//!   - `mutant_allow_self_unicast`

use vstd::prelude::*;
use crate::spec::*;

verus! {

pub fn mac_eq(a: Mac, b: Mac) -> (r: bool)
    ensures r == (a == b)
{
    a.b0 == b.b0 && a.b1 == b.b1 && a.b2 == b.b2
        && a.b3 == b.b3 && a.b4 == b.b4 && a.b5 == b.b5
}

pub fn ipv4_eq(a: Ipv4, b: Ipv4) -> (r: bool)
    ensures r == (a == b)
{
    a.a == b.a && a.b == b.b && a.c == b.c && a.d == b.d
}

/// Executable `mac_of` mirroring `capsem_proto::privatelink::mac_of`.
pub fn mac_of(addr: Ipv4) -> (out: Mac)
    ensures
        out == spec_mac_of(addr),
        !spec_is_group_mac(out),
        (out.b0 & 2u8) == 2u8,
{
    let out = Mac {
        b0: 0x02u8,
        b1: 0xcau8,
        b2: addr.a,
        b3: addr.b,
        b4: addr.c,
        b5: addr.d,
    };
    assert((0x02u8 & 1u8) == 0u8) by (bit_vector);
    assert((0x02u8 & 2u8) == 2u8) by (bit_vector);
    out
}

/// Injectivity of `mac_of`: distinct IPv4 addresses always map to distinct MACs.
pub proof fn lemma_mac_of_injective(a: Ipv4, b: Ipv4)
    requires spec_mac_of(a) == spec_mac_of(b)
    ensures a == b
{
    assert(a.a == b.a && a.b == b.b && a.c == b.c && a.d == b.d);
}

/// `mac_of` never produces a group (broadcast/multicast) MAC and always sets
/// the locally-administered bit.
pub proof fn lemma_mac_of_unicast_local(addr: Ipv4)
    ensures
        !spec_is_group_mac(spec_mac_of(addr)),
        (spec_mac_of(addr).b0 & 2u8) == 2u8,
{
    assert((0x02u8 & 1u8) == 0u8) by (bit_vector);
    assert((0x02u8 & 2u8) == 2u8) by (bit_vector);
}

/// Pure functional association-list representation of `Table<u64>`, backed by
/// an inductive unique-key invariant (`well_formed`) and a `Map<Mac, u64>` view.
pub struct Table {
    pub entries: Vec<(Mac, u64)>,
}

impl Table {
    pub open spec fn no_duplicate_macs(s: Seq<(Mac, u64)>) -> bool {
        forall|i: int, j: int|
            0 <= i < s.len() && 0 <= j < s.len() && i != j ==> s[i].0 != s[j].0
    }

    pub open spec fn well_formed(&self) -> bool {
        Self::no_duplicate_macs(self.entries@)
    }

    pub open spec fn seq_to_map(s: Seq<(Mac, u64)>) -> Map<Mac, u64>
        decreases s.len()
    {
        if s.len() == 0 {
            Map::empty()
        } else {
            let last = s.last();
            Self::seq_to_map(s.drop_last()).insert(last.0, last.1)
        }
    }

    pub open spec fn view(&self) -> Map<Mac, u64> {
        Self::seq_to_map(self.entries@)
    }

    proof fn lemma_seq_to_map_contains(s: Seq<(Mac, u64)>, k: Mac)
        requires Self::no_duplicate_macs(s)
        ensures
            Self::seq_to_map(s).dom().contains(k) <==> exists|i: int| 0 <= i < s.len() && s[i].0 == k,
            forall|i: int| 0 <= i < s.len() && s[i].0 == k ==> Self::seq_to_map(s)[k] == s[i].1,
        decreases s.len()
    {
        if s.len() > 0 {
            let prefix = s.drop_last();
            let last = s.last();
            assert(Self::no_duplicate_macs(prefix)) by {
                assert forall|i: int, j: int|
                    0 <= i < prefix.len() && 0 <= j < prefix.len() && i != j implies prefix[i].0 != prefix[j].0
                by {
                    assert(prefix[i] == s[i] && prefix[j] == s[j]);
                }
            };
            Self::lemma_seq_to_map_contains(prefix, k);
            if k == last.0 {
                let last_idx = s.len() - 1;
                assert(0 <= last_idx < s.len() && s[last_idx].0 == k);
                assert forall|i: int| 0 <= i < s.len() && s[i].0 == k implies Self::seq_to_map(s)[k] == s[i].1
                by {
                    if i != last_idx {
                        assert(s[i].0 != s[last_idx].0);
                    }
                };
            } else {
                if Self::seq_to_map(s).dom().contains(k) {
                    assert(Self::seq_to_map(prefix).dom().contains(k));
                    let i = choose|i: int| 0 <= i < prefix.len() && prefix[i].0 == k;
                    assert(0 <= i < s.len() && s[i].0 == k);
                }
                if exists|i: int| 0 <= i < s.len() && s[i].0 == k {
                    let i = choose|i: int| 0 <= i < s.len() && s[i].0 == k;
                    assert(i < prefix.len() && prefix[i].0 == k);
                    assert(Self::seq_to_map(prefix).dom().contains(k));
                }
            }
        }
    }

    proof fn lemma_seq_to_map_len(s: Seq<(Mac, u64)>)
        requires Self::no_duplicate_macs(s)
        ensures
            Self::seq_to_map(s).dom().len() == s.len(),
        decreases s.len()
    {
        if s.len() == 0 {
            assert(Self::seq_to_map(s).dom() =~= Set::empty());
        } else {
            let prefix = s.drop_last();
            let last = s.last();
            assert(Self::no_duplicate_macs(prefix)) by {
                assert forall|i: int, j: int|
                    0 <= i < prefix.len() && 0 <= j < prefix.len() && i != j implies prefix[i].0 != prefix[j].0
                by {
                    assert(prefix[i] == s[i] && prefix[j] == s[j]);
                }
            };
            Self::lemma_seq_to_map_len(prefix);
            Self::lemma_seq_to_map_contains(prefix, last.0);
            assert(!Self::seq_to_map(prefix).dom().contains(last.0)) by {
                if Self::seq_to_map(prefix).dom().contains(last.0) {
                    let i = choose|i: int| 0 <= i < prefix.len() && prefix[i].0 == last.0;
                    assert(s[i].0 == s[s.len() - 1].0 && i != s.len() - 1);
                }
            };
            assert(Self::seq_to_map(s).dom() =~= Self::seq_to_map(prefix).dom().insert(last.0));
        }
    }

    pub fn new() -> (t: Self)
        ensures
            t.well_formed(),
            t@ =~= Map::empty(),
            t.entries.len() == 0,
    {
        Table { entries: Vec::new() }
    }

    pub fn len(&self) -> (n: usize)
        requires self.well_formed()
        ensures n == self@.dom().len()
    {
        proof {
            Self::lemma_seq_to_map_len(self.entries@);
        }
        self.entries.len()
    }

    pub fn is_empty(&self) -> (b: bool)
        requires self.well_formed()
        ensures b <==> self@.dom().is_empty()
    {
        proof {
            Self::lemma_seq_to_map_len(self.entries@);
        }
        self.entries.len() == 0
    }

    pub fn lookup(&self, mac: Mac) -> (res: Option<u64>)
        requires self.well_formed()
        ensures
            match res {
                Some(p) => self@.dom().contains(mac) && self@[mac] == p,
                None => !self@.dom().contains(mac),
            }
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries.len(),
                self.well_formed(),
                forall|j: int| 0 <= j < i ==> self.entries@[j].0 != mac,
            decreases self.entries.len() - i
        {
            if mac_eq(self.entries[i].0, mac) {
                let port = self.entries[i].1;
                proof {
                    Self::lemma_seq_to_map_contains(self.entries@, mac);
                }
                return Some(port);
            }
            i = i + 1;
        }
        proof {
            Self::lemma_seq_to_map_contains(self.entries@, mac);
        }
        None
    }

    pub fn plug(&mut self, mac: Mac, port: u64) -> (replaced: Option<u64>)
        requires old(self).well_formed()
        ensures
            final(self).well_formed(),
            final(self)@ =~= old(self)@.insert(mac, port),
            match replaced {
                Some(old_p) => old(self)@.dom().contains(mac) && old(self)@[mac] == old_p,
                None => !old(self)@.dom().contains(mac),
            }
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries.len(),
                self.well_formed(),
                self.entries@ == old(self).entries@,
                forall|j: int| 0 <= j < i ==> self.entries@[j].0 != mac,
            decreases self.entries.len() - i
        {
            if mac_eq(self.entries[i].0, mac) {
                let old_port = self.entries[i].1;
                self.entries.set(i, (mac, port));
                proof {
                    let old_s = old(self).entries@;
                    let new_s = self.entries@;
                    assert(Self::no_duplicate_macs(new_s)) by {
                        assert forall|a: int, b: int|
                            0 <= a < new_s.len() && 0 <= b < new_s.len() && a != b implies new_s[a].0 != new_s[b].0
                        by {
                            assert(new_s[a].0 == old_s[a].0 && new_s[b].0 == old_s[b].0);
                        }
                    };
                    Self::lemma_seq_to_map_contains(old_s, mac);
                    assert forall|k: Mac| self@.dom().contains(k) == old(self)@.insert(mac, port).dom().contains(k)
                    by {
                        Self::lemma_seq_to_map_contains(old_s, k);
                        Self::lemma_seq_to_map_contains(new_s, k);
                        if exists|idx: int| 0 <= idx < new_s.len() && new_s[idx].0 == k {
                            let idx = choose|idx: int| 0 <= idx < new_s.len() && new_s[idx].0 == k;
                            assert(old_s[idx].0 == k);
                        }
                        if exists|idx: int| 0 <= idx < old_s.len() && old_s[idx].0 == k {
                            let idx = choose|idx: int| 0 <= idx < old_s.len() && old_s[idx].0 == k;
                            assert(new_s[idx].0 == k);
                        }
                    };
                    assert forall|k: Mac| self@.dom().contains(k) implies self@[k] == old(self)@.insert(mac, port)[k]
                    by {
                        Self::lemma_seq_to_map_contains(old_s, k);
                        Self::lemma_seq_to_map_contains(new_s, k);
                        if k == mac {
                            assert(new_s[i as int].0 == mac && new_s[i as int].1 == port);
                        } else {
                            let idx = choose|idx: int| 0 <= idx < old_s.len() && old_s[idx].0 == k;
                            assert(idx != i as int);
                            assert(new_s[idx] == old_s[idx]);
                        }
                    };
                }
                return Some(old_port);
            }
            i = i + 1;
        }
        self.entries.push((mac, port));
        proof {
            let old_s = old(self).entries@;
            let new_s = self.entries@;
            assert(new_s.drop_last() =~= old_s);
            assert(new_s.last() == (mac, port));
            Self::lemma_seq_to_map_contains(old_s, mac);
            assert(Self::no_duplicate_macs(new_s)) by {
                assert forall|a: int, b: int|
                    0 <= a < new_s.len() && 0 <= b < new_s.len() && a != b implies new_s[a].0 != new_s[b].0
                by {
                    if a == new_s.len() - 1 {
                        assert(b < old_s.len() && old_s[b].0 != mac);
                    } else if b == new_s.len() - 1 {
                        assert(a < old_s.len() && old_s[a].0 != mac);
                    } else {
                        assert(old_s[a].0 != old_s[b].0);
                    }
                }
            };
        }
        None
    }

    pub fn unplug(&mut self, mac: Mac) -> (removed: Option<u64>)
        requires old(self).well_formed()
        ensures
            final(self).well_formed(),
            final(self)@ =~= old(self)@.remove(mac),
            match removed {
                Some(old_p) => old(self)@.dom().contains(mac) && old(self)@[mac] == old_p,
                None => !old(self)@.dom().contains(mac),
            }
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries.len(),
                self.well_formed(),
                self.entries@ == old(self).entries@,
                forall|j: int| 0 <= j < i ==> self.entries@[j].0 != mac,
            decreases self.entries.len() - i
        {
            if mac_eq(self.entries[i].0, mac) {
                let removed_entry = self.entries.remove(i);
                proof {
                    let old_s = old(self).entries@;
                    let new_s = self.entries@;
                    assert(Self::no_duplicate_macs(new_s)) by {
                        assert forall|a: int, b: int|
                            0 <= a < new_s.len() && 0 <= b < new_s.len() && a != b implies new_s[a].0 != new_s[b].0
                        by {
                            let oa = if a < i as int { a } else { a + 1 };
                            let ob = if b < i as int { b } else { b + 1 };
                            assert(oa != ob && new_s[a] == old_s[oa] && new_s[b] == old_s[ob]);
                        }
                    };
                    Self::lemma_seq_to_map_contains(old_s, mac);
                    assert forall|k: Mac| self@.dom().contains(k) == old(self)@.remove(mac).dom().contains(k)
                    by {
                        Self::lemma_seq_to_map_contains(old_s, k);
                        Self::lemma_seq_to_map_contains(new_s, k);
                        if exists|idx: int| 0 <= idx < new_s.len() && new_s[idx].0 == k {
                            let idx = choose|idx: int| 0 <= idx < new_s.len() && new_s[idx].0 == k;
                            let oidx = if idx < i as int { idx } else { idx + 1 };
                            assert(oidx != i as int && old_s[oidx].0 == k);
                            assert(k != mac);
                        }
                        if k != mac && exists|oidx: int| 0 <= oidx < old_s.len() && old_s[oidx].0 == k {
                            let oidx = choose|oidx: int| 0 <= oidx < old_s.len() && old_s[oidx].0 == k;
                            assert(oidx != i as int);
                            let idx = if oidx < i as int { oidx } else { oidx - 1 };
                            assert(0 <= idx < new_s.len() && new_s[idx].0 == k);
                        }
                    };
                    assert forall|k: Mac| self@.dom().contains(k) implies self@[k] == old(self)@.remove(mac)[k]
                    by {
                        Self::lemma_seq_to_map_contains(old_s, k);
                        Self::lemma_seq_to_map_contains(new_s, k);
                        let idx = choose|idx: int| 0 <= idx < new_s.len() && new_s[idx].0 == k;
                        let oidx = if idx < i as int { idx } else { idx + 1 };
                        assert(new_s[idx] == old_s[oidx]);
                    };
                }
                return Some(removed_entry.1);
            }
            i = i + 1;
        }
        proof {
            let old_s = old(self).entries@;
            Self::lemma_seq_to_map_contains(old_s, mac);
            assert(!old(self)@.dom().contains(mac));
            assert(old(self)@.remove(mac) =~= old(self)@);
        }
        None
    }

    /// Mirrors `Table::others(&self, own: &Mac)`: collects every plugged port
    /// whose MAC is not `own`. Proves exact exclusion of `own` and exact
    /// completeness over all other plugged ports.
    pub fn others(&self, own: Mac) -> (out: Vec<(Mac, u64)>)
        requires self.well_formed()
        ensures
            Self::no_duplicate_macs(out@),
            forall|i: int| 0 <= i < out.len() ==> (
                out@[i].0 != own
                    && self@.dom().contains(out@[i].0)
                    && self@[out@[i].0] == out@[i].1
            ),
            forall|m: Mac| (self@.dom().contains(m) && m != own) ==> (
                exists|i: int| 0 <= i < out.len() && out@[i].0 == m && out@[i].1 == self@[m]
            ),
    {
        let mut out: Vec<(Mac, u64)> = Vec::new();
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries.len(),
                self.well_formed(),
                Self::no_duplicate_macs(out@),
                forall|k: int| 0 <= k < out.len() ==> (
                    out@[k].0 != own
                        && exists|j: int| 0 <= j < i && self.entries@[j] == out@[k]
                ),
                forall|j: int| 0 <= j < i && self.entries@[j].0 != own ==> (
                    exists|k: int| 0 <= k < out.len() && out@[k] == self.entries@[j]
                ),
            decreases self.entries.len() - i
        {
            let entry = self.entries[i];
            if !mac_eq(entry.0, own) {
                let ghost prev_out = out@;
                proof {
                    assert forall|k: int| 0 <= k < prev_out.len() implies prev_out[k].0 != entry.0
                    by {
                        let j = choose|j: int| 0 <= j < i && self.entries@[j] == prev_out[k];
                        assert(j != i as int);
                        assert(self.entries@[j].0 != self.entries@[i as int].0);
                    };
                }
                out.push(entry);
                proof {
                    assert(out@.len() == prev_out.len() + 1);
                    assert forall|k: int| 0 <= k < out.len() implies (
                        out@[k].0 != own
                            && exists|j: int| 0 <= j < (i + 1) && self.entries@[j] == out@[k]
                    ) by {
                        if k == prev_out.len() {
                            assert(0 <= (i as int) && (i as int) < (i + 1) && self.entries@[i as int] == out@[k]);
                        } else {
                            assert(out@[k] == prev_out[k]);
                            let j = choose|j: int| 0 <= j < i && self.entries@[j] == prev_out[k];
                            assert(0 <= j < (i + 1) && self.entries@[j] == out@[k]);
                        }
                    };
                    assert forall|j: int| 0 <= j < (i + 1) && self.entries@[j].0 != own implies (
                        exists|k: int| 0 <= k < out.len() && out@[k] == self.entries@[j]
                    ) by {
                        if j == i as int {
                            let last_k: int = prev_out.len() as int;
                            assert(0 <= last_k < out.len() && out@[last_k] == self.entries@[j]);
                        } else {
                            let k = choose|k: int| 0 <= k < prev_out.len() && prev_out[k] == self.entries@[j];
                            assert(out@[k] == prev_out[k]);
                            assert(0 <= k < out.len() && out@[k] == self.entries@[j]);
                        }
                    };
                }
            } else {
                proof {
                    assert forall|k: int| 0 <= k < out.len() implies (
                        out@[k].0 != own
                            && exists|j: int| 0 <= j < (i + 1) && self.entries@[j] == out@[k]
                    ) by {
                        let j = choose|j: int| 0 <= j < i && self.entries@[j] == out@[k];
                        assert(0 <= j < (i + 1) && self.entries@[j] == out@[k]);
                    };
                }
            }
            i = i + 1;
        }
        proof {
            assert forall|k: int| 0 <= k < out.len() implies (
                out@[k].0 != own
                    && self@.dom().contains(out@[k].0)
                    && self@[out@[k].0] == out@[k].1
            )
            by {
                let j = choose|j: int| 0 <= j < self.entries.len() && self.entries@[j] == out@[k];
                Self::lemma_seq_to_map_contains(self.entries@, out@[k].0);
            };
            assert forall|m: Mac| (self@.dom().contains(m) && m != own) implies (
                exists|k: int| 0 <= k < out.len() && out@[k].0 == m && out@[k].1 == self@[m]
            )
            by {
                Self::lemma_seq_to_map_contains(self.entries@, m);
                let j = choose|j: int| 0 <= j < self.entries.len() && self.entries@[j].0 == m;
                let k = choose|k: int| 0 <= k < out.len() && out@[k] == self.entries@[j];
                assert(out@[k].0 == m && out@[k].1 == self@[m]);
            };
        }
        out
    }

    /// Mirrors `capsem_network::switch::Table::route(&self, own: &Station, frame: &[u8])`.
    /// Proved panic-free for arbitrary unbounded `frame: &[u8]`, functionally equivalent
    /// to `spec_route`, and satisfying all port-security & isolation guarantees.
    pub fn route(&self, own: Station, frame: &[u8]) -> (res: RouteResult)
        requires self.well_formed()
        ensures
            res == spec_route(self@, own, frame@),
            spec_is_routed(res) ==> spec_port_security_holds(own, frame@),
            match res {
                RouteResult::Unicast(p) => {
                    frame.len() >= 14
                        && !spec_is_group_mac(spec_dest_mac(frame@))
                        && spec_dest_mac(frame@) != own.mac
                        && self@.dom().contains(spec_dest_mac(frame@))
                        && self@[spec_dest_mac(frame@)] == p
                }
                RouteResult::Flood => {
                    frame.len() >= 14 && spec_is_group_mac(spec_dest_mac(frame@))
                }
                RouteResult::Drop(_) => true,
            }
    {
        if frame.len() < ETHERNET_HEADER_BYTES {
            return RouteResult::Drop(DropReason::Short);
        }
        let src_mac = Mac {
            b0: frame[6],
            b1: frame[7],
            b2: frame[8],
            b3: frame[9],
            b4: frame[10],
            b5: frame[11],
        };
        #[cfg(not(mutant_skip_source_mac))]
        if !mac_eq(src_mac, own.mac) {
            return RouteResult::Drop(DropReason::SourceMac);
        }

        let et0 = frame[12];
        let et1 = frame[13];

        #[cfg(not(mutant_allow_vlan_8100))]
        let is_vlan_8100 = et0 == ETHERTYPE_VLAN_HI && et1 == ETHERTYPE_VLAN_LO;
        #[cfg(mutant_allow_vlan_8100)]
        let is_vlan_8100 = false;

        let is_qinq = et0 == ETHERTYPE_QINQ_HI && et1 == ETHERTYPE_QINQ_LO;
        if is_vlan_8100 || is_qinq {
            return RouteResult::Drop(DropReason::SourceAddress);
        }

        let is_arp = et0 == ETHERTYPE_ARP_HI && et1 == ETHERTYPE_ARP_LO;
        if is_arp {
            if frame.len() < 28 {
                return RouteResult::Drop(DropReason::Short);
            }
            let sha = Mac {
                b0: frame[22],
                b1: frame[23],
                b2: frame[24],
                b3: frame[25],
                b4: frame[26],
                b5: frame[27],
            };
            #[cfg(not(mutant_skip_arp_sha))]
            if !mac_eq(sha, own.mac) {
                return RouteResult::Drop(DropReason::SourceMac);
            }
        }

        let is_ipv4 = et0 == ETHERTYPE_IPV4_HI && et1 == ETHERTYPE_IPV4_LO;
        if is_ipv4 {
            if frame.len() < 30 {
                return RouteResult::Drop(DropReason::Short);
            }
            let ipv4_src = Ipv4 {
                a: frame[26],
                b: frame[27],
                c: frame[28],
                d: frame[29],
            };
            #[cfg(not(mutant_skip_ipv4_src))]
            if !ipv4_eq(ipv4_src, own.address) {
                return RouteResult::Drop(DropReason::SourceAddress);
            }
        } else if is_arp {
            if frame.len() < 32 {
                return RouteResult::Drop(DropReason::Short);
            }
            let arp_spa = Ipv4 {
                a: frame[28],
                b: frame[29],
                c: frame[30],
                d: frame[31],
            };
            #[cfg(not(mutant_skip_arp_spa))]
            if !ipv4_eq(arp_spa, own.address) {
                return RouteResult::Drop(DropReason::SourceAddress);
            }
        }

        let destination = Mac {
            b0: frame[0],
            b1: frame[1],
            b2: frame[2],
            b3: frame[3],
            b4: frame[4],
            b5: frame[5],
        };
        if (destination.b0 & 1u8) == 1u8 {
            return RouteResult::Flood;
        }
        match self.lookup(destination) {
            Some(port) => {
                #[cfg(not(mutant_allow_self_unicast))]
                if !mac_eq(destination, own.mac) {
                    RouteResult::Unicast(port)
                } else {
                    RouteResult::Drop(DropReason::Unknown)
                }
                #[cfg(mutant_allow_self_unicast)]
                RouteResult::Unicast(port)
            }
            None => RouteResult::Drop(DropReason::Unknown),
        }
    }
}

/// Master declarative theorem: any routed outcome implies all port-security checks
/// held simultaneously (source MAC, no 802.1Q/802.1ad, ARP `sha`/`spa`, IPv4 `src`).
pub proof fn theorem_routed_implies_port_security(ports: Map<Mac, u64>, own: Station, frame: Seq<u8>)
    requires spec_is_routed(spec_route(ports, own, frame))
    ensures spec_port_security_holds(own, frame)
{}

/// Unicast isolation: unplugged destinations and self-addressed unicast frames
/// are never delivered.
pub proof fn theorem_unicast_isolation(ports: Map<Mac, u64>, own: Station, frame: Seq<u8>)
    requires
        frame.len() >= 14,
        !spec_is_group_mac(spec_dest_mac(frame)),
        !ports.dom().contains(spec_dest_mac(frame)) || spec_dest_mac(frame) == own.mac,
    ensures !spec_is_routed(spec_route(ports, own, frame))
{}

/// Unplugging a MAC immediately prevents unicast delivery to it.
pub proof fn theorem_unplug_blocks_unicast(ports: Map<Mac, u64>, own: Station, target: Mac, frame: Seq<u8>)
    requires
        frame.len() >= 14,
        spec_dest_mac(frame) == target,
        !spec_is_group_mac(target),
    ensures !spec_is_routed(spec_route(ports.remove(target), own, frame))
{}

/// Boundary witness 1: legacy double-tag ethertype `0x9100` is NOT in the VLAN
/// drop set (`{0x8100, 0x88a8}`), so a valid-source-MAC frame with ethertype
/// `0x9100` is routed to a plugged unicast peer.
pub proof fn witness_legacy_vlan_0x9100_passes()
    ensures ({
        let a = Station { mac: spec_mac_of(Ipv4 { a: 10, b: 128, c: 0, d: 2 }), address: Ipv4 { a: 10, b: 128, c: 0, d: 2 } };
        let b_mac = spec_mac_of(Ipv4 { a: 10, b: 128, c: 0, d: 3 });
        let ports = Map::empty().insert(a.mac, 1u64).insert(b_mac, 2u64);
        let frame = seq![
            0x02u8, 0xcau8, 10u8, 128u8, 0u8, 3u8,  // dest = B
            0x02u8, 0xcau8, 10u8, 128u8, 0u8, 2u8,  // src = A
            0x91u8, 0x00u8,                         // ethertype = 0x9100
        ];
        spec_route(ports, a, frame) == RouteResult::Unicast(2u64)
    })
{
    assert((0x02u8 & 1u8) == 0u8) by (bit_vector);
}

/// Boundary witness 2: IPv6 (`0x86dd`) passes with source-MAC check only (no
/// IPv6 source-address / NDP spoofing filter by design).
pub proof fn witness_ipv6_0x86dd_passes_with_src_mac_only()
    ensures ({
        let a = Station { mac: spec_mac_of(Ipv4 { a: 10, b: 128, c: 0, d: 2 }), address: Ipv4 { a: 10, b: 128, c: 0, d: 2 } };
        let b_mac = spec_mac_of(Ipv4 { a: 10, b: 128, c: 0, d: 3 });
        let ports = Map::empty().insert(a.mac, 1u64).insert(b_mac, 2u64);
        let frame = seq![
            0x02u8, 0xcau8, 10u8, 128u8, 0u8, 3u8,  // dest = B
            0x02u8, 0xcau8, 10u8, 128u8, 0u8, 2u8,  // src = A
            0x86u8, 0xddu8,                         // ethertype = 0x86dd (IPv6)
        ];
        spec_route(ports, a, frame) == RouteResult::Unicast(2u64)
    })
{
    assert((0x02u8 & 1u8) == 0u8) by (bit_vector);
}

/// Boundary witness 3: if a caller manually constructs a `Station` with a
/// group (multicast) MAC (`own.mac.b0 & 1 == 1`) and sends to `dest == own.mac`,
/// `Table::route` returns `Flood` (before the `dest != own.mac` unicast check);
/// `others(&own.mac)` still excludes `own.mac`, and `capsem-router` statically
/// precludes this via `mac_of`.
pub proof fn witness_multicast_own_mac_floods_on_self_dest()
    ensures ({
        let mcast_mac = Mac { b0: 0x03u8, b1: 0, b2: 0, b3: 0, b4: 0, b5: 1 };
        let own = Station { mac: mcast_mac, address: Ipv4 { a: 10, b: 128, c: 0, d: 2 } };
        let ports = Map::empty().insert(mcast_mac, 1u64);
        let frame = seq![
            0x03u8, 0u8, 0u8, 0u8, 0u8, 1u8,  // dest == own.mac (group bit set)
            0x03u8, 0u8, 0u8, 0u8, 0u8, 1u8,  // src == own.mac
            0x88u8, 0xb5u8,                   // untagged custom ethertype
        ];
        spec_route(ports, own, frame) == RouteResult::Flood
    })
{
    assert((0x03u8 & 1u8) == 1u8) by (bit_vector);
}

/// DropReason counter slot bijection (indices `0..6` match `DropReason::ALL`).
pub proof fn lemma_drop_reason_slots_in_bounds(r: DropReason)
    ensures spec_drop_reason_slot(r) < 6
{}

} // verus!
