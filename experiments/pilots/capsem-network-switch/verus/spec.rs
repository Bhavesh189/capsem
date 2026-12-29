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

//! Declarative specifications for `capsem-network::switch` and `capsem-router::switch`.
//!
//! Contains ZERO `assume`, ZERO `admit`, ZERO `external_body`, and ZERO `unsafe`.

use vstd::prelude::*;

verus! {

pub const ETHERNET_HEADER_BYTES: usize = 14;
pub const BROADCASTS_PER_SECOND: u32 = 1024;

pub const ETHERTYPE_IPV4_HI: u8 = 0x08;
pub const ETHERTYPE_IPV4_LO: u8 = 0x00;
pub const ETHERTYPE_ARP_HI: u8 = 0x08;
pub const ETHERTYPE_ARP_LO: u8 = 0x06;
pub const ETHERTYPE_VLAN_HI: u8 = 0x81;
pub const ETHERTYPE_VLAN_LO: u8 = 0x00;
pub const ETHERTYPE_QINQ_HI: u8 = 0x88;
pub const ETHERTYPE_QINQ_LO: u8 = 0xa8;

/// 6-byte Ethernet MAC address.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Mac {
    pub b0: u8,
    pub b1: u8,
    pub b2: u8,
    pub b3: u8,
    pub b4: u8,
    pub b5: u8,
}

/// 4-byte IPv4 address.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Ipv4 {
    pub a: u8,
    pub b: u8,
    pub c: u8,
    pub d: u8,
}

/// Station identity: leased cable MAC and IPv4 address.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Station {
    pub mac: Mac,
    pub address: Ipv4,
}

/// Drop reason matching `capsem_network::switch::DropReason`.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum DropReason {
    Short,
    SourceMac,
    SourceAddress,
    Unknown,
    QueueFull,
    Storm,
}

/// Routing outcome matching `capsem_network::switch::Route<'_, P>`.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum RouteResult {
    Unicast(u64),
    Flood,
    Drop(DropReason),
}

/// Pure specification of `capsem_proto::privatelink::mac_of`.
pub open spec fn spec_mac_of(addr: Ipv4) -> Mac {
    Mac {
        b0: 0x02u8,
        b1: 0xcau8,
        b2: addr.a,
        b3: addr.b,
        b4: addr.c,
        b5: addr.d,
    }
}

pub open spec fn spec_mac_from_slice(frame: Seq<u8>, off: int) -> Mac
    recommends 0 <= off && off + 6 <= frame.len()
{
    Mac {
        b0: frame[off],
        b1: frame[off + 1],
        b2: frame[off + 2],
        b3: frame[off + 3],
        b4: frame[off + 4],
        b5: frame[off + 5],
    }
}

pub open spec fn spec_ipv4_from_slice(frame: Seq<u8>, off: int) -> Ipv4
    recommends 0 <= off && off + 4 <= frame.len()
{
    Ipv4 {
        a: frame[off],
        b: frame[off + 1],
        c: frame[off + 2],
        d: frame[off + 3],
    }
}

pub open spec fn spec_dest_mac(frame: Seq<u8>) -> Mac
    recommends frame.len() >= 14
{
    spec_mac_from_slice(frame, 0)
}

pub open spec fn spec_src_mac(frame: Seq<u8>) -> Mac
    recommends frame.len() >= 14
{
    spec_mac_from_slice(frame, 6)
}

pub open spec fn spec_ethertype_is(frame: Seq<u8>, hi: u8, lo: u8) -> bool
    recommends frame.len() >= 14
{
    frame[12] == hi && frame[13] == lo
}

pub open spec fn spec_is_ipv4(frame: Seq<u8>) -> bool
    recommends frame.len() >= 14
{
    spec_ethertype_is(frame, ETHERTYPE_IPV4_HI, ETHERTYPE_IPV4_LO)
}

pub open spec fn spec_is_arp(frame: Seq<u8>) -> bool
    recommends frame.len() >= 14
{
    spec_ethertype_is(frame, ETHERTYPE_ARP_HI, ETHERTYPE_ARP_LO)
}

pub open spec fn spec_is_blocked_vlan(frame: Seq<u8>) -> bool
    recommends frame.len() >= 14
{
    spec_ethertype_is(frame, ETHERTYPE_VLAN_HI, ETHERTYPE_VLAN_LO)
        || spec_ethertype_is(frame, ETHERTYPE_QINQ_HI, ETHERTYPE_QINQ_LO)
}

pub open spec fn spec_is_group_mac(mac: Mac) -> bool {
    (mac.b0 & 1u8) == 1u8
}

/// Complete port-security predicate required before any frame may be routed
/// (`Unicast` or `Flood`).
pub open spec fn spec_port_security_holds(own: Station, frame: Seq<u8>) -> bool {
    frame.len() >= 14
        && spec_src_mac(frame) == own.mac
        && !spec_is_blocked_vlan(frame)
        && (spec_is_arp(frame) ==> (
            frame.len() >= 32
                && spec_mac_from_slice(frame, 22) == own.mac
                && spec_ipv4_from_slice(frame, 28) == own.address
        ))
        && (spec_is_ipv4(frame) ==> (
            frame.len() >= 30
                && spec_ipv4_from_slice(frame, 26) == own.address
        ))
}

/// Declarative reference semantics of `Table::route(table, own, frame)` over a
/// finite port map `Map<Mac, u64>`.
pub open spec fn spec_route(ports: Map<Mac, u64>, own: Station, frame: Seq<u8>) -> RouteResult {
    if frame.len() < 14 {
        RouteResult::Drop(DropReason::Short)
    } else if spec_src_mac(frame) != own.mac {
        RouteResult::Drop(DropReason::SourceMac)
    } else if spec_is_blocked_vlan(frame) {
        RouteResult::Drop(DropReason::SourceAddress)
    } else if spec_is_arp(frame) && frame.len() < 28 {
        RouteResult::Drop(DropReason::Short)
    } else if spec_is_arp(frame) && spec_mac_from_slice(frame, 22) != own.mac {
        RouteResult::Drop(DropReason::SourceMac)
    } else if spec_is_arp(frame) && frame.len() < 32 {
        RouteResult::Drop(DropReason::Short)
    } else if spec_is_arp(frame) && spec_ipv4_from_slice(frame, 28) != own.address {
        RouteResult::Drop(DropReason::SourceAddress)
    } else if spec_is_ipv4(frame) && frame.len() < 30 {
        RouteResult::Drop(DropReason::Short)
    } else if spec_is_ipv4(frame) && spec_ipv4_from_slice(frame, 26) != own.address {
        RouteResult::Drop(DropReason::SourceAddress)
    } else {
        let dest = spec_dest_mac(frame);
        if spec_is_group_mac(dest) {
            RouteResult::Flood
        } else if ports.dom().contains(dest) && dest != own.mac {
            RouteResult::Unicast(ports[dest])
        } else {
            RouteResult::Drop(DropReason::Unknown)
        }
    }
}

pub open spec fn spec_is_routed(r: RouteResult) -> bool {
    match r {
        RouteResult::Unicast(_) => true,
        RouteResult::Flood => true,
        RouteResult::Drop(_) => false,
    }
}

pub open spec fn spec_drop_reason_slot(r: DropReason) -> usize {
    match r {
        DropReason::Short => 0,
        DropReason::SourceMac => 1,
        DropReason::SourceAddress => 2,
        DropReason::Unknown => 3,
        DropReason::QueueFull => 4,
        DropReason::Storm => 5,
    }
}

} // verus!
