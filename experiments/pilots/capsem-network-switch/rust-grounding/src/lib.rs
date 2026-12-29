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

//! Differential grounding suite comparing the verified L2 switch model in
//! `capsem-network-switch-kani` (which mirrors the Verus specification) against
//! the live unmodified `capsem-network` and `capsem-proto` crates at pinned
//! upstream commit `c1018eacbcfb1d`.

#[cfg(test)]
mod tests {
    use capsem_network::switch::{DropReason as ProdDrop, Route as ProdRoute, Station as ProdStation, Table as ProdTable};
    use capsem_network_switch_kani::{
        mac_of as model_mac_of, BoundedTable, DropReason as ModelDrop, Route as ModelRoute,
        Station as ModelStation,
    };
    use capsem_proto::privatelink::mac_of as prod_mac_of;
    use proptest::prelude::*;
    use sha2::{Digest, Sha256};
    use std::net::Ipv4Addr;
    use std::path::PathBuf;

    const PINNED_FILES: &[(&str, &str)] = &[
        (
            "crates/capsem-network/src/switch.rs",
            "a1cd5f91d7e63884d9bc40551e034acd7a8e96ce63b1511edf7f4c1f5a4d2b03",
        ),
        (
            "crates/capsem-router/src/switch.rs",
            "1afaeb8ff6949258550a8c66721281d0ded9f3aac5951b573a8765d2e4968fd3",
        ),
        (
            "crates/capsem-proto/src/privatelink.rs",
            "095835b496ee0eb8683652cd187cd6c95309dbcaab3f666fa1477d78f7f2089a",
        ),
    ];

    fn map_drop(d: ProdDrop) -> ModelDrop {
        match d {
            ProdDrop::Short => ModelDrop::Short,
            ProdDrop::SourceMac => ModelDrop::SourceMac,
            ProdDrop::SourceAddress => ModelDrop::SourceAddress,
            ProdDrop::Unknown => ModelDrop::Unknown,
            ProdDrop::QueueFull => ModelDrop::QueueFull,
            ProdDrop::Storm => ModelDrop::Storm,
        }
    }

    fn map_route(r: ProdRoute<'_, u64>) -> ModelRoute {
        match r {
            ProdRoute::Unicast(&p) => ModelRoute::Unicast(p),
            ProdRoute::Flood => ModelRoute::Flood,
            ProdRoute::Drop(d) => ModelRoute::Drop(map_drop(d)),
        }
    }

    #[test]
    fn audit_pinned_upstream_source_sha256() {
        let root = std::env::var("CAPSEM_AUDIT_ROOT")
            .map(PathBuf::from)
            .unwrap_or_else(|_| PathBuf::from("../../../../capsem"));
        for (rel, expected) in PINNED_FILES {
            let full = root.join(rel);
            let bytes = std::fs::read(&full)
                .unwrap_or_else(|e| panic!("failed to read {}: {e}", full.display()));
            let digest = format!("{:x}", Sha256::digest(&bytes));
            assert_eq!(
                digest, *expected,
                "SHA-256 drift detected in {rel} (model/proofs must be re-audited)"
            );
        }
    }

    #[test]
    fn edge_case_boundary_matrix_matches_live_capsem_network() {
        let a_ip = [10, 128, 0, 2];
        let b_ip = [10, 128, 0, 3];
        let a_mac = prod_mac_of(Ipv4Addr::from(a_ip));
        let b_mac = prod_mac_of(Ipv4Addr::from(b_ip));

        let mut prod = ProdTable::default();
        let mut model: BoundedTable<4> = BoundedTable::default();
        prod.plug(a_mac, 1u64);
        prod.plug(b_mac, 2u64);
        model.plug(a_mac, 1u64);
        model.plug(b_mac, 2u64);

        let prod_a = ProdStation { mac: a_mac, address: a_ip };
        let model_a = ModelStation { mac: a_mac, address: a_ip };

        // 1. Legacy QinQ 0x9100 passes unchecked (not in {0x8100, 0x88a8}).
        let mut f_9100 = Vec::new();
        f_9100.extend_from_slice(&b_mac);
        f_9100.extend_from_slice(&a_mac);
        f_9100.extend_from_slice(&[0x91, 0x00]);
        assert_eq!(map_route(prod.route(&prod_a, &f_9100)), ModelRoute::Unicast(2));
        assert_eq!(model.route(&model_a, &f_9100), ModelRoute::Unicast(2));

        // 2. IPv6 0x86dd passes with source MAC check only.
        let mut f_ipv6 = Vec::new();
        f_ipv6.extend_from_slice(&b_mac);
        f_ipv6.extend_from_slice(&a_mac);
        f_ipv6.extend_from_slice(&[0x86, 0xdd]);
        f_ipv6.extend_from_slice(&[0x60; 40]);
        assert_eq!(map_route(prod.route(&prod_a, &f_ipv6)), ModelRoute::Unicast(2));
        assert_eq!(model.route(&model_a, &f_ipv6), ModelRoute::Unicast(2));

        // 3. ARP frame len 29 with spoofed sha -> SourceMac (checked before spa length).
        let mut f_arp_29 = vec![0u8; 29];
        f_arp_29[0..6].copy_from_slice(&b_mac);
        f_arp_29[6..12].copy_from_slice(&a_mac);
        f_arp_29[12..14].copy_from_slice(&[0x08, 0x06]);
        f_arp_29[22..28].copy_from_slice(&b_mac); // spoofed sha
        assert_eq!(map_route(prod.route(&prod_a, &f_arp_29)), ModelRoute::Drop(ModelDrop::SourceMac));
        assert_eq!(model.route(&model_a, &f_arp_29), ModelRoute::Drop(ModelDrop::SourceMac));

        // 4. ARP frame len 29 with valid sha -> Short (spa truncated).
        f_arp_29[22..28].copy_from_slice(&a_mac);
        assert_eq!(map_route(prod.route(&prod_a, &f_arp_29)), ModelRoute::Drop(ModelDrop::Short));
        assert_eq!(model.route(&model_a, &f_arp_29), ModelRoute::Drop(ModelDrop::Short));

        // 5. Multicast own.mac self-dest returns Flood (others still excludes own.mac).
        let mcast = [0x03, 0, 0, 0, 0, 1];
        let mut prod_m = ProdTable::default();
        let mut model_m: BoundedTable<4> = BoundedTable::default();
        prod_m.plug(mcast, 9u64);
        prod_m.plug(b_mac, 2u64);
        model_m.plug(mcast, 9u64);
        model_m.plug(b_mac, 2u64);
        let mut f_mcast = Vec::new();
        f_mcast.extend_from_slice(&mcast);
        f_mcast.extend_from_slice(&mcast);
        f_mcast.extend_from_slice(&[0x88, 0xb5]);
        assert_eq!(
            map_route(prod_m.route(&ProdStation { mac: mcast, address: a_ip }, &f_mcast)),
            ModelRoute::Flood
        );
        assert_eq!(
            model_m.route(&ModelStation { mac: mcast, address: a_ip }, &f_mcast),
            ModelRoute::Flood
        );
        let prod_others: Vec<u64> = prod_m.others(&mcast).copied().collect();
        assert_eq!(prod_others, vec![2u64]);
    }

    fn ethertype_strategy() -> impl Strategy<Value = [u8; 2]> {
        prop_oneof![
            4 => Just([0x08, 0x00]), // IPv4
            4 => Just([0x08, 0x06]), // ARP
            2 => Just([0x81, 0x00]), // 802.1Q VLAN
            2 => Just([0x88, 0xa8]), // 802.1ad QinQ
            1 => Just([0x91, 0x00]), // Legacy QinQ
            1 => Just([0x86, 0xdd]), // IPv6
            2 => any::<[u8; 2]>(),   // Arbitrary ethertype
        ]
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(4096))]

        /// 4,096 randomized differential cases exercising arbitrary frame lengths
        /// (`0..=64`), targeted/random ethertypes, valid/forged MACs & IPv4s,
        /// group/unicast/self/unplugged destinations, and `others()` set parity.
        #[test]
        fn differential_route_and_others_match_live_capsem_network(
            ip_a in any::<[u8; 4]>(),
            ip_b in any::<[u8; 4]>(),
            ip_c in any::<[u8; 4]>(),
            unplug_c in any::<bool>(),
            dest_choice in 0u8..6,
            src_valid in any::<bool>(),
            et in ethertype_strategy(),
            sha_valid in any::<bool>(),
            spa_valid in any::<bool>(),
            ipv4_src_valid in any::<bool>(),
            len in 0usize..=64,
            noise in prop::collection::vec(any::<u8>(), 64),
        ) {
            let mac_a = prod_mac_of(Ipv4Addr::from(ip_a));
            let mac_b = prod_mac_of(Ipv4Addr::from(ip_b));
            let mac_c = prod_mac_of(Ipv4Addr::from(ip_c));
            prop_assert_eq!(mac_a, model_mac_of(ip_a));
            prop_assert_eq!(mac_b, model_mac_of(ip_b));

            let mut prod = ProdTable::default();
            let mut model: BoundedTable<4> = BoundedTable::default();
            prod.plug(mac_a, 100);
            prod.plug(mac_b, 200);
            prod.plug(mac_c, 300);
            model.plug(mac_a, 100);
            model.plug(mac_b, 200);
            model.plug(mac_c, 300);
            if unplug_c {
                prop_assert_eq!(prod.unplug(&mac_c), model.unplug(&mac_c));
            }
            prop_assert_eq!(prod.len(), model.len());
            prop_assert_eq!(prod.is_empty(), model.is_empty());

            let mut frame = noise[..len].to_vec();
            if len >= 14 {
                let dest = match dest_choice {
                    0 => mac_b,
                    1 => mac_a,
                    2 => mac_c,
                    3 => [0xff; 6],
                    4 => [0x01, 0x00, 0x5e, 0, 0, 1],
                    _ => [frame[0], frame[1], frame[2], frame[3], frame[4], frame[5]],
                };
                frame[0..6].copy_from_slice(&dest);
                if src_valid {
                    frame[6..12].copy_from_slice(&mac_a);
                }
                frame[12..14].copy_from_slice(&et);
            }
            if len >= 28 && sha_valid {
                frame[22..28].copy_from_slice(&mac_a);
            }
            if len >= 30 && ipv4_src_valid && et == [0x08, 0x00] {
                frame[26..30].copy_from_slice(&ip_a);
            }
            if len >= 32 && spa_valid && et == [0x08, 0x06] {
                frame[28..32].copy_from_slice(&ip_a);
            }

            let prod_own = ProdStation { mac: mac_a, address: ip_a };
            let model_own = ModelStation { mac: mac_a, address: ip_a };

            let p_res = map_route(prod.route(&prod_own, &frame));
            let m_res = model.route(&model_own, &frame);
            prop_assert_eq!(p_res, m_res);

            let mut p_others: Vec<u64> = prod.others(&mac_a).copied().collect();
            let (m_slots, m_n) = model.others(&mac_a);
            let mut m_others: Vec<u64> = m_slots[..m_n].iter().map(|s| s.unwrap().1).collect();
            p_others.sort_unstable();
            m_others.sort_unstable();
            prop_assert_eq!(p_others, m_others);
        }

        /// 4,096 purely arbitrary byte-vector frames (no structured framing bias).
        #[test]
        fn differential_arbitrary_bytes_match_live_capsem_network(
            own_mac in any::<[u8; 6]>(),
            own_ip in any::<[u8; 4]>(),
            peer_mac in any::<[u8; 6]>(),
            frame in prop::collection::vec(any::<u8>(), 0..=48),
        ) {
            let mut prod = ProdTable::default();
            let mut model: BoundedTable<4> = BoundedTable::default();
            prod.plug(own_mac, 1);
            prod.plug(peer_mac, 2);
            model.plug(own_mac, 1);
            model.plug(peer_mac, 2);

            let p_res = map_route(prod.route(&ProdStation { mac: own_mac, address: own_ip }, &frame));
            let m_res = model.route(&ModelStation { mac: own_mac, address: own_ip }, &frame);
            prop_assert_eq!(p_res, m_res);
        }
    }
}
