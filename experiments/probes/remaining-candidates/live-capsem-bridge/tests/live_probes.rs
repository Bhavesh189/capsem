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

//! Live differential & bug-reproduction tests running directly against
//! unmodified `capsem-core` and `capsem-proto` pinned at `upstream-main = c1018eacb`.

use bytes::Bytes;
use capsem_core::host_state::{validate_guest_msg, validate_host_msg, HostState, HostStateMachine};
use capsem_core::net::mitm_proxy::body::ChunkDispatchBody;
use capsem_core::net::mitm_proxy::decompression_hook::{DecompressionConfig, DecompressionHook};
use capsem_core::net::mitm_proxy::hooks::ConnMeta;
use capsem_core::net::mitm_proxy::pipeline::Pipeline;
use capsem_core::net::parsers::dns_parser::{build_redirect_response, parse_query};
use capsem_core::net::policy::{DnsRedirect, NetworkMechanics};
use capsem_proto::{GuestToHost, HostToGuest};
use flate2::read::MultiGzDecoder;
use flate2::write::GzEncoder;
use flate2::Compression;
use futures::stream;
use hickory_proto::op::{Message, MessageType, OpCode, Query};
use hickory_proto::rr::{Name, RData, RecordType};
use http_body_util::{BodyExt, StreamBody};
use hyper::body::Frame;
use std::collections::{HashMap, VecDeque};
use std::io::{Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::sync::Arc;

fn gzip_member(data: &[u8]) -> Vec<u8> {
    let mut enc = GzEncoder::new(Vec::new(), Compression::default());
    enc.write_all(data).unwrap();
    enc.finish().unwrap()
}

fn make_a_query(id: u16, name: &str, qtype: RecordType) -> Vec<u8> {
    let mut msg = Message::new(id, MessageType::Query, OpCode::Query);
    msg.metadata.recursion_desired = true;
    msg.add_query(Query::query(Name::from_ascii(name).unwrap(), qtype));
    msg.to_vec().unwrap()
}

// ============================================================================
// C-05 Live Probes: redirect cross-family filtering + trailing dot normalization
// ============================================================================

#[test]
fn live_c05_build_redirect_response_cross_family_filtering() {
    let v4 = IpAddr::V4(Ipv4Addr::new(10, 20, 30, 40));
    let v6 = IpAddr::V6(Ipv6Addr::LOCALHOST);
    let mixed = vec![v4, v6];

    let a_query = make_a_query(0x1122, "trap.example.", RecordType::A);
    let a_resp = build_redirect_response(&a_query, &mixed, 60).unwrap();
    let parsed_a = Message::from_vec(&a_resp).unwrap();
    assert_eq!(parsed_a.metadata.id, 0x1122);
    assert_eq!(parsed_a.answers.len(), 1);
    assert!(matches!(parsed_a.answers[0].data, RData::A(_)));
    assert_eq!(parsed_a.answers[0].ttl, 60);

    let aaaa_query = make_a_query(0x3344, "trap.example.", RecordType::AAAA);
    let aaaa_resp = build_redirect_response(&aaaa_query, &mixed, 60).unwrap();
    let parsed_aaaa = Message::from_vec(&aaaa_resp).unwrap();
    assert_eq!(parsed_aaaa.metadata.id, 0x3344);
    assert_eq!(parsed_aaaa.answers.len(), 1);
    assert!(matches!(parsed_aaaa.answers[0].data, RData::AAAA(_)));

    let txt_query = make_a_query(0x5566, "trap.example.", RecordType::TXT);
    let txt_resp = build_redirect_response(&txt_query, &mixed, 60).unwrap();
    let parsed_txt = Message::from_vec(&txt_resp).unwrap();
    assert_eq!(parsed_txt.answers.len(), 0);
}

#[test]
fn live_c05_network_mechanics_redirect_trailing_dot_and_order() {
    let mut mech = NetworkMechanics::new();
    mech.dns_redirects.push(DnsRedirect::new(
        "*.TRAP.EXAMPLE.",
        None,
        vec![IpAddr::V4(Ipv4Addr::new(127, 0, 0, 9))],
        30,
    ));
    assert!(mech.find_dns_redirect("sub.trap.example.", 1).is_some());
    assert!(mech.find_dns_redirect("sub.trap.example", 28).is_some());
    assert!(mech.find_dns_redirect("trap.example.", 1).is_none());
    assert!(mech.find_dns_redirect("evil-trap.example", 1).is_none());

    // Confirm parse_query strips trailing dot identically
    let q = make_a_query(7, "SUB.TRAP.EXAMPLE.", RecordType::A);
    let parsed = parse_query(&q).unwrap();
    assert_eq!(parsed.qname, "sub.trap.example");
    assert!(mech.find_dns_redirect(&parsed.qname, parsed.qtype).is_some());
}

// ============================================================================
// C-06 Live Probes: Reproducing Live Bug B2a & B2b on verbatim DecompressionHook
// ============================================================================

async fn run_decompression_chunks(chunks: Vec<Bytes>) -> Bytes {
    let pipeline = Arc::new(
        Pipeline::builder()
            .register_chunk(Arc::new(DecompressionHook::new()))
            .build(),
    );
    let conn = ConnMeta {
        domain: "api.example".into(),
        port: 443,
        process_name: None,
        ..Default::default()
    };
    let s = stream::iter(chunks.into_iter().map(|c| Ok::<_, anyhow::Error>(Frame::data(c))));
    let body = ChunkDispatchBody::new(StreamBody::new(s), pipeline, conn, None)
        .seed(DecompressionConfig { gzip: true })
        .without_size_hint();
    body.collect().await.unwrap().to_bytes()
}

#[tokio::test]
async fn live_c06_repro_b2a_multimember_gzip_truncation() {
    let part1 = b"{\"ok\":true,\"note\":\"member1\"}";
    let part2 = b"EXFILTRATED_SECOND_MEMBER_BYPASS";
    let mut concatenated = gzip_member(part1);
    concatenated.extend_from_slice(&gzip_member(part2));

    // Reference (`decompress.rs:26`): MultiGzDecoder decodes BOTH members!
    let mut expected = Vec::new();
    MultiGzDecoder::new(concatenated.as_slice())
        .read_to_end(&mut expected)
        .unwrap();
    assert_eq!(expected, [part1.as_slice(), part2.as_slice()].concat());

    // Verbatim `DecompressionHook` at c1018eacb via live `ChunkDispatchBody` + `Pipeline`
    let split = gzip_member(part1).len();
    let out = run_decompression_chunks(vec![
        Bytes::copy_from_slice(&concatenated[..split]),
        Bytes::copy_from_slice(&concatenated[split..]),
    ])
    .await;

    // B2a CONFIRMED LIVE: DecompressionHook silently drops member2!
    assert_eq!(out.as_ref(), part1, "B2a: DecompressionHook emits ONLY member 1");
    assert_ne!(out.as_ref(), expected.as_slice(), "B2a: member 2 payload silently lost");
}

#[tokio::test]
async fn live_c06_repro_b2b_unbounded_header_buf_oom() {
    // 10-byte RFC 1952 header with FLG = FNAME (0x08), CM = 8 (deflate), zero NUL bytes
    let mut chunks = vec![Bytes::from_static(&[0x1f, 0x8b, 0x08, 0x08, 0, 0, 0, 0, 0, 0])];
    // Feed 24 x 4 KiB chunks (98,304 bytes > 64 KiB) with no 0x00 terminator
    let flood = vec![b'A'; 4096];
    for _ in 0..24 {
        chunks.push(Bytes::from(flood.clone()));
    }
    // ChunkDispatchBody holds all 98,314 bytes in `header_buf` until EOF `take_response_tail`,
    // never enforcing any header limit or calling `cap_decoded`.
    let received = run_decompression_chunks(chunks).await;
    assert_eq!(received.len(), 10 + 24 * 4096);
}

#[tokio::test]
async fn live_c06_utf8_multibyte_chunk_boundary_repro() {
    let s = "secret-€-token";
    let gz = gzip_member(s.as_bytes());
    let chunks: Vec<Bytes> = gz.into_iter().map(|b| Bytes::from(vec![b])).collect();
    let reassembled = run_decompression_chunks(chunks).await;
    assert_eq!(std::str::from_utf8(&reassembled).unwrap(), s);
}

// ============================================================================
// C-07 Live Probes: HostStateMachine equivalence + B5 4096-.clear() witness
// ============================================================================

#[test]
fn live_c07_host_state_machine_and_message_gate() {
    let mut sm = HostStateMachine::new_host();
    assert_eq!(sm.state(), HostState::Created);
    assert!(sm.transition(HostState::Running, "skip").is_err());
    assert_eq!(sm.state(), HostState::Created);

    sm.transition(HostState::Booting, "boot").unwrap();
    sm.transition(HostState::VsockConnected, "vsock").unwrap();

    // Ready allowed only in VsockConnected; BootReady only in Handshaking; Shutdown everywhere
    let ready = GuestToHost::Ready {
        version: "1".into(),
    };
    let boot_ready = GuestToHost::BootReady;
    let file_content = GuestToHost::FileContent {
        id: 1,
        path: "/workspace/x".into(),
        data: vec![1, 2],
    };
    assert!(validate_guest_msg(&ready, HostState::VsockConnected).is_ok());
    assert!(validate_guest_msg(&boot_ready, HostState::VsockConnected).is_err());
    assert!(validate_guest_msg(&file_content, HostState::VsockConnected).is_err());

    sm.transition(HostState::Handshaking, "ready").unwrap();
    assert!(validate_host_msg(&HostToGuest::BootConfigDone, HostState::Handshaking).is_ok());
    assert!(validate_host_msg(&HostToGuest::Shutdown, HostState::Handshaking).is_ok());
    assert!(validate_guest_msg(&boot_ready, HostState::Handshaking).is_ok());
    assert!(validate_guest_msg(&file_content, HostState::Handshaking).is_err());

    sm.transition(HostState::Running, "boot_ready").unwrap();
    assert!(validate_guest_msg(&file_content, HostState::Running).is_ok());
    sm.transition(HostState::ShuttingDown, "shutdown").unwrap();
    sm.transition(HostState::Stopped, "stopped").unwrap();
    assert!(HostState::Stopped.valid_transitions().is_empty());
}

#[test]
fn live_c07_repro_b5_4096_clear_vs_fifo_ring() {
    // Exact reproduction of `control_reader.rs:161-162` & `control_writer.rs:86-87`
    let mut unfixed_pending: HashMap<u64, i32> = HashMap::new();
    let mut fixed_fifo_map: HashMap<u64, i32> = HashMap::new();
    let mut fixed_fifo_order: VecDeque<u64> = VecDeque::new();

    for id in 0..4096u64 {
        if unfixed_pending.len() >= 4096 {
            unfixed_pending.clear();
        }
        unfixed_pending.insert(id, 0);

        if fixed_fifo_map.len() >= 4096 {
            if let Some(oldest) = fixed_fifo_order.pop_front() {
                fixed_fifo_map.remove(&oldest);
            }
        }
        fixed_fifo_map.insert(id, 0);
        fixed_fifo_order.push_back(id);
    }

    // Insert 4096th entry (4097th total): unfixed wipes 0..4095!
    if unfixed_pending.len() >= 4096 {
        unfixed_pending.clear();
    }
    unfixed_pending.insert(4096, 0);
    assert_eq!(unfixed_pending.len(), 1);
    assert!(!unfixed_pending.contains_key(&4095));

    // Repaired FIFO evicts ONLY id=0 and preserves 1..=4096
    if fixed_fifo_map.len() >= 4096 {
        if let Some(oldest) = fixed_fifo_order.pop_front() {
            fixed_fifo_map.remove(&oldest);
        }
    }
    fixed_fifo_map.insert(4096, 0);
    fixed_fifo_order.push_back(4096);
    assert_eq!(fixed_fifo_map.len(), 4096);
    assert!(!fixed_fifo_map.contains_key(&0));
    assert!(fixed_fifo_map.contains_key(&4095));
    assert!(fixed_fifo_map.contains_key(&4096));
}
