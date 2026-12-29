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

//! Differential grounding suite comparing the verified `capsem-ledger`
//! model (`capsem-ledger-kani`, mirroring the zero-TCB Verus specs) against
//! live unmodified `capsem-proto` and `std::path::Path` at pinned upstream
//! commit `c1018eacbcfb1d`.

#[cfg(test)]
mod tests {
    use capsem_ledger_kani::{
        decode_ledger_control_event as model_decode_event,
        decode_ledger_control_request as model_decode_request,
        encode_ledger_control_event as model_encode_event,
        encode_ledger_control_request as model_encode_request,
        parse_generation_bytes, session_directory_range,
        LedgerCapability as ModelCap, LedgerChannelGrant as ModelGrant,
        LedgerClientCloseReason as ModelClose, LedgerClientRole as ModelRole,
        LedgerControlEvent as ModelEvent, LedgerControlRejection as ModelRejection,
        LedgerControlRequest as ModelRequest, LEDGER_CONTROL_FRAME_SIZE, LEDGER_CONTROL_MAX_FDS,
    };
    use capsem_proto::ledger::{
        LedgerCapability as ProdCap, LedgerChannelGrant as ProdGrant,
        LedgerClientRole as ProdRole, LedgerGeneration as ProdGen,
    };
    use capsem_proto::ledger_control::{
        decode_ledger_control_event as prod_decode_event,
        decode_ledger_control_request as prod_decode_request,
        encode_ledger_control_event as prod_encode_event,
        encode_ledger_control_request as prod_encode_request,
        LedgerClientCloseReason as ProdClose, LedgerControlEvent as ProdEvent,
        LedgerControlRejection as ProdRejection, LedgerControlRequest as ProdRequest,
        LEDGER_CONTROL_FRAME_SIZE as PROD_FRAME_SIZE, LEDGER_CONTROL_MAX_FDS as PROD_MAX_FDS,
    };
    use proptest::prelude::*;
    use sha2::{Digest, Sha256};
    use std::path::{Path, PathBuf};

    const PINNED_FILES: &[(&str, &str)] = &[
        (
            "crates/capsem-ledger/src/main.rs",
            "627bc075a38e3dc0d45c014538bae29b18ecfdd8979577ce1e8b2bfa440f87b8",
        ),
        (
            "crates/capsem-ledger/src/codec/implementation.rs",
            "4b083e70261b83d68ccbeebc45b4477cedcc5d05b8450638aae4a5f61ece48bf",
        ),
        (
            "crates/capsem-ledger/src/preinstall.rs",
            "7d4f39ed5738d3565aa238cbb6e98246d37570400fbf32d6b4aae5ef2a7b07e9",
        ),
        (
            "crates/capsem-ledger/src/preinstall/saved_state.rs",
            "3cbe5b2dfcf7612ded4b86f48117b43529819d51c795e2dd780d0c345f76a9c2",
        ),
        (
            "crates/capsem-proto/src/ledger_control.rs",
            "7d56a99edbbe6cf8fe9572c175051cc9904b6a49d906fb5a6b3b2a1b9e2d21ab",
        ),
        (
            "crates/capsem-proto/src/ledger.rs",
            "1c285bf104a9b8e3142ce3d819fcd11bdec2f8146d91c7a598d522d7e2e0b649",
        ),
        (
            "crates/capsem-logger/src/ledger_server.rs",
            "7f2d9f030ea99aeff2560541e8c83daca8705dc7ae91524d809fee7f346b8071",
        ),
    ];

    fn map_role_to_prod(r: ModelRole) -> ProdRole {
        match r {
            ModelRole::VmOwner => ProdRole::VmOwner,
            ModelRole::Proxy => ProdRole::Proxy,
            ModelRole::Coordinator => ProdRole::Coordinator,
            ModelRole::Reader => ProdRole::Reader,
            ModelRole::Maintainer => ProdRole::Maintainer,
            ModelRole::Supervisor => ProdRole::Supervisor,
        }
    }

    fn map_role_from_prod(r: ProdRole) -> ModelRole {
        match r {
            ProdRole::VmOwner => ModelRole::VmOwner,
            ProdRole::Proxy => ModelRole::Proxy,
            ProdRole::Coordinator => ModelRole::Coordinator,
            ProdRole::Reader => ModelRole::Reader,
            ProdRole::Maintainer => ModelRole::Maintainer,
            ProdRole::Supervisor => ModelRole::Supervisor,
        }
    }

    fn map_rejection_to_prod(r: ModelRejection) -> ProdRejection {
        match r {
            ModelRejection::Capacity => ProdRejection::Capacity,
            ModelRejection::ShuttingDown => ProdRejection::ShuttingDown,
            ModelRejection::DuplicateClient => ProdRejection::DuplicateClient,
        }
    }

    fn map_rejection_from_prod(r: ProdRejection) -> ModelRejection {
        match r {
            ProdRejection::Capacity => ModelRejection::Capacity,
            ProdRejection::ShuttingDown => ModelRejection::ShuttingDown,
            ProdRejection::DuplicateClient => ModelRejection::DuplicateClient,
        }
    }

    fn map_close_to_prod(r: ModelClose) -> ProdClose {
        match r {
            ModelClose::Disconnected => ProdClose::Disconnected,
            ModelClose::ShutdownRequested => ProdClose::ShutdownRequested,
            ModelClose::ProtocolError => ProdClose::ProtocolError,
        }
    }

    fn map_close_from_prod(r: ProdClose) -> ModelClose {
        match r {
            ProdClose::Disconnected => ModelClose::Disconnected,
            ProdClose::ShutdownRequested => ModelClose::ShutdownRequested,
            ProdClose::ProtocolError => ModelClose::ProtocolError,
        }
    }

    fn map_request_from_prod(r: ProdRequest) -> ModelRequest {
        match r {
            ProdRequest::Attach(g) => ModelRequest::Attach(ModelGrant {
                generation: g.generation().as_bytes(),
                client_id: g.client_id(),
                role: map_role_from_prod(g.role()),
            }),
            ProdRequest::Shutdown { generation } => ModelRequest::Shutdown {
                generation: generation.as_bytes(),
            },
        }
    }

    fn map_event_from_prod(e: ProdEvent) -> ModelEvent {
        match e {
            ProdEvent::Ready { generation } => ModelEvent::Ready {
                generation: generation.as_bytes(),
            },
            ProdEvent::Adopted {
                generation,
                client_id,
            } => ModelEvent::Adopted {
                generation: generation.as_bytes(),
                client_id,
            },
            ProdEvent::Rejected {
                generation,
                client_id,
                reason,
            } => ModelEvent::Rejected {
                generation: generation.as_bytes(),
                client_id,
                reason: map_rejection_from_prod(reason),
            },
            ProdEvent::Stopped { generation } => ModelEvent::Stopped {
                generation: generation.as_bytes(),
            },
            ProdEvent::Closed {
                generation,
                client_id,
                reason,
            } => ModelEvent::Closed {
                generation: generation.as_bytes(),
                client_id,
                reason: map_close_from_prod(reason),
            },
        }
    }

    fn prod_session_directory(database: &Path) -> Option<PathBuf> {
        if !database.is_absolute()
            || database.file_name().and_then(|name| name.to_str()) != Some("session.db")
        {
            return None;
        }
        database
            .parent()
            .filter(|directory| *directory != Path::new("/"))
            .map(Path::to_path_buf)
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
    fn constants_and_role_capability_matrix_match_live_capsem_proto() {
        assert_eq!(LEDGER_CONTROL_FRAME_SIZE, PROD_FRAME_SIZE);
        assert_eq!(LEDGER_CONTROL_MAX_FDS, PROD_MAX_FDS);

        let roles = [
            (ModelRole::VmOwner, ProdRole::VmOwner),
            (ModelRole::Proxy, ProdRole::Proxy),
            (ModelRole::Coordinator, ProdRole::Coordinator),
            (ModelRole::Reader, ProdRole::Reader),
            (ModelRole::Maintainer, ProdRole::Maintainer),
            (ModelRole::Supervisor, ProdRole::Supervisor),
        ];
        let caps = [
            (ModelCap::Admit, ProdCap::Admit),
            (ModelCap::Flush, ProdCap::Flush),
            (ModelCap::Read, ProdCap::Read),
            (ModelCap::Retain, ProdCap::Retain),
            (ModelCap::Export, ProdCap::Export),
            (ModelCap::Snapshot, ProdCap::Snapshot),
            (ModelCap::Shutdown, ProdCap::Shutdown),
        ];
        for (mr, pr) in roles {
            for (mc, pc) in caps {
                assert_eq!(mr.permits(mc), pr.permits(pc), "mismatch for {mr:?}/{mc:?}");
            }
        }
    }

    #[test]
    fn path_and_generation_edge_cases_match_capsem_ledger() {
        for raw in [
            "session.db",
            "./session.db",
            ".//session.db",
            "/session.db",
            "//session.db",
            "///session.db",
            "/./session.db",
            "/.//session.db",
            "/././session.db",
            "//././/session.db",
            "/run/capsem/other.db",
            "/run/capsem/session.db.bak",
            "relative/dir/session.db",
            "/run/capsem/sessions/one/session.db",
            "/run/capsem/sessions/one//session.db",
            "/run/capsem/sessions/one/session.db/",
            "/a/./session.db",
            "/a/././session.db",
            "/a/././b/session.db",
            "/a/./b/./session.db",
            "/a/session.db/.",
            "/a/session.db/./",
            "/a/session.db/./.",
            "/a/b/../session.db",
            "/../session.db",
            "/.a/session.db",
            "/a./session.db",
            "/a\0/session.db",
            "/\0/session.db",
            "/a/session.db\0",
            "/",
            "",
        ] {
            let model = session_directory_range(raw.as_bytes()).map(|end| &raw[..end]);
            let prod = prod_session_directory(Path::new(raw));
            match (model, prod) {
                (Ok(m), Some(p)) => {
                    assert_eq!(Path::new(m), p.as_path(), "path={raw:?}");
                    assert_eq!(m, p.to_str().unwrap(), "exact slice mismatch for path={raw:?}");
                }
                (Err(_), None) => {}
                (m, p) => panic!("path mismatch for {raw:?}: model={m:?} prod={p:?}"),
            }
        }

        assert!(parse_generation_bytes(b"01010101010101010101010101010101").is_ok());
        for bad in [
            "",
            "00",
            "00000000000000000000000000000000",
            "0101010101010101010101010101010G",
            "0101010101010101010101010101010A",
        ] {
            assert!(parse_generation_bytes(bad.as_bytes()).is_err(), "accepted {bad}");
        }
    }

    fn role_strategy() -> impl Strategy<Value = ModelRole> {
        prop_oneof![
            Just(ModelRole::VmOwner),
            Just(ModelRole::Proxy),
            Just(ModelRole::Coordinator),
            Just(ModelRole::Reader),
            Just(ModelRole::Maintainer),
            Just(ModelRole::Supervisor),
        ]
    }

    fn rejection_strategy() -> impl Strategy<Value = ModelRejection> {
        prop_oneof![
            Just(ModelRejection::Capacity),
            Just(ModelRejection::ShuttingDown),
            Just(ModelRejection::DuplicateClient),
        ]
    }

    fn close_strategy() -> impl Strategy<Value = ModelClose> {
        prop_oneof![
            Just(ModelClose::Disconnected),
            Just(ModelClose::ShutdownRequested),
            Just(ModelClose::ProtocolError),
        ]
    }

    fn path_segment_strategy() -> impl Strategy<Value = String> {
        prop_oneof![
            3 => "[a-z0-9_]{1,8}",
            2 => Just(".".to_string()),
            1 => Just("..".to_string()),
            1 => Just("".to_string()),
            1 => Just("a\0".to_string()),
            1 => Just("\0".to_string()),
            1 => Just(".a".to_string()),
            1 => Just("a.".to_string()),
        ]
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(4096))]

        #[test]
        fn proptest_structured_control_roundtrip_matches_capsem_proto(
            gen in any::<[u8; 16]>().prop_filter("nonzero gen", |g| *g != [0u8; 16]),
            client_id in 1u64..=u64::MAX,
            role in role_strategy(),
            rejection in rejection_strategy(),
            close in close_strategy(),
            selector in 0u8..7,
        ) {
            let pgen = ProdGen::new(gen);
            let pgrant = ProdGrant::new(pgen, client_id, map_role_to_prod(role)).unwrap();
            let mgrant = ModelGrant::new(gen, client_id, role).unwrap();

            if selector < 2 {
                let (mreq, preq) = if selector == 0 {
                    (ModelRequest::Attach(mgrant), ProdRequest::Attach(pgrant))
                } else {
                    (ModelRequest::Shutdown { generation: gen }, ProdRequest::Shutdown { generation: pgen })
                };
                let mf = model_encode_request(mreq);
                let pf = prod_encode_request(preq);
                prop_assert_eq!(mf, pf);
                prop_assert_eq!(model_decode_request(&mf).unwrap(), mreq);
                prop_assert_eq!(prod_decode_request(&pf).unwrap(), preq);
            } else {
                let (mev, pev) = match selector {
                    2 => (
                        ModelEvent::Ready { generation: gen },
                        ProdEvent::Ready { generation: pgen },
                    ),
                    3 => (
                        ModelEvent::Adopted { generation: gen, client_id },
                        ProdEvent::Adopted { generation: pgen, client_id },
                    ),
                    4 => (
                        ModelEvent::Rejected { generation: gen, client_id, reason: rejection },
                        ProdEvent::Rejected { generation: pgen, client_id, reason: map_rejection_to_prod(rejection) },
                    ),
                    5 => (
                        ModelEvent::Stopped { generation: gen },
                        ProdEvent::Stopped { generation: pgen },
                    ),
                    _ => (
                        ModelEvent::Closed { generation: gen, client_id, reason: close },
                        ProdEvent::Closed { generation: pgen, client_id, reason: map_close_to_prod(close) },
                    ),
                };
                let mf = model_encode_event(mev);
                let pf = prod_encode_event(pev);
                prop_assert_eq!(mf, pf);
                prop_assert_eq!(model_decode_event(&mf).unwrap(), mev);
                prop_assert_eq!(prod_decode_event(&pf).unwrap(), pev);
            }
        }

        #[test]
        fn proptest_arbitrary_wire_frames_match_capsem_proto(
            mut wire in any::<[u8; 32]>(),
            use_magic in any::<bool>(),
            kind in prop_oneof![Just(1u8), Just(2u8), Just(101u8), Just(102u8), Just(103u8), Just(104u8), Just(105u8), any::<u8>()],
        ) {
            if use_magic {
                wire[0] = b'L';
                wire[1] = b'G';
                wire[2] = 0;
                wire[3] = 4;
                wire[4] = kind;
            }
            let mr = model_decode_request(&wire);
            let pr = prod_decode_request(&wire);
            match (mr, pr) {
                (Ok(m), Ok(p)) => prop_assert_eq!(m, map_request_from_prod(p)),
                (Err(_), Err(_)) => {}
                (m, p) => prop_assert!(false, "request decode mismatch: model={:?}, prod={:?}", m, p),
            }

            let me = model_decode_event(&wire);
            let pe = prod_decode_event(&wire);
            match (me, pe) {
                (Ok(m), Ok(p)) => prop_assert_eq!(m, map_event_from_prod(p)),
                (Err(_), Err(_)) => {}
                (m, p) => prop_assert!(false, "event decode mismatch: model={:?}, prod={:?}", m, p),
            }
        }

        #[test]
        fn proptest_session_directory_matches_std_path(
            leading_slashes in prop_oneof![Just(""), Just("/"), Just("//"), Just("///")],
            segs in prop::collection::vec(path_segment_strategy(), 0..5),
            filename in prop_oneof![
                Just("session.db"),
                Just("other.db"),
                Just("session.db.bak"),
                Just("session.db\0"),
                Just("."),
            ],
            trailing in prop_oneof![
                Just(""),
                Just("/"),
                Just("//"),
                Just("/."),
                Just("/./"),
                Just("/./."),
            ],
        ) {
            let mut s = String::from(leading_slashes);
            for seg in &segs {
                if !s.is_empty() && !s.ends_with('/') {
                    s.push('/');
                }
                s.push_str(seg);
            }
            if !s.is_empty() && !s.ends_with('/') {
                s.push('/');
            }
            s.push_str(filename);
            s.push_str(trailing);
            let model = session_directory_range(s.as_bytes()).map(|end| &s[..end]);
            let prod = prod_session_directory(Path::new(&s));
            match (model, prod) {
                (Ok(m), Some(p)) => {
                    prop_assert_eq!(Path::new(m), p.as_path());
                    prop_assert_eq!(m, p.to_str().unwrap());
                }
                (Err(_), None) => {}
                (m, p) => prop_assert!(false, "path mismatch for {:?}: model={:?}, prod={:?}", s, m, p),
            }
        }
    }
}
