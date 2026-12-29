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

#[cfg(kani)]
mod proofs {
    use crate::{
        validate_guest_msg, validate_host_msg, GuestMsgTag, HostMsgTag, HostState,
    };

    #[kani::proof]
    #[kani::unwind(6)]
    fn kani_c07_host_state_dag_and_sink() {
        let f: u8 = kani::any();
        let t: u8 = kani::any();
        let from = HostState::from_u8(f);
        let to = HostState::from_u8(t);
        kani::assume(from.is_some() && to.is_some());
        let from = from.unwrap();
        let to = to.unwrap();

        let valid = from.valid_transitions().contains(&to);
        if from == HostState::Stopped {
            assert!(!valid, "Stopped must be an absorbing sink");
        }
        if valid {
            assert!(from.dag_rank() < to.dag_rank(), "transitions must form a strict DAG");
            kani::cover!(from == HostState::Created && to == HostState::Booting, "Created->Booting");
            kani::cover!(from == HostState::Running && to == HostState::ShuttingDown, "Running->ShuttingDown");
        } else {
            kani::cover!(true, "invalid transition rejected");
        }
    }

    #[kani::proof]
    fn kani_c07_message_phase_isolation() {
        let s_raw: u8 = kani::any();
        let h_raw: u8 = kani::any();
        let g_raw: u8 = kani::any();
        let state = HostState::from_u8(s_raw);
        let h_tag = HostMsgTag::from_u8(h_raw);
        let g_tag = GuestMsgTag::from_u8(g_raw);
        kani::assume(state.is_some() && h_tag.is_some() && g_tag.is_some());
        let state = state.unwrap();
        let h_tag = h_tag.unwrap();
        let g_tag = g_tag.unwrap();

        let h_ok = validate_host_msg(h_tag, state);
        let g_ok = validate_guest_msg(g_tag, state);

        if state != HostState::Running {
            assert_eq!(
                g_ok,
                (state == HostState::VsockConnected && g_tag == GuestMsgTag::Ready)
                    || (state == HostState::Handshaking && g_tag == GuestMsgTag::BootReady),
                "non-Running guest messages strictly limited to Ready/BootReady"
            );
            assert_eq!(
                h_ok,
                h_tag == HostMsgTag::Shutdown
                    || (state == HostState::Handshaking
                        && matches!(
                            h_tag,
                            HostMsgTag::BootConfig
                                | HostMsgTag::SetEnv
                                | HostMsgTag::BootConfigDone
                                | HostMsgTag::FileWrite
                        )),
                "non-Running host messages strictly limited to Shutdown and Handshaking boot msgs"
            );
            kani::cover!(!g_ok && g_tag == GuestMsgTag::FileContent, "FileContent blocked pre-Running");
        } else {
            assert_eq!(
                g_ok,
                !matches!(g_tag, GuestMsgTag::Ready | GuestMsgTag::BootReady),
                "Running admits runtime guest messages and rejects handshake-only Ready/BootReady"
            );
            kani::cover!(h_ok && h_tag == HostMsgTag::Exec, "Running admits Exec");
            assert!(!validate_host_msg(HostMsgTag::BootConfig, HostState::Running));
        }
    }
}
