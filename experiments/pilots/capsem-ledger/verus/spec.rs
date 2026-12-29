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

//! Pure declarative specifications for `capsem-ledger` host confinement,
//! path/generation validation, `capsem_proto::ledger_control` framing,
//! and coordinator admission / role authorization invariants.
//!
//! Zero TCB: contains ZERO `assume`, ZERO `admit`, ZERO `external_body`,
//! and ZERO `unsafe`.

use vstd::prelude::*;

verus! {

pub const LEDGER_CONTROL_FRAME_SIZE: usize = 32;
pub const LEDGER_CONTROL_MAX_FDS: usize = 1;
pub const CLIENT_LIMIT: usize = 64;

pub const MAGIC_0: u8 = b'L';
pub const MAGIC_1: u8 = b'G';
pub const LEDGER_PROTOCOL_VERSION: u16 = 4;

pub const KIND_ATTACH: u8 = 1;
pub const KIND_SHUTDOWN: u8 = 2;
pub const KIND_READY: u8 = 101;
pub const KIND_ADOPTED: u8 = 102;
pub const KIND_REJECTED: u8 = 103;
pub const KIND_STOPPED: u8 = 104;
pub const KIND_CLOSED: u8 = 105;

pub const GENERATION_LEN: usize = 16;
pub const GENERATION_HEX_LEN: usize = 32;

#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Generation(
    pub u8, pub u8, pub u8, pub u8,
    pub u8, pub u8, pub u8, pub u8,
    pub u8, pub u8, pub u8, pub u8,
    pub u8, pub u8, pub u8, pub u8,
);

impl Generation {
    pub open spec fn spec_is_zero(self) -> bool {
        self.0 == 0 && self.1 == 0 && self.2 == 0 && self.3 == 0
            && self.4 == 0 && self.5 == 0 && self.6 == 0 && self.7 == 0
            && self.8 == 0 && self.9 == 0 && self.10 == 0 && self.11 == 0
            && self.12 == 0 && self.13 == 0 && self.14 == 0 && self.15 == 0
    }

    pub open spec fn spec_byte(self, idx: int) -> u8 {
        if idx == 0 { self.0 }
        else if idx == 1 { self.1 }
        else if idx == 2 { self.2 }
        else if idx == 3 { self.3 }
        else if idx == 4 { self.4 }
        else if idx == 5 { self.5 }
        else if idx == 6 { self.6 }
        else if idx == 7 { self.7 }
        else if idx == 8 { self.8 }
        else if idx == 9 { self.9 }
        else if idx == 10 { self.10 }
        else if idx == 11 { self.11 }
        else if idx == 12 { self.12 }
        else if idx == 13 { self.13 }
        else if idx == 14 { self.14 }
        else { self.15 }
    }
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum ClientRole {
    VmOwner,
    Proxy,
    Coordinator,
    Reader,
    Maintainer,
    Supervisor,
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Capability {
    Admit,
    Flush,
    Read,
    Retain,
    Export,
    Snapshot,
    Shutdown,
}

pub open spec fn spec_role_code(role: ClientRole) -> u8 {
    match role {
        ClientRole::VmOwner => 1,
        ClientRole::Proxy => 2,
        ClientRole::Coordinator => 3,
        ClientRole::Reader => 4,
        ClientRole::Maintainer => 5,
        ClientRole::Supervisor => 6,
    }
}

pub open spec fn spec_decode_role(code: u8) -> Option<ClientRole> {
    if code == 1 { Some(ClientRole::VmOwner) }
    else if code == 2 { Some(ClientRole::Proxy) }
    else if code == 3 { Some(ClientRole::Coordinator) }
    else if code == 4 { Some(ClientRole::Reader) }
    else if code == 5 { Some(ClientRole::Maintainer) }
    else if code == 6 { Some(ClientRole::Supervisor) }
    else { None }
}

pub open spec fn spec_role_permits(role: ClientRole, cap: Capability) -> bool {
    match role {
        ClientRole::VmOwner | ClientRole::Proxy | ClientRole::Coordinator => {
            cap == Capability::Admit || cap == Capability::Flush
        }
        ClientRole::Reader => cap == Capability::Read || cap == Capability::Export,
        ClientRole::Maintainer => {
            cap == Capability::Read
                || cap == Capability::Retain
                || cap == Capability::Export
                || cap == Capability::Snapshot
        }
        ClientRole::Supervisor => cap == Capability::Shutdown,
    }
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub struct ChannelGrant {
    pub generation: Generation,
    pub client_id: u64,
    pub role: ClientRole,
}

impl ChannelGrant {
    pub open spec fn valid(self) -> bool {
        !self.generation.spec_is_zero() && self.client_id != 0
    }
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum ControlRequest {
    Attach(ChannelGrant),
    Shutdown { generation: Generation },
}

impl ControlRequest {
    pub open spec fn valid(self) -> bool {
        match self {
            ControlRequest::Attach(g) => g.valid(),
            ControlRequest::Shutdown { generation } => !generation.spec_is_zero(),
        }
    }

    pub open spec fn spec_generation(self) -> Generation {
        match self {
            ControlRequest::Attach(g) => g.generation,
            ControlRequest::Shutdown { generation } => generation,
        }
    }
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum RejectionReason {
    Capacity,
    ShuttingDown,
    DuplicateClient,
}

pub open spec fn spec_rejection_code(r: RejectionReason) -> u16 {
    match r {
        RejectionReason::Capacity => 1,
        RejectionReason::ShuttingDown => 2,
        RejectionReason::DuplicateClient => 3,
    }
}

pub open spec fn spec_decode_rejection(code: u16) -> Option<RejectionReason> {
    if code == 1 { Some(RejectionReason::Capacity) }
    else if code == 2 { Some(RejectionReason::ShuttingDown) }
    else if code == 3 { Some(RejectionReason::DuplicateClient) }
    else { None }
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum CloseReason {
    Disconnected,
    ShutdownRequested,
    ProtocolError,
}

pub open spec fn spec_close_code(r: CloseReason) -> u16 {
    match r {
        CloseReason::Disconnected => 1,
        CloseReason::ShutdownRequested => 2,
        CloseReason::ProtocolError => 3,
    }
}

pub open spec fn spec_decode_close(code: u16) -> Option<CloseReason> {
    if code == 1 { Some(CloseReason::Disconnected) }
    else if code == 2 { Some(CloseReason::ShutdownRequested) }
    else if code == 3 { Some(CloseReason::ProtocolError) }
    else { None }
}

#[allow(inconsistent_fields)]
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum ControlEvent {
    Ready { generation: Generation },
    Adopted { generation: Generation, client_id: u64 },
    Rejected { generation: Generation, client_id: u64, reason: RejectionReason },
    Stopped { generation: Generation },
    Closed { generation: Generation, client_id: u64, reason: CloseReason },
}

impl ControlEvent {
    pub open spec fn valid(self) -> bool {
        match self {
            ControlEvent::Ready { generation } => !generation.spec_is_zero(),
            ControlEvent::Adopted { generation, client_id } => {
                !generation.spec_is_zero() && client_id != 0
            }
            ControlEvent::Rejected { generation, client_id, .. } => {
                !generation.spec_is_zero() && client_id != 0
            }
            ControlEvent::Stopped { generation } => !generation.spec_is_zero(),
            ControlEvent::Closed { generation, client_id, .. } => {
                !generation.spec_is_zero() && client_id != 0
            }
        }
    }
}

pub open spec fn spec_is_lower_hex(b: u8) -> bool {
    (b'0' <= b && b <= b'9') || (b'a' <= b && b <= b'f')
}

pub open spec fn spec_hex_nibble(b: u8) -> u8
    recommends spec_is_lower_hex(b)
{
    if b'0' <= b && b <= b'9' {
        (b - b'0') as u8
    } else {
        (b - b'a' + 10) as u8
    }
}

pub open spec fn spec_has_session_db_suffix(s: Seq<u8>, start: int) -> bool
    recommends 0 <= start && start + 10 == s.len()
{
    s[start] == b's'
        && s[start + 1] == b'e'
        && s[start + 2] == b's'
        && s[start + 3] == b's'
        && s[start + 4] == b'i'
        && s[start + 5] == b'o'
        && s[start + 6] == b'n'
        && s[start + 7] == b'.'
        && s[start + 8] == b'd'
        && s[start + 9] == b'b'
}

pub open spec fn spec_all_slashes(s: Seq<u8>, end: int) -> bool
    recommends 0 <= end && end <= s.len()
{
    forall|k: int| 0 <= k < end ==> s[k] == b'/'
}

pub open spec fn spec_identity_valid(
    target_uid: u32,
    target_home_abs: bool,
    current_uid: u32,
    effective_uid: u32,
) -> bool {
    target_uid != 0
        && target_uid == current_uid
        && target_uid == effective_uid
        && target_home_abs
}

} // verus!
