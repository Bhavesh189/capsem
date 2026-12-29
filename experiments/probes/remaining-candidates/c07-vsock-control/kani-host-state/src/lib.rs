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

//! Kani mirror of `crates/capsem-core/src/host_state.rs` (`HostState`, `valid_transitions`,
//! `validate_host_msg`, `validate_guest_msg`) + scaled bounded ring (`CAP = 8`) for `B5`.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum HostState {
    Created = 0,
    Booting = 1,
    VsockConnected = 2,
    Handshaking = 3,
    Running = 4,
    ShuttingDown = 5,
    Stopped = 6,
    Error = 7,
}

impl HostState {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Created),
            1 => Some(Self::Booting),
            2 => Some(Self::VsockConnected),
            3 => Some(Self::Handshaking),
            4 => Some(Self::Running),
            5 => Some(Self::ShuttingDown),
            6 => Some(Self::Stopped),
            7 => Some(Self::Error),
            _ => None,
        }
    }

    pub fn dag_rank(self) -> u8 {
        match self {
            Self::Created => 0,
            Self::Booting => 1,
            Self::VsockConnected => 2,
            Self::Handshaking => 3,
            Self::Running => 4,
            Self::ShuttingDown => 5,
            Self::Error => 6,
            Self::Stopped => 7,
        }
    }

    pub fn valid_transitions(self) -> &'static [HostState] {
        #[cfg(mutant_c07_allow_stopped_to_running)]
        if self == Self::Stopped {
            return &[Self::Running];
        }
        match self {
            Self::Created => &[Self::Booting, Self::Error],
            Self::Booting => &[Self::VsockConnected, Self::Error, Self::Stopped],
            Self::VsockConnected => &[Self::Handshaking, Self::Error, Self::Stopped],
            Self::Handshaking => &[Self::Running, Self::Error, Self::Stopped],
            Self::Running => &[Self::ShuttingDown, Self::Error, Self::Stopped],
            Self::ShuttingDown => &[Self::Stopped, Self::Error],
            Self::Stopped => &[],
            Self::Error => &[Self::Stopped],
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum HostMsgTag {
    BootConfig = 0,
    SetEnv = 1,
    BootConfigDone = 2,
    FileWrite = 3,
    Shutdown = 4,
    Exec = 5,
    CancelExec = 6,
    FileRead = 7,
    FileDelete = 8,
    Resize = 9,
    Ping = 10,
    AckReply = 11,
    SnapshotTransition = 12,
    ConnectPort = 13,
    AbortPorts = 14,
}

impl HostMsgTag {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::BootConfig),
            1 => Some(Self::SetEnv),
            2 => Some(Self::BootConfigDone),
            3 => Some(Self::FileWrite),
            4 => Some(Self::Shutdown),
            5 => Some(Self::Exec),
            6 => Some(Self::CancelExec),
            7 => Some(Self::FileRead),
            8 => Some(Self::FileDelete),
            9 => Some(Self::Resize),
            10 => Some(Self::Ping),
            11 => Some(Self::AckReply),
            12 => Some(Self::SnapshotTransition),
            13 => Some(Self::ConnectPort),
            14 => Some(Self::AbortPorts),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum GuestMsgTag {
    Ready = 0,
    BootReady = 1,
    ExecOutput = 2,
    ExecDone = 3,
    FileContent = 4,
    FileOpDone = 5,
    Error = 6,
    Pong = 7,
    Ack = 8,
    ShutdownComplete = 9,
}

impl GuestMsgTag {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Ready),
            1 => Some(Self::BootReady),
            2 => Some(Self::ExecOutput),
            3 => Some(Self::ExecDone),
            4 => Some(Self::FileContent),
            5 => Some(Self::FileOpDone),
            6 => Some(Self::Error),
            7 => Some(Self::Pong),
            8 => Some(Self::Ack),
            9 => Some(Self::ShutdownComplete),
            _ => None,
        }
    }
}

pub fn validate_host_msg(tag: HostMsgTag, state: HostState) -> bool {
    match (tag, state) {
        (HostMsgTag::BootConfig, HostState::Handshaking) => true,
        (HostMsgTag::BootConfig, _) => false,
        (HostMsgTag::SetEnv, HostState::Handshaking) => true,
        (HostMsgTag::SetEnv, _) => false,
        (HostMsgTag::BootConfigDone, HostState::Handshaking) => true,
        (HostMsgTag::BootConfigDone, _) => false,
        (HostMsgTag::FileWrite, HostState::Handshaking) => true,
        (HostMsgTag::Shutdown, _) => true,
        (_, HostState::Running) => true,
        _ => false,
    }
}

pub fn validate_guest_msg(tag: GuestMsgTag, state: HostState) -> bool {
    #[cfg(mutant_c07_guest_file_in_handshaking)]
    if tag == GuestMsgTag::FileContent && state == HostState::Handshaking {
        return true;
    }
    match (tag, state) {
        (GuestMsgTag::Ready, HostState::VsockConnected) => true,
        (GuestMsgTag::Ready, _) => false,
        (GuestMsgTag::BootReady, HostState::Handshaking) => true,
        (GuestMsgTag::BootReady, _) => false,
        (_, HostState::Running) => true,
        _ => false,
    }
}

#[cfg(kani)]
mod proofs;
