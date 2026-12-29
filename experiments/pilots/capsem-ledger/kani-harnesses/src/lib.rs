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

//! Executable & Kani CBMC harnesses for `capsem-ledger` path/generation
//! validation, `capsem_proto::ledger_control` framing, and `CLIENT_LIMIT = 64`
//! admission state transitions.
//!
//! Zero `unsafe` code; all `kani::assume` calls are strictly bounded domain
//! constraints.

#![forbid(unsafe_code)]

pub const LEDGER_CONTROL_FRAME_SIZE: usize = 32;
pub const LEDGER_CONTROL_MAX_FDS: usize = 1;
pub const CLIENT_LIMIT: usize = 64;

pub const MAGIC: [u8; 2] = *b"LG";
pub const LEDGER_PROTOCOL_VERSION: u16 = 4;

const KIND_ATTACH: u8 = 1;
const KIND_SHUTDOWN: u8 = 2;
const KIND_READY: u8 = 101;
const KIND_ADOPTED: u8 = 102;
const KIND_REJECTED: u8 = 103;
const KIND_STOPPED: u8 = 104;
const KIND_CLOSED: u8 = 105;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathError {
    NotAbsolute,
    WrongFileName,
    RootParent,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenerationError {
    InvalidFormat,
    ZeroGeneration,
}

/// Strips trailing `/` and `/.` components while preserving the leading root `/`,
/// matching Unix `std::path::Path` normalization.
fn strip_trailing_slashes_and_dots(path: &[u8], mut end: usize) -> usize {
    while end > 1 && (path[end - 1] == b'/' || (path[end - 1] == b'.' && path[end - 2] == b'/')) {
        end -= 1;
    }
    end
}

/// Pure slice model of `capsem-ledger::session_directory(database: &Path)`.
/// Returns the parent directory byte range `0..parent_end` matching Unix
/// `std::path::Path::parent()` semantics for `session.db` byte-for-byte
/// (including trailing `/` and `/.` normalization and arbitrary non-root
/// parent bytes such as embedded `\0`, which upstream rejects downstream at
/// the OS `symlink_metadata` syscall boundary).
pub fn session_directory_range(path: &[u8]) -> Result<usize, PathError> {
    #[cfg(not(mutant_allow_relative_path))]
    {
        if path.is_empty() || path[0] != b'/' {
            return Err(PathError::NotAbsolute);
        }
    }
    #[cfg(mutant_allow_relative_path)]
    {
        if path.is_empty() {
            return Err(PathError::NotAbsolute);
        }
    }

    let end = strip_trailing_slashes_and_dots(path, path.len());

    #[cfg(not(mutant_allow_wrong_filename))]
    {
        if end < 11 || &path[end - 10..end] != b"session.db" {
            return Err(PathError::WrongFileName);
        }
    }
    #[cfg(mutant_allow_wrong_filename)]
    {
        if end < 3 || &path[end - 3..end] != b".db" {
            return Err(PathError::WrongFileName);
        }
    }

    let name_start = if end >= 10 && &path[end - 10..end] == b"session.db" {
        end - 10
    } else {
        // Mutant fallback for `.db`: scan back to previous `/`
        let mut s = end;
        while s > 0 && path[s - 1] != b'/' {
            s -= 1;
        }
        s
    };

    if name_start == 0 {
        return Err(PathError::RootParent);
    }
    if path[name_start - 1] != b'/' {
        return Err(PathError::WrongFileName);
    }

    let parent_end = strip_trailing_slashes_and_dots(path, name_start);
    if parent_end <= 1 {
        return Err(PathError::RootParent);
    }
    Ok(parent_end)
}

pub fn parse_generation_bytes(value: &[u8]) -> Result<[u8; 16], GenerationError> {
    if value.len() != 32 {
        return Err(GenerationError::InvalidFormat);
    }
    let mut k = 0;
    while k < 32 {
        let b = value[k];
        if !((b'0'..=b'9').contains(&b) || (b'a'..=b'f').contains(&b)) {
            return Err(GenerationError::InvalidFormat);
        }
        k += 1;
    }
    let mut bytes = [0u8; 16];
    let mut nonzero = false;
    let mut i = 0;
    while i < 16 {
        let hi = hex_nibble(value[i * 2]);
        let lo = hex_nibble(value[i * 2 + 1]);
        let byte = (hi << 4) | lo;
        if byte != 0 {
            nonzero = true;
        }
        bytes[i] = byte;
        i += 1;
    }
    if !nonzero {
        return Err(GenerationError::ZeroGeneration);
    }
    Ok(bytes)
}

const fn hex_nibble(b: u8) -> u8 {
    match b {
        b'0'..=b'9' => b - b'0',
        b'a'..=b'f' => b - b'a' + 10,
        _ => 0,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LedgerClientRole {
    VmOwner,
    Proxy,
    Coordinator,
    Reader,
    Maintainer,
    Supervisor,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LedgerCapability {
    Admit,
    Flush,
    Read,
    Retain,
    Export,
    Snapshot,
    Shutdown,
}

impl LedgerClientRole {
    pub const fn permits(self, capability: LedgerCapability) -> bool {
        match self {
            Self::VmOwner | Self::Proxy | Self::Coordinator => {
                matches!(capability, LedgerCapability::Admit | LedgerCapability::Flush)
            }
            Self::Reader => matches!(capability, LedgerCapability::Read | LedgerCapability::Export),
            Self::Maintainer => matches!(
                capability,
                LedgerCapability::Read
                    | LedgerCapability::Retain
                    | LedgerCapability::Export
                    | LedgerCapability::Snapshot
            ),
            Self::Supervisor => matches!(capability, LedgerCapability::Shutdown),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LedgerChannelGrant {
    pub generation: [u8; 16],
    pub client_id: u64,
    pub role: LedgerClientRole,
}

impl LedgerChannelGrant {
    pub fn new(generation: [u8; 16], client_id: u64, role: LedgerClientRole) -> Result<Self, LedgerControlError> {
        if generation == [0u8; 16] {
            return Err(LedgerControlError::ZeroGeneration);
        }
        #[cfg(not(mutant_allow_zero_client_id))]
        if client_id == 0 {
            return Err(LedgerControlError::ZeroClientId);
        }
        Ok(Self {
            generation,
            client_id,
            role,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LedgerControlRequest {
    Attach(LedgerChannelGrant),
    Shutdown { generation: [u8; 16] },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u16)]
pub enum LedgerControlRejection {
    Capacity = 1,
    ShuttingDown = 2,
    DuplicateClient = 3,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u16)]
pub enum LedgerClientCloseReason {
    Disconnected = 1,
    ShutdownRequested = 2,
    ProtocolError = 3,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LedgerControlEvent {
    Ready {
        generation: [u8; 16],
    },
    Adopted {
        generation: [u8; 16],
        client_id: u64,
    },
    Rejected {
        generation: [u8; 16],
        client_id: u64,
        reason: LedgerControlRejection,
    },
    Stopped {
        generation: [u8; 16],
    },
    Closed {
        generation: [u8; 16],
        client_id: u64,
        reason: LedgerClientCloseReason,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LedgerControlError {
    Magic,
    Version { expected: u16, actual: u16 },
    InvalidRequest(u8),
    InvalidEvent(u8),
    InvalidRole(u8),
    InvalidRejection(u16),
    InvalidCloseReason(u16),
    ReservedBytes,
    ZeroGeneration,
    ZeroClientId,
}

const fn role_code(role: LedgerClientRole) -> u8 {
    match role {
        LedgerClientRole::VmOwner => 1,
        LedgerClientRole::Proxy => 2,
        LedgerClientRole::Coordinator => 3,
        LedgerClientRole::Reader => 4,
        LedgerClientRole::Maintainer => 5,
        LedgerClientRole::Supervisor => 6,
    }
}

fn decode_role(code: u8) -> Result<LedgerClientRole, LedgerControlError> {
    match code {
        1 => Ok(LedgerClientRole::VmOwner),
        2 => Ok(LedgerClientRole::Proxy),
        3 => Ok(LedgerClientRole::Coordinator),
        4 => Ok(LedgerClientRole::Reader),
        5 => Ok(LedgerClientRole::Maintainer),
        6 => Ok(LedgerClientRole::Supervisor),
        _ => Err(LedgerControlError::InvalidRole(code)),
    }
}

fn encode_frame(
    kind: u8,
    role: u8,
    detail: u16,
    generation: [u8; 16],
    client_id: u64,
) -> [u8; LEDGER_CONTROL_FRAME_SIZE] {
    let mut frame = [0u8; LEDGER_CONTROL_FRAME_SIZE];
    frame[0] = MAGIC[0];
    frame[1] = MAGIC[1];
    let v = LEDGER_PROTOCOL_VERSION.to_be_bytes();
    frame[2] = v[0];
    frame[3] = v[1];
    frame[4] = kind;
    frame[5] = role;
    let d = detail.to_be_bytes();
    frame[6] = d[0];
    frame[7] = d[1];
    frame[8..24].copy_from_slice(&generation);
    frame[24..32].copy_from_slice(&client_id.to_be_bytes());
    frame
}

fn validate_header(frame: &[u8; LEDGER_CONTROL_FRAME_SIZE]) -> Result<(), LedgerControlError> {
    if [frame[0], frame[1]] != MAGIC {
        return Err(LedgerControlError::Magic);
    }
    let version = u16::from_be_bytes([frame[2], frame[3]]);
    if version != LEDGER_PROTOCOL_VERSION {
        return Err(LedgerControlError::Version {
            expected: LEDGER_PROTOCOL_VERSION,
            actual: version,
        });
    }
    Ok(())
}

pub fn encode_ledger_control_request(request: LedgerControlRequest) -> [u8; LEDGER_CONTROL_FRAME_SIZE] {
    match request {
        LedgerControlRequest::Attach(grant) => {
            encode_frame(KIND_ATTACH, role_code(grant.role), 0, grant.generation, grant.client_id)
        }
        LedgerControlRequest::Shutdown { generation } => encode_frame(KIND_SHUTDOWN, 0, 0, generation, 0),
    }
}

pub fn decode_ledger_control_request(
    frame: &[u8; LEDGER_CONTROL_FRAME_SIZE],
) -> Result<LedgerControlRequest, LedgerControlError> {
    validate_header(frame)?;
    let mut generation = [0u8; 16];
    generation.copy_from_slice(&frame[8..24]);
    let client_id = u64::from_be_bytes([
        frame[24], frame[25], frame[26], frame[27], frame[28], frame[29], frame[30], frame[31],
    ]);
    let detail = u16::from_be_bytes([frame[6], frame[7]]);
    match frame[4] {
        KIND_ATTACH if detail == 0 => {
            let role = decode_role(frame[5])?;
            Ok(LedgerControlRequest::Attach(LedgerChannelGrant::new(
                generation, client_id, role,
            )?))
        }
        KIND_SHUTDOWN if frame[5] == 0 && detail == 0 && client_id == 0 => {
            if generation == [0u8; 16] {
                return Err(LedgerControlError::ZeroGeneration);
            }
            Ok(LedgerControlRequest::Shutdown { generation })
        }
        kind => Err(LedgerControlError::InvalidRequest(kind)),
    }
}

pub fn encode_ledger_control_event(event: LedgerControlEvent) -> [u8; LEDGER_CONTROL_FRAME_SIZE] {
    match event {
        LedgerControlEvent::Ready { generation } => encode_frame(KIND_READY, 0, 0, generation, 0),
        LedgerControlEvent::Adopted { generation, client_id } => {
            encode_frame(KIND_ADOPTED, 0, 0, generation, client_id)
        }
        LedgerControlEvent::Rejected {
            generation,
            client_id,
            reason,
        } => encode_frame(KIND_REJECTED, 0, reason as u16, generation, client_id),
        LedgerControlEvent::Stopped { generation } => encode_frame(KIND_STOPPED, 0, 0, generation, 0),
        LedgerControlEvent::Closed {
            generation,
            client_id,
            reason,
        } => encode_frame(KIND_CLOSED, 0, reason as u16, generation, client_id),
    }
}

pub fn decode_ledger_control_event(
    frame: &[u8; LEDGER_CONTROL_FRAME_SIZE],
) -> Result<LedgerControlEvent, LedgerControlError> {
    validate_header(frame)?;
    #[cfg(not(mutant_skip_reserved_bytes))]
    if frame[5] != 0 {
        return Err(LedgerControlError::ReservedBytes);
    }
    let mut generation = [0u8; 16];
    generation.copy_from_slice(&frame[8..24]);
    if generation == [0u8; 16] {
        return Err(LedgerControlError::ZeroGeneration);
    }
    let client_id = u64::from_be_bytes([
        frame[24], frame[25], frame[26], frame[27], frame[28], frame[29], frame[30], frame[31],
    ]);
    let detail = u16::from_be_bytes([frame[6], frame[7]]);
    match frame[4] {
        KIND_READY if detail == 0 && client_id == 0 => Ok(LedgerControlEvent::Ready { generation }),
        KIND_ADOPTED if detail == 0 && client_id != 0 => {
            Ok(LedgerControlEvent::Adopted { generation, client_id })
        }
        KIND_REJECTED if client_id != 0 => Ok(LedgerControlEvent::Rejected {
            generation,
            client_id,
            reason: match detail {
                1 => LedgerControlRejection::Capacity,
                2 => LedgerControlRejection::ShuttingDown,
                3 => LedgerControlRejection::DuplicateClient,
                _ => return Err(LedgerControlError::InvalidRejection(detail)),
            },
        }),
        KIND_STOPPED if detail == 0 && client_id == 0 => Ok(LedgerControlEvent::Stopped { generation }),
        KIND_CLOSED if client_id != 0 => Ok(LedgerControlEvent::Closed {
            generation,
            client_id,
            reason: match detail {
                1 => LedgerClientCloseReason::Disconnected,
                2 => LedgerClientCloseReason::ShutdownRequested,
                3 => LedgerClientCloseReason::ProtocolError,
                _ => return Err(LedgerControlError::InvalidCloseReason(detail)),
            },
        }),
        kind => Err(LedgerControlError::InvalidEvent(kind)),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AttachOutcome {
    Adopted(u64),
    Rejected(LedgerControlRejection),
    ProtocolError,
}

/// Bounded coordinator state machine mirroring `capsem-ledger::run_control`
/// (`CLIENT_LIMIT = 64` active slots, monotonic `seen_ids` non-replay).
pub struct BoundedControlState<const CAP: usize> {
    pub generation: [u8; 16],
    pub active_ids: [u64; CAP],
    pub active_len: usize,
    pub seen_ids: [u64; CAP],
    pub seen_len: usize,
    pub stopped: bool,
}

impl<const CAP: usize> BoundedControlState<CAP> {
    pub const fn new(generation: [u8; 16]) -> Self {
        Self {
            generation,
            active_ids: [0; CAP],
            active_len: 0,
            seen_ids: [0; CAP],
            seen_len: 0,
            stopped: false,
        }
    }

    pub fn active_contains(&self, id: u64) -> bool {
        let mut i = 0;
        while i < self.active_len {
            if self.active_ids[i] == id {
                return true;
            }
            i += 1;
        }
        false
    }

    pub fn seen_contains(&self, id: u64) -> bool {
        let mut i = 0;
        while i < self.seen_len {
            if self.seen_ids[i] == id {
                return true;
            }
            i += 1;
        }
        false
    }

    pub fn attach(&mut self, req_gen: [u8; 16], fds_len: usize, client_id: u64) -> AttachOutcome {
        if self.stopped || req_gen != self.generation || fds_len != LEDGER_CONTROL_MAX_FDS || client_id == 0 {
            return AttachOutcome::ProtocolError;
        }
        if self.seen_contains(client_id) {
            return AttachOutcome::Rejected(LedgerControlRejection::DuplicateClient);
        }
        if self.active_len >= CAP {
            return AttachOutcome::Rejected(LedgerControlRejection::Capacity);
        }
        if self.seen_len >= CAP {
            // Bounded capacity array guard for finite model checking
            return AttachOutcome::Rejected(LedgerControlRejection::Capacity);
        }
        self.active_ids[self.active_len] = client_id;
        self.active_len += 1;
        self.seen_ids[self.seen_len] = client_id;
        self.seen_len += 1;
        AttachOutcome::Adopted(client_id)
    }

    pub fn client_finished(&mut self, client_id: u64, shutdown_requested: bool) {
        let mut i = 0;
        while i < self.active_len {
            if self.active_ids[i] == client_id {
                self.active_len -= 1;
                self.active_ids[i] = self.active_ids[self.active_len];
                self.active_ids[self.active_len] = 0;
                break;
            }
            i += 1;
        }
        #[cfg(mutant_allow_duplicate_after_exit)]
        {
            let mut j = 0;
            while j < self.seen_len {
                if self.seen_ids[j] == client_id {
                    self.seen_len -= 1;
                    self.seen_ids[j] = self.seen_ids[self.seen_len];
                    self.seen_ids[self.seen_len] = 0;
                    break;
                }
                j += 1;
            }
        }
        if shutdown_requested {
            self.stopped = true;
        }
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    fn any_role() -> LedgerClientRole {
        match kani::any::<u8>() % 6 {
            0 => LedgerClientRole::VmOwner,
            1 => LedgerClientRole::Proxy,
            2 => LedgerClientRole::Coordinator,
            3 => LedgerClientRole::Reader,
            4 => LedgerClientRole::Maintainer,
            _ => LedgerClientRole::Supervisor,
        }
    }

    #[kani::proof]
    #[kani::unwind(18)]
    fn kani_session_directory_guards() {
        let buf: [u8; 16] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= 16);
        let slice = &buf[..len];

        let res = session_directory_range(slice);
        match res {
            Ok(parent_end) => {
                assert!(parent_end > 1);
                assert!(parent_end + 11 <= len);
                assert!(slice[0] == b'/');
                assert!(slice[parent_end - 1] != b'/');
                assert!(!(slice[parent_end - 1] == b'.' && slice[parent_end - 2] == b'/'));
                let mut has_non_slash = false;
                let mut k = 0;
                while k < parent_end {
                    if slice[k] != b'/' {
                        has_non_slash = true;
                    }
                    k += 1;
                }
                assert!(has_non_slash);
                kani::cover!(true, "session_directory accepted valid path");
            }
            Err(PathError::NotAbsolute) => {
                assert!(len == 0 || slice[0] != b'/');
                kani::cover!(true, "session_directory rejected relative/empty path");
            }
            Err(PathError::WrongFileName) => {
                kani::cover!(true, "session_directory rejected wrong filename");
            }
            Err(PathError::RootParent) => {
                kani::cover!(true, "session_directory rejected root parent");
            }
        }

        // Direct assertions on relative, root-equivalent `/./`, filename, and NUL edge cases
        assert_eq!(session_directory_range(b"session.db"), Err(PathError::NotAbsolute));
        assert_eq!(session_directory_range(b"./session.db"), Err(PathError::NotAbsolute));
        assert_eq!(session_directory_range(b".//session.db"), Err(PathError::NotAbsolute));
        assert_eq!(session_directory_range(b"/session.db"), Err(PathError::RootParent));
        assert_eq!(session_directory_range(b"///session.db"), Err(PathError::RootParent));
        assert_eq!(session_directory_range(b"/./session.db"), Err(PathError::RootParent));
        assert_eq!(session_directory_range(b"/.//session.db"), Err(PathError::RootParent));
        assert_eq!(session_directory_range(b"/././session.db"), Err(PathError::RootParent));
        assert_eq!(session_directory_range(b"/a/other.db"), Err(PathError::WrongFileName));
        assert_eq!(session_directory_range(b"/a/session.db"), Ok(2));
        assert_eq!(session_directory_range(b"/a/./session.db"), Ok(2));
        assert_eq!(session_directory_range(b"/a/session.db/."), Ok(2));
        assert_eq!(session_directory_range(b"/a/././b/session.db"), Ok(8));
        assert_eq!(session_directory_range(b"/a\0/session.db"), Ok(3));
        assert_eq!(session_directory_range(b"/\0/session.db"), Ok(2));
        assert_eq!(session_directory_range(b"/a/b/../session.db"), Ok(7));
    }

    #[kani::proof]
    #[kani::unwind(36)]
    fn kani_parse_generation_guards() {
        let gbuf: [u8; 34] = kani::any();
        let glen: usize = kani::any();
        kani::assume(glen <= 34);
        let gslice = &gbuf[..glen];
        let gres = parse_generation_bytes(gslice);
        match gres {
            Ok(bytes) => {
                assert!(glen == 32);
                assert!(bytes != [0u8; 16]);
                kani::cover!(true, "parse_generation accepted valid 32-hex");
            }
            Err(GenerationError::InvalidFormat) => {
                kani::cover!(true, "parse_generation rejected invalid format");
            }
            Err(GenerationError::ZeroGeneration) => {
                assert!(glen == 32);
                kani::cover!(true, "parse_generation rejected zero generation");
            }
        }
        assert!(parse_generation_bytes(b"00000000000000000000000000000000").is_err());
        assert!(parse_generation_bytes(b"0101010101010101010101010101010A").is_err());
    }

    #[kani::proof]
    fn kani_ledger_control_request_roundtrip_and_bounds() {
        assert_eq!(LEDGER_CONTROL_FRAME_SIZE, 32);
        assert_eq!(LEDGER_CONTROL_MAX_FDS, 1);

        let gen: [u8; 16] = kani::any();
        let client_id: u64 = kani::any();
        let role = any_role();

        if let Ok(grant) = LedgerChannelGrant::new(gen, client_id, role) {
            assert!(grant.generation != [0u8; 16]);
            assert!(grant.client_id != 0);
            let req = LedgerControlRequest::Attach(grant);
            let frame = encode_ledger_control_request(req);
            assert_eq!(frame.len(), LEDGER_CONTROL_FRAME_SIZE);
            assert_eq!(decode_ledger_control_request(&frame), Ok(req));
            kani::cover!(true, "Attach round-trip succeeded");
        } else {
            kani::cover!(true, "Invalid Attach grant rejected");
        }

        if gen != [0u8; 16] {
            let shut = LedgerControlRequest::Shutdown { generation: gen };
            let frame = encode_ledger_control_request(shut);
            assert_eq!(decode_ledger_control_request(&frame), Ok(shut));
            kani::cover!(true, "Shutdown round-trip succeeded");
        }

        // Arbitrary 32-byte wire input: panic-free and fail-closed on invariants.
        let wire: [u8; 32] = kani::any();
        match decode_ledger_control_request(&wire) {
            Ok(LedgerControlRequest::Attach(g)) => {
                assert!(g.generation != [0u8; 16]);
                assert!(g.client_id != 0);
                assert_eq!([wire[0], wire[1]], MAGIC);
                assert_eq!(u16::from_be_bytes([wire[2], wire[3]]), LEDGER_PROTOCOL_VERSION);
                assert_eq!(u16::from_be_bytes([wire[6], wire[7]]), 0);
                kani::cover!(true, "Arbitrary wire decoded as Attach");
            }
            Ok(LedgerControlRequest::Shutdown { generation }) => {
                assert!(generation != [0u8; 16]);
                assert_eq!(wire[5], 0);
                assert_eq!(&wire[24..32], &[0u8; 8]);
                kani::cover!(true, "Arbitrary wire decoded as Shutdown");
            }
            Err(_) => {
                kani::cover!(true, "Arbitrary wire rejected by request decoder");
            }
        }
    }

    #[kani::proof]
    fn kani_ledger_control_event_roundtrip_and_reserved() {
        let gen: [u8; 16] = kani::any();
        let client_id: u64 = kani::any();
        kani::assume(gen != [0u8; 16]);
        kani::assume(client_id != 0);

        let reason = match kani::any::<u8>() % 3 {
            0 => LedgerControlRejection::Capacity,
            1 => LedgerControlRejection::ShuttingDown,
            _ => LedgerControlRejection::DuplicateClient,
        };
        let close = match kani::any::<u8>() % 3 {
            0 => LedgerClientCloseReason::Disconnected,
            1 => LedgerClientCloseReason::ShutdownRequested,
            _ => LedgerClientCloseReason::ProtocolError,
        };

        let events = [
            LedgerControlEvent::Ready { generation: gen },
            LedgerControlEvent::Adopted { generation: gen, client_id },
            LedgerControlEvent::Rejected { generation: gen, client_id, reason },
            LedgerControlEvent::Stopped { generation: gen },
            LedgerControlEvent::Closed { generation: gen, client_id, reason: close },
        ];
        let idx = (kani::any::<u8>() % 5) as usize;
        let ev = events[idx];
        let frame = encode_ledger_control_event(ev);
        assert_eq!(frame[5], 0);
        assert_eq!(decode_ledger_control_event(&frame), Ok(ev));
        kani::cover!(idx == 0, "Ready event round-tripped");
        kani::cover!(idx == 2, "Rejected event round-tripped");
        kani::cover!(idx == 4, "Closed event round-tripped");

        // Arbitrary wire input must fail closed when reserved byte wire[5] != 0
        let wire: [u8; 32] = kani::any();
        let dec = decode_ledger_control_event(&wire);
        if let Ok(decoded_ev) = dec {
            assert_eq!(wire[5], 0);
            match decoded_ev {
                LedgerControlEvent::Ready { generation } | LedgerControlEvent::Stopped { generation } => {
                    assert!(generation != [0u8; 16]);
                }
                LedgerControlEvent::Adopted { generation, client_id }
                | LedgerControlEvent::Rejected { generation, client_id, .. }
                | LedgerControlEvent::Closed { generation, client_id, .. } => {
                    assert!(generation != [0u8; 16]);
                    assert!(client_id != 0);
                }
            }
            kani::cover!(true, "Arbitrary wire decoded as valid event");
        } else {
            kani::cover!(true, "Arbitrary wire rejected by event decoder");
        }
    }

    #[kani::proof]
    #[kani::unwind(66)]
    fn kani_client_limit_64_and_replay_transitions() {
        let gen = [7u8; 16];
        let mut state: BoundedControlState<CLIENT_LIMIT> = BoundedControlState::new(gen);

        // Saturate all CLIENT_LIMIT = 64 active client slots
        let mut i: u64 = 1;
        while i <= CLIENT_LIMIT as u64 {
            assert_eq!(state.attach(gen, 1, i), AttachOutcome::Adopted(i));
            i += 1;
        }
        assert_eq!(state.active_len, CLIENT_LIMIT);
        assert_eq!(state.seen_len, CLIENT_LIMIT);

        // 65th distinct client is rejected with Capacity
        assert_eq!(
            state.attach(gen, 1, 65),
            AttachOutcome::Rejected(LedgerControlRejection::Capacity)
        );
        assert_eq!(state.active_len, CLIENT_LIMIT);
        kani::cover!(true, "CLIENT_LIMIT=64 capacity enforced");

        // Wrong generation or wrong FD count fails with ProtocolError without mutating state
        assert_eq!(state.attach([8u8; 16], 1, 65), AttachOutcome::ProtocolError);
        assert_eq!(state.attach(gen, 0, 65), AttachOutcome::ProtocolError);
        assert_eq!(state.attach(gen, 2, 65), AttachOutcome::ProtocolError);
        kani::cover!(true, "Wrong generation and FD count rejected");

        // Disconnect client 1: active_len drops to 63, but replay of client 1 must stay blocked!
        state.client_finished(1, false);
        assert_eq!(state.active_len, CLIENT_LIMIT - 1);
        assert_eq!(
            state.attach(gen, 1, 1),
            AttachOutcome::Rejected(LedgerControlRejection::DuplicateClient)
        );
        kani::cover!(true, "Disconnected client replay rejected as DuplicateClient");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_smoke_ledger_guards_and_codec() {
        assert_eq!(session_directory_range(b"/run/capsem/one/session.db"), Ok(15));
        assert_eq!(session_directory_range(b"session.db"), Err(PathError::NotAbsolute));
        assert_eq!(session_directory_range(b"./session.db"), Err(PathError::NotAbsolute));
        assert_eq!(session_directory_range(b".//session.db"), Err(PathError::NotAbsolute));
        assert_eq!(session_directory_range(b"/session.db"), Err(PathError::RootParent));
        assert_eq!(session_directory_range(b"/./session.db"), Err(PathError::RootParent));
        assert_eq!(session_directory_range(b"/.//session.db"), Err(PathError::RootParent));
        assert_eq!(session_directory_range(b"/././session.db"), Err(PathError::RootParent));
        assert_eq!(session_directory_range(b"/run/capsem/other.db"), Err(PathError::WrongFileName));
        assert_eq!(session_directory_range(b"/a/./session.db"), Ok(2));
        assert_eq!(session_directory_range(b"/a/session.db/."), Ok(2));
        assert_eq!(session_directory_range(b"/a/././b/session.db"), Ok(8));
        assert_eq!(session_directory_range(b"/a\0/session.db"), Ok(3));
        assert_eq!(session_directory_range(b"/\0/session.db"), Ok(2));
        assert_eq!(session_directory_range(b"/a/b/../session.db"), Ok(7));
        assert!(parse_generation_bytes(b"01010101010101010101010101010101").is_ok());
        assert!(parse_generation_bytes(b"00000000000000000000000000000000").is_err());

        let grant = LedgerChannelGrant::new([3u8; 16], 42, LedgerClientRole::Coordinator).unwrap();
        let req = LedgerControlRequest::Attach(grant);
        assert_eq!(decode_ledger_control_request(&encode_ledger_control_request(req)), Ok(req));

        let mut st: BoundedControlState<CLIENT_LIMIT> = BoundedControlState::new([3u8; 16]);
        for id in 1..=CLIENT_LIMIT as u64 {
            assert_eq!(st.attach([3u8; 16], 1, id), AttachOutcome::Adopted(id));
        }
        assert_eq!(
            st.attach([3u8; 16], 1, 99),
            AttachOutcome::Rejected(LedgerControlRejection::Capacity)
        );
        st.client_finished(1, false);
        assert_eq!(
            st.attach([3u8; 16], 1, 1),
            AttachOutcome::Rejected(LedgerControlRejection::DuplicateClient)
        );
    }
}
