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

//! Executable + verified model of `capsem_proto::ledger_control`:
//!   - Fixed 32-byte wire frame (`LEDGER_CONTROL_FRAME_SIZE = 32`, `LEDGER_CONTROL_MAX_FDS = 1`).
//!   - Panic-freedom on all `2^256` possible 32-byte inputs.
//!   - Exact round-trip (`decode_request(encode_request(r)) == Ok(r)` and
//!     `decode_event(encode_event(e)) == Ok(e)`) for all valid messages.
//!   - Fail-closed rejection of invalid magic, protocol version, zero
//!     generation, zero client_id, invalid role/rejection/close codes, and
//!     non-zero reserved bytes.
//!
//! Zero TCB: ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe`.

use vstd::prelude::*;
use crate::spec::*;

verus! {

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum ControlError {
    Magic,
    Version,
    InvalidRequest,
    InvalidEvent,
    InvalidRole,
    InvalidRejection,
    InvalidCloseReason,
    ReservedBytes,
    InvalidGrant,
}

pub open spec fn spec_u16_be(b0: u8, b1: u8) -> u16 {
    (((b0 as u16) << 8u16) | (b1 as u16)) as u16
}

pub fn decode_u16_be(frame: &[u8], offset: usize) -> (val: u16)
    requires offset + 2 <= frame.len()
    ensures
        val == spec_u16_be(frame[offset as int], frame[offset as int + 1]),
        ((val >> 8u16) as u8) == frame[offset as int],
        (val as u8) == frame[offset as int + 1],
{
    let b0 = frame[offset];
    let b1 = frame[offset + 1];
    let val = ((b0 as u16) << 8u16) | (b1 as u16);
    assert(((((b0 as u16) << 8u16) | (b1 as u16)) >> 8u16) as u8 == b0) by (bit_vector);
    assert(((((b0 as u16) << 8u16) | (b1 as u16)) as u8) == b1) by (bit_vector);
    val
}

pub fn encode_u16_be(val: u16) -> (bytes: [u8; 2])
    ensures
        bytes[0] == ((val >> 8u16) as u8),
        bytes[1] == (val as u8),
        spec_u16_be(bytes[0], bytes[1]) == val,
{
    let b0 = (val >> 8u16) as u8;
    let b1 = val as u8;
    assert(((((val >> 8u16) as u8 as u16) << 8u16) | ((val as u8) as u16)) == val) by (bit_vector);
    [b0, b1]
}

pub open spec fn spec_u64_be(
    b0: u8, b1: u8, b2: u8, b3: u8,
    b4: u8, b5: u8, b6: u8, b7: u8,
) -> u64 {
    (((b0 as u64) << 56u64)
        | ((b1 as u64) << 48u64)
        | ((b2 as u64) << 40u64)
        | ((b3 as u64) << 32u64)
        | ((b4 as u64) << 24u64)
        | ((b5 as u64) << 16u64)
        | ((b6 as u64) << 8u64)
        | (b7 as u64)) as u64
}

pub fn decode_u64_be(frame: &[u8], offset: usize) -> (val: u64)
    requires offset + 8 <= frame.len()
    ensures
        val == spec_u64_be(
            frame[offset as int],
            frame[offset as int + 1],
            frame[offset as int + 2],
            frame[offset as int + 3],
            frame[offset as int + 4],
            frame[offset as int + 5],
            frame[offset as int + 6],
            frame[offset as int + 7],
        ),
{
    let b0 = frame[offset];
    let b1 = frame[offset + 1];
    let b2 = frame[offset + 2];
    let b3 = frame[offset + 3];
    let b4 = frame[offset + 4];
    let b5 = frame[offset + 5];
    let b6 = frame[offset + 6];
    let b7 = frame[offset + 7];
    ((b0 as u64) << 56u64)
        | ((b1 as u64) << 48u64)
        | ((b2 as u64) << 40u64)
        | ((b3 as u64) << 32u64)
        | ((b4 as u64) << 24u64)
        | ((b5 as u64) << 16u64)
        | ((b6 as u64) << 8u64)
        | (b7 as u64)
}

pub proof fn lemma_u64_be_roundtrip(val: u64)
    ensures
        spec_u64_be(
            (val >> 56u64) as u8,
            (val >> 48u64) as u8,
            (val >> 40u64) as u8,
            (val >> 32u64) as u8,
            (val >> 24u64) as u8,
            (val >> 16u64) as u8,
            (val >> 8u64) as u8,
            val as u8,
        ) == val,
{
    assert(
        ((((((val >> 56u64) as u8) as u64) << 56u64)
            | (((((val >> 48u64) as u8) as u64) << 48u64))
            | (((((val >> 40u64) as u8) as u64) << 40u64))
            | (((((val >> 32u64) as u8) as u64) << 32u64))
            | (((((val >> 24u64) as u8) as u64) << 24u64))
            | (((((val >> 16u64) as u8) as u64) << 16u64))
            | (((((val >> 8u64) as u8) as u64) << 8u64))
            | (((val as u8) as u64)))) == val
    ) by (bit_vector);
}

fn role_code(role: ClientRole) -> (c: u8)
    ensures c == spec_role_code(role)
{
    match role {
        ClientRole::VmOwner => 1,
        ClientRole::Proxy => 2,
        ClientRole::Coordinator => 3,
        ClientRole::Reader => 4,
        ClientRole::Maintainer => 5,
        ClientRole::Supervisor => 6,
    }
}

fn decode_role(code: u8) -> (res: Result<ClientRole, ControlError>)
    ensures
        match res {
            Ok(r) => spec_decode_role(code) == Some(r) && spec_role_code(r) == code,
            Err(ControlError::InvalidRole) => spec_decode_role(code).is_none(),
            Err(_) => false,
        }
{
    match code {
        1 => Ok(ClientRole::VmOwner),
        2 => Ok(ClientRole::Proxy),
        3 => Ok(ClientRole::Coordinator),
        4 => Ok(ClientRole::Reader),
        5 => Ok(ClientRole::Maintainer),
        6 => Ok(ClientRole::Supervisor),
        _ => Err(ControlError::InvalidRole),
    }
}

fn rejection_code(reason: RejectionReason) -> (c: u16)
    ensures c == spec_rejection_code(reason)
{
    match reason {
        RejectionReason::Capacity => 1,
        RejectionReason::ShuttingDown => 2,
        RejectionReason::DuplicateClient => 3,
    }
}

fn close_code(reason: CloseReason) -> (c: u16)
    ensures c == spec_close_code(reason)
{
    match reason {
        CloseReason::Disconnected => 1,
        CloseReason::ShutdownRequested => 2,
        CloseReason::ProtocolError => 3,
    }
}

fn is_zero_gen(g: Generation) -> (z: bool)
    ensures z <==> g.spec_is_zero()
{
    g.0 == 0 && g.1 == 0 && g.2 == 0 && g.3 == 0
        && g.4 == 0 && g.5 == 0 && g.6 == 0 && g.7 == 0
        && g.8 == 0 && g.9 == 0 && g.10 == 0 && g.11 == 0
        && g.12 == 0 && g.13 == 0 && g.14 == 0 && g.15 == 0
}

fn encode_raw(
    kind: u8,
    role: u8,
    detail: u16,
    generation: Generation,
    client_id: u64,
) -> (frame: [u8; 32])
    ensures
        frame[0] == MAGIC_0,
        frame[1] == MAGIC_1,
        spec_u16_be(frame[2], frame[3]) == LEDGER_PROTOCOL_VERSION,
        frame[4] == kind,
        frame[5] == role,
        spec_u16_be(frame[6], frame[7]) == detail,
        frame[8] == generation.0 && frame[9] == generation.1
            && frame[10] == generation.2 && frame[11] == generation.3
            && frame[12] == generation.4 && frame[13] == generation.5
            && frame[14] == generation.6 && frame[15] == generation.7
            && frame[16] == generation.8 && frame[17] == generation.9
            && frame[18] == generation.10 && frame[19] == generation.11
            && frame[20] == generation.12 && frame[21] == generation.13
            && frame[22] == generation.14 && frame[23] == generation.15,
        spec_u64_be(
            frame[24], frame[25], frame[26], frame[27],
            frame[28], frame[29], frame[30], frame[31],
        ) == client_id,
{
    let ver = encode_u16_be(LEDGER_PROTOCOL_VERSION);
    let det = encode_u16_be(detail);
    proof {
        lemma_u64_be_roundtrip(client_id);
    }
    [
        MAGIC_0,
        MAGIC_1,
        ver[0],
        ver[1],
        kind,
        role,
        det[0],
        det[1],
        generation.0,
        generation.1,
        generation.2,
        generation.3,
        generation.4,
        generation.5,
        generation.6,
        generation.7,
        generation.8,
        generation.9,
        generation.10,
        generation.11,
        generation.12,
        generation.13,
        generation.14,
        generation.15,
        (client_id >> 56u64) as u8,
        (client_id >> 48u64) as u8,
        (client_id >> 40u64) as u8,
        (client_id >> 32u64) as u8,
        (client_id >> 24u64) as u8,
        (client_id >> 16u64) as u8,
        (client_id >> 8u64) as u8,
        client_id as u8,
    ]
}

pub fn encode_ledger_control_request(request: ControlRequest) -> (frame: [u8; 32])
    ensures
        frame[0] == MAGIC_0 && frame[1] == MAGIC_1,
        spec_u16_be(frame[2], frame[3]) == LEDGER_PROTOCOL_VERSION,
        match request {
            ControlRequest::Attach(g) => {
                &&& frame[4] == KIND_ATTACH
                &&& frame[5] == spec_role_code(g.role)
                &&& spec_u16_be(frame[6], frame[7]) == 0
                &&& frame[8] == g.generation.0 && frame[9] == g.generation.1
                    && frame[10] == g.generation.2 && frame[11] == g.generation.3
                    && frame[12] == g.generation.4 && frame[13] == g.generation.5
                    && frame[14] == g.generation.6 && frame[15] == g.generation.7
                    && frame[16] == g.generation.8 && frame[17] == g.generation.9
                    && frame[18] == g.generation.10 && frame[19] == g.generation.11
                    && frame[20] == g.generation.12 && frame[21] == g.generation.13
                    && frame[22] == g.generation.14 && frame[23] == g.generation.15
                &&& spec_u64_be(
                        frame[24], frame[25], frame[26], frame[27],
                        frame[28], frame[29], frame[30], frame[31],
                    ) == g.client_id
            }
            ControlRequest::Shutdown { generation } => {
                &&& frame[4] == KIND_SHUTDOWN
                &&& frame[5] == 0
                &&& spec_u16_be(frame[6], frame[7]) == 0
                &&& frame[8] == generation.0 && frame[9] == generation.1
                    && frame[10] == generation.2 && frame[11] == generation.3
                    && frame[12] == generation.4 && frame[13] == generation.5
                    && frame[14] == generation.6 && frame[15] == generation.7
                    && frame[16] == generation.8 && frame[17] == generation.9
                    && frame[18] == generation.10 && frame[19] == generation.11
                    && frame[20] == generation.12 && frame[21] == generation.13
                    && frame[22] == generation.14 && frame[23] == generation.15
                &&& spec_u64_be(
                        frame[24], frame[25], frame[26], frame[27],
                        frame[28], frame[29], frame[30], frame[31],
                    ) == 0
            }
        }
{
    match request {
        ControlRequest::Attach(g) => encode_raw(KIND_ATTACH, role_code(g.role), 0, g.generation, g.client_id),
        ControlRequest::Shutdown { generation } => encode_raw(KIND_SHUTDOWN, 0, 0, generation, 0),
    }
}

pub open spec fn spec_decode_request(frame: &[u8; 32]) -> Result<ControlRequest, ControlError> {
    if frame[0] != MAGIC_0 || frame[1] != MAGIC_1 {
        Err(ControlError::Magic)
    } else if spec_u16_be(frame[2], frame[3]) != LEDGER_PROTOCOL_VERSION {
        Err(ControlError::Version)
    } else {
        let generation = Generation(
            frame[8], frame[9], frame[10], frame[11],
            frame[12], frame[13], frame[14], frame[15],
            frame[16], frame[17], frame[18], frame[19],
            frame[20], frame[21], frame[22], frame[23],
        );
        let client_id = spec_u64_be(
            frame[24], frame[25], frame[26], frame[27],
            frame[28], frame[29], frame[30], frame[31],
        );
        let detail = spec_u16_be(frame[6], frame[7]);
        let kind = frame[4];
        if kind == KIND_ATTACH && detail == 0 {
            match spec_decode_role(frame[5]) {
                None => Err(ControlError::InvalidRole),
                Some(role) => {
                    if generation.spec_is_zero() || client_id == 0 {
                        Err(ControlError::InvalidGrant)
                    } else {
                        Ok(ControlRequest::Attach(ChannelGrant { generation, client_id, role }))
                    }
                }
            }
        } else if kind == KIND_SHUTDOWN && frame[5] == 0 && detail == 0 && client_id == 0 {
            if generation.spec_is_zero() {
                Err(ControlError::InvalidGrant)
            } else {
                Ok(ControlRequest::Shutdown { generation })
            }
        } else {
            Err(ControlError::InvalidRequest)
        }
    }
}

pub open spec fn spec_decode_event(frame: &[u8; 32]) -> Result<ControlEvent, ControlError> {
    if frame[0] != MAGIC_0 || frame[1] != MAGIC_1 {
        Err(ControlError::Magic)
    } else if spec_u16_be(frame[2], frame[3]) != LEDGER_PROTOCOL_VERSION {
        Err(ControlError::Version)
    } else if frame[5] != 0 {
        Err(ControlError::ReservedBytes)
    } else {
        let generation = Generation(
            frame[8], frame[9], frame[10], frame[11],
            frame[12], frame[13], frame[14], frame[15],
            frame[16], frame[17], frame[18], frame[19],
            frame[20], frame[21], frame[22], frame[23],
        );
        if generation.spec_is_zero() {
            Err(ControlError::InvalidGrant)
        } else {
            let client_id = spec_u64_be(
                frame[24], frame[25], frame[26], frame[27],
                frame[28], frame[29], frame[30], frame[31],
            );
            let detail = spec_u16_be(frame[6], frame[7]);
            let kind = frame[4];
            if kind == KIND_READY && detail == 0 && client_id == 0 {
                Ok(ControlEvent::Ready { generation })
            } else if kind == KIND_ADOPTED && detail == 0 && client_id != 0 {
                Ok(ControlEvent::Adopted { generation, client_id })
            } else if kind == KIND_REJECTED && client_id != 0 {
                match spec_decode_rejection(detail) {
                    Some(reason) => Ok(ControlEvent::Rejected { generation, client_id, reason }),
                    None => Err(ControlError::InvalidRejection),
                }
            } else if kind == KIND_STOPPED && detail == 0 && client_id == 0 {
                Ok(ControlEvent::Stopped { generation })
            } else if kind == KIND_CLOSED && client_id != 0 {
                match spec_decode_close(detail) {
                    Some(reason) => Ok(ControlEvent::Closed { generation, client_id, reason }),
                    None => Err(ControlError::InvalidCloseReason),
                }
            } else {
                Err(ControlError::InvalidEvent)
            }
        }
    }
}

pub fn decode_ledger_control_request(frame: &[u8; 32]) -> (res: Result<ControlRequest, ControlError>)
    ensures
        res == spec_decode_request(frame),
        match res {
            Ok(req) => req.valid(),
            Err(_) => true,
        }
{
    if frame[0] != MAGIC_0 || frame[1] != MAGIC_1 {
        return Err(ControlError::Magic);
    }
    let version = decode_u16_be(frame, 2);
    if version != LEDGER_PROTOCOL_VERSION {
        return Err(ControlError::Version);
    }
    let generation = Generation(
        frame[8], frame[9], frame[10], frame[11],
        frame[12], frame[13], frame[14], frame[15],
        frame[16], frame[17], frame[18], frame[19],
        frame[20], frame[21], frame[22], frame[23],
    );
    let client_id = decode_u64_be(frame, 24);
    let detail = decode_u16_be(frame, 6);
    let kind = frame[4];
    if kind == KIND_ATTACH && detail == 0 {
        let role = decode_role(frame[5])?;
        #[cfg(not(mutant_skip_zero_gen_check))]
        {
            if is_zero_gen(generation) || client_id == 0 {
                return Err(ControlError::InvalidGrant);
            }
        }
        #[cfg(mutant_skip_zero_gen_check)]
        {
            if client_id == 0 {
                return Err(ControlError::InvalidGrant);
            }
        }
        Ok(ControlRequest::Attach(ChannelGrant { generation, client_id, role }))
    } else if kind == KIND_SHUTDOWN && frame[5] == 0 && detail == 0 && client_id == 0 {
        #[cfg(not(mutant_skip_zero_gen_check))]
        {
            if is_zero_gen(generation) {
                return Err(ControlError::InvalidGrant);
            }
        }
        Ok(ControlRequest::Shutdown { generation })
    } else {
        Err(ControlError::InvalidRequest)
    }
}

pub fn encode_ledger_control_event(event: ControlEvent) -> (frame: [u8; 32])
    ensures
        frame[0] == MAGIC_0 && frame[1] == MAGIC_1,
        spec_u16_be(frame[2], frame[3]) == LEDGER_PROTOCOL_VERSION,
        frame[5] == 0,
        match event {
            ControlEvent::Ready { generation } => {
                &&& frame[4] == KIND_READY
                &&& spec_u16_be(frame[6], frame[7]) == 0
                &&& frame[8] == generation.0 && frame[9] == generation.1
                    && frame[10] == generation.2 && frame[11] == generation.3
                    && frame[12] == generation.4 && frame[13] == generation.5
                    && frame[14] == generation.6 && frame[15] == generation.7
                    && frame[16] == generation.8 && frame[17] == generation.9
                    && frame[18] == generation.10 && frame[19] == generation.11
                    && frame[20] == generation.12 && frame[21] == generation.13
                    && frame[22] == generation.14 && frame[23] == generation.15
                &&& spec_u64_be(
                        frame[24], frame[25], frame[26], frame[27],
                        frame[28], frame[29], frame[30], frame[31],
                    ) == 0
            }
            ControlEvent::Adopted { generation, client_id } => {
                &&& frame[4] == KIND_ADOPTED
                &&& spec_u16_be(frame[6], frame[7]) == 0
                &&& frame[8] == generation.0 && frame[9] == generation.1
                    && frame[10] == generation.2 && frame[11] == generation.3
                    && frame[12] == generation.4 && frame[13] == generation.5
                    && frame[14] == generation.6 && frame[15] == generation.7
                    && frame[16] == generation.8 && frame[17] == generation.9
                    && frame[18] == generation.10 && frame[19] == generation.11
                    && frame[20] == generation.12 && frame[21] == generation.13
                    && frame[22] == generation.14 && frame[23] == generation.15
                &&& spec_u64_be(
                        frame[24], frame[25], frame[26], frame[27],
                        frame[28], frame[29], frame[30], frame[31],
                    ) == client_id
            }
            ControlEvent::Rejected { generation, client_id, reason } => {
                &&& frame[4] == KIND_REJECTED
                &&& spec_u16_be(frame[6], frame[7]) == spec_rejection_code(reason)
                &&& frame[8] == generation.0 && frame[9] == generation.1
                    && frame[10] == generation.2 && frame[11] == generation.3
                    && frame[12] == generation.4 && frame[13] == generation.5
                    && frame[14] == generation.6 && frame[15] == generation.7
                    && frame[16] == generation.8 && frame[17] == generation.9
                    && frame[18] == generation.10 && frame[19] == generation.11
                    && frame[20] == generation.12 && frame[21] == generation.13
                    && frame[22] == generation.14 && frame[23] == generation.15
                &&& spec_u64_be(
                        frame[24], frame[25], frame[26], frame[27],
                        frame[28], frame[29], frame[30], frame[31],
                    ) == client_id
            }
            ControlEvent::Stopped { generation } => {
                &&& frame[4] == KIND_STOPPED
                &&& spec_u16_be(frame[6], frame[7]) == 0
                &&& frame[8] == generation.0 && frame[9] == generation.1
                    && frame[10] == generation.2 && frame[11] == generation.3
                    && frame[12] == generation.4 && frame[13] == generation.5
                    && frame[14] == generation.6 && frame[15] == generation.7
                    && frame[16] == generation.8 && frame[17] == generation.9
                    && frame[18] == generation.10 && frame[19] == generation.11
                    && frame[20] == generation.12 && frame[21] == generation.13
                    && frame[22] == generation.14 && frame[23] == generation.15
                &&& spec_u64_be(
                        frame[24], frame[25], frame[26], frame[27],
                        frame[28], frame[29], frame[30], frame[31],
                    ) == 0
            }
            ControlEvent::Closed { generation, client_id, reason } => {
                &&& frame[4] == KIND_CLOSED
                &&& spec_u16_be(frame[6], frame[7]) == spec_close_code(reason)
                &&& frame[8] == generation.0 && frame[9] == generation.1
                    && frame[10] == generation.2 && frame[11] == generation.3
                    && frame[12] == generation.4 && frame[13] == generation.5
                    && frame[14] == generation.6 && frame[15] == generation.7
                    && frame[16] == generation.8 && frame[17] == generation.9
                    && frame[18] == generation.10 && frame[19] == generation.11
                    && frame[20] == generation.12 && frame[21] == generation.13
                    && frame[22] == generation.14 && frame[23] == generation.15
                &&& spec_u64_be(
                        frame[24], frame[25], frame[26], frame[27],
                        frame[28], frame[29], frame[30], frame[31],
                    ) == client_id
            }
        }
{
    match event {
        ControlEvent::Ready { generation } => encode_raw(KIND_READY, 0, 0, generation, 0),
        ControlEvent::Adopted { generation, client_id } => encode_raw(KIND_ADOPTED, 0, 0, generation, client_id),
        ControlEvent::Rejected { generation, client_id, reason } => {
            encode_raw(KIND_REJECTED, 0, rejection_code(reason), generation, client_id)
        }
        ControlEvent::Stopped { generation } => encode_raw(KIND_STOPPED, 0, 0, generation, 0),
        ControlEvent::Closed { generation, client_id, reason } => {
            encode_raw(KIND_CLOSED, 0, close_code(reason), generation, client_id)
        }
    }
}

pub fn decode_ledger_control_event(frame: &[u8; 32]) -> (res: Result<ControlEvent, ControlError>)
    ensures
        res == spec_decode_event(frame),
        match res {
            Ok(ev) => ev.valid(),
            Err(_) => true,
        }
{
    if frame[0] != MAGIC_0 || frame[1] != MAGIC_1 {
        return Err(ControlError::Magic);
    }
    let version = decode_u16_be(frame, 2);
    if version != LEDGER_PROTOCOL_VERSION {
        return Err(ControlError::Version);
    }
    if frame[5] != 0 {
        return Err(ControlError::ReservedBytes);
    }
    let generation = Generation(
        frame[8], frame[9], frame[10], frame[11],
        frame[12], frame[13], frame[14], frame[15],
        frame[16], frame[17], frame[18], frame[19],
        frame[20], frame[21], frame[22], frame[23],
    );
    if is_zero_gen(generation) {
        return Err(ControlError::InvalidGrant);
    }
    let client_id = decode_u64_be(frame, 24);
    let detail = decode_u16_be(frame, 6);
    let kind = frame[4];
    if kind == KIND_READY && detail == 0 && client_id == 0 {
        Ok(ControlEvent::Ready { generation })
    } else if kind == KIND_ADOPTED && detail == 0 && client_id != 0 {
        Ok(ControlEvent::Adopted { generation, client_id })
    } else if kind == KIND_REJECTED && client_id != 0 {
        let reason = match detail {
            1 => RejectionReason::Capacity,
            2 => RejectionReason::ShuttingDown,
            3 => RejectionReason::DuplicateClient,
            _ => return Err(ControlError::InvalidRejection),
        };
        Ok(ControlEvent::Rejected { generation, client_id, reason })
    } else if kind == KIND_STOPPED && detail == 0 && client_id == 0 {
        Ok(ControlEvent::Stopped { generation })
    } else if kind == KIND_CLOSED && client_id != 0 {
        let reason = match detail {
            1 => CloseReason::Disconnected,
            2 => CloseReason::ShutdownRequested,
            3 => CloseReason::ProtocolError,
            _ => return Err(ControlError::InvalidCloseReason),
        };
        Ok(ControlEvent::Closed { generation, client_id, reason })
    } else {
        Err(ControlError::InvalidEvent)
    }
}

/// Bijective round-trip theorem for all valid `ControlRequest` values.
pub fn theorem_request_roundtrip(req: ControlRequest)
    requires req.valid()
{
    let frame = encode_ledger_control_request(req);
    let decoded = decode_ledger_control_request(&frame);
    match req {
        ControlRequest::Attach(g) => {
            assert(spec_decode_role(spec_role_code(g.role)) == Some(g.role));
            assert(decoded.is_ok());
            match decoded {
                Ok(ControlRequest::Attach(g2)) => {
                    assert(g2.generation == g.generation);
                    assert(g2.client_id == g.client_id);
                    assert(g2.role == g.role);
                    assert(g2 == g);
                }
                _ => assert(false),
            }
        }
        ControlRequest::Shutdown { generation } => {
            assert(decoded.is_ok());
            match decoded {
                Ok(ControlRequest::Shutdown { generation: g2 }) => {
                    assert(g2 == generation);
                }
                _ => assert(false),
            }
        }
    }
    assert(decoded == Ok(req));
}

/// Bijective round-trip theorem for all valid `ControlEvent` values.
pub fn theorem_event_roundtrip(ev: ControlEvent)
    requires ev.valid()
{
    let frame = encode_ledger_control_event(ev);
    let decoded = decode_ledger_control_event(&frame);
    match ev {
        ControlEvent::Ready { generation } => {
            assert(decoded.is_ok());
            match decoded {
                Ok(ControlEvent::Ready { generation: g2 }) => assert(g2 == generation),
                _ => assert(false),
            }
        }
        ControlEvent::Adopted { generation, client_id } => {
            assert(decoded.is_ok());
            match decoded {
                Ok(ControlEvent::Adopted { generation: g2, client_id: c2 }) => {
                    assert(g2 == generation && c2 == client_id);
                }
                _ => assert(false),
            }
        }
        ControlEvent::Rejected { generation, client_id, reason } => {
            assert(spec_decode_rejection(spec_rejection_code(reason)) == Some(reason));
            assert(decoded.is_ok());
            match decoded {
                Ok(ControlEvent::Rejected { generation: g2, client_id: c2, reason: r2 }) => {
                    assert(g2 == generation && c2 == client_id && r2 == reason);
                }
                _ => assert(false),
            }
        }
        ControlEvent::Stopped { generation } => {
            assert(decoded.is_ok());
            match decoded {
                Ok(ControlEvent::Stopped { generation: g2 }) => assert(g2 == generation),
                _ => assert(false),
            }
        }
        ControlEvent::Closed { generation, client_id, reason } => {
            assert(spec_decode_close(spec_close_code(reason)) == Some(reason));
            assert(decoded.is_ok());
            match decoded {
                Ok(ControlEvent::Closed { generation: g2, client_id: c2, reason: r2 }) => {
                    assert(g2 == generation && c2 == client_id && r2 == reason);
                }
                _ => assert(false),
            }
        }
    }
    assert(decoded == Ok(ev));
}

/// Rejecting any zero generation on request decode (killed by M4).
pub fn theorem_zero_generation_rejected(frame: &[u8; 32])
    requires
        frame[8] == 0 && frame[9] == 0 && frame[10] == 0 && frame[11] == 0
            && frame[12] == 0 && frame[13] == 0 && frame[14] == 0 && frame[15] == 0
            && frame[16] == 0 && frame[17] == 0 && frame[18] == 0 && frame[19] == 0
            && frame[20] == 0 && frame[21] == 0 && frame[22] == 0 && frame[23] == 0,
{
    let res = decode_ledger_control_request(frame);
    assert(res.is_err());
}

} // verus!
