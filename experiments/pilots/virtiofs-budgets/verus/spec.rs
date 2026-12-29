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

//! Pure declarative specifications for Capsem `v0.8.0` VirtioFS `SpaceGate`
//! (`e0016e43d`), `DiskReserve` (`host_disk.rs`), and `do_statfs` (`ops_meta.rs`).
//!
//! Zero TCB: contains ZERO `assume`, ZERO `admit`, ZERO `external_body`,
//! and ZERO `unsafe`.

use vstd::prelude::*;

verus! {

pub const GIB: u64 = 1_073_741_824;
pub const MIB: u64 = 1_048_576;

pub const RECHECK_INTERVAL_MS: u64 = 250;
pub const RECHECK_BYTES: u64 = 67_108_864;

pub const DEFAULT_DISK_RESERVE_GB: u32 = 5;
pub const MAX_DISK_RESERVE_GB: u32 = 1000;
pub const DEFAULT_DISK_RESERVE_PERCENT: u32 = 5;
pub const MAX_DISK_RESERVE_PERCENT: u32 = 50;
pub const MIN_DISK_RESERVE_PARAM: u32 = 1;

pub const VIRTUAL_STATFS_BLOCK_SIZE: u32 = 4096;
pub const VIRTUAL_STATFS_NAME_MAX: u32 = 255;
pub const VIRTUAL_STATFS_BLOCKS: u64 = 16_777_216;
pub const VIRTUAL_STATFS_FILES: u64 = 1_048_576;

#[derive(PartialEq, Eq, Clone, Copy)]
pub struct DiskReserveModel {
    pub max_bytes: u64,
    pub percent: u64,
}

impl DiskReserveModel {
    pub open spec fn spec_valid(self) -> bool {
        &&& self.max_bytes >= GIB
        &&& self.max_bytes <= 1_073_741_824_000u64
        &&& self.percent >= 1
        &&& self.percent <= MAX_DISK_RESERVE_PERCENT as u64
    }
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub struct FilesystemSpaceModel {
    pub total_bytes: u64,
    pub free_bytes: u64,
    pub available_bytes: u64,
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub struct HostStatvfsModel {
    pub f_blocks: u64,
    pub f_bfree: u64,
    pub f_bavail: u64,
    pub f_files: u64,
    pub f_ffree: u64,
    pub f_bsize: u32,
    pub f_frsize: u32,
    pub f_namemax: u32,
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub struct FuseKStatfsModel {
    pub blocks: u64,
    pub bfree: u64,
    pub bavail: u64,
    pub files: u64,
    pub ffree: u64,
    pub bsize: u32,
    pub namelen: u32,
    pub frsize: u32,
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub struct SpaceGateState {
    pub has_reserve: bool,
    pub reserve: DiskReserveModel,
    pub has_checked_at: bool,
    pub checked_at_ms: u64,
    pub written: u64,
    pub full: bool,
}

pub open spec fn spec_clamp_param(value: Option<u32>, default: u32, max: u32) -> u64 {
    let raw: u32 = match value {
        Some(v) => v,
        None => default,
    };
    if raw < MIN_DISK_RESERVE_PARAM {
        MIN_DISK_RESERVE_PARAM as u64
    } else if raw > max {
        max as u64
    } else {
        raw as u64
    }
}

pub open spec fn spec_disk_reserve_from_settings(
    disk_reserve_gb: Option<u32>,
    disk_reserve_percent: Option<u32>,
) -> DiskReserveModel {
    DiskReserveModel {
        max_bytes: (spec_clamp_param(disk_reserve_gb, DEFAULT_DISK_RESERVE_GB, MAX_DISK_RESERVE_GB) * GIB) as u64,
        percent: spec_clamp_param(disk_reserve_percent, DEFAULT_DISK_RESERVE_PERCENT, MAX_DISK_RESERVE_PERCENT),
    }
}

pub open spec fn spec_disk_reserve_bytes(r: DiskReserveModel, total_bytes: u64) -> int {
    let share: int = ((total_bytes as int) / 100) * (r.percent as int);
    if (r.max_bytes as int) <= share {
        r.max_bytes as int
    } else {
        share
    }
}

pub open spec fn spec_disk_reserve_write_floor(r: DiskReserveModel, total_bytes: u64) -> int {
    spec_disk_reserve_bytes(r, total_bytes) / 2
}

pub open spec fn spec_saturating_add_u64(a: u64, b: u64) -> u64 {
    if (a as int) + (b as int) <= (u64::MAX as int) {
        (a + b) as u64
    } else {
        u64::MAX
    }
}

pub open spec fn spec_saturating_sub_u64(a: u64, b: u64) -> u64 {
    if a >= b {
        (a - b) as u64
    } else {
        0u64
    }
}

pub open spec fn spec_saturating_mul_u64(a: u64, b: u64) -> u64 {
    if (a as int) * (b as int) <= (u64::MAX as int) {
        (a * b) as u64
    } else {
        u64::MAX
    }
}

pub open spec fn spec_space_gate_is_stale(state: SpaceGateState, now_ms: u64) -> bool {
    !state.has_checked_at
        || (now_ms >= state.checked_at_ms && (now_ms - state.checked_at_ms) >= RECHECK_INTERVAL_MS)
}

pub open spec fn spec_space_gate_triggers_recheck(
    state: SpaceGateState,
    bytes: u64,
    now_ms: u64,
) -> bool {
    let next_written = spec_saturating_add_u64(state.written, bytes);
    spec_space_gate_is_stale(state, now_ms) || next_written >= RECHECK_BYTES
}

pub open spec fn spec_space_gate_step(
    state: SpaceGateState,
    bytes: u64,
    now_ms: u64,
    reading: Option<FilesystemSpaceModel>,
) -> (SpaceGateState, bool) {
    if !state.has_reserve {
        (state, true)
    } else {
        let acc = spec_saturating_add_u64(state.written, bytes);
        if spec_space_gate_is_stale(state, now_ms) || acc >= RECHECK_BYTES {
            let next_full = match reading {
                Some(space) => (space.available_bytes as int) < spec_disk_reserve_write_floor(state.reserve, space.total_bytes),
                None => false,
            };
            let next = SpaceGateState {
                has_reserve: true,
                reserve: state.reserve,
                has_checked_at: true,
                checked_at_ms: now_ms,
                written: bytes,
                full: next_full,
            };
            (next, !next_full)
        } else {
            let next = SpaceGateState {
                has_reserve: true,
                reserve: state.reserve,
                has_checked_at: state.has_checked_at,
                checked_at_ms: state.checked_at_ms,
                written: acc,
                full: state.full,
            };
            (next, !state.full)
        }
    }
}

pub open spec fn spec_space_gate_withheld_bytes(gate: SpaceGateState, total_bytes: u64) -> u64 {
    if gate.has_reserve {
        spec_disk_reserve_write_floor(gate.reserve, total_bytes) as u64
    } else {
        0u64
    }
}

pub open spec fn spec_upstream_do_statfs(
    host: HostStatvfsModel,
    gate: SpaceGateState,
) -> FuseKStatfsModel {
    let fragment: u64 = if host.f_frsize > 0 { host.f_frsize as u64 } else { 1u64 };
    let total_bytes: u64 = spec_saturating_mul_u64(host.f_blocks, fragment);
    let withheld_blocks: u64 = (spec_space_gate_withheld_bytes(gate, total_bytes) / fragment) as u64;
    FuseKStatfsModel {
        blocks: host.f_blocks,
        bfree: spec_saturating_sub_u64(host.f_bfree, withheld_blocks),
        bavail: spec_saturating_sub_u64(host.f_bavail, withheld_blocks),
        files: host.f_files,
        ffree: host.f_ffree,
        bsize: host.f_bsize,
        namelen: host.f_namemax,
        frsize: host.f_frsize,
    }
}

pub open spec fn spec_virtual_do_statfs(read_only: bool) -> FuseKStatfsModel {
    let (bfree, bavail, ffree) = if read_only {
        (0u64, 0u64, 0u64)
    } else {
        (VIRTUAL_STATFS_BLOCKS, VIRTUAL_STATFS_BLOCKS, VIRTUAL_STATFS_FILES)
    };
    FuseKStatfsModel {
        blocks: VIRTUAL_STATFS_BLOCKS,
        bfree,
        bavail,
        files: VIRTUAL_STATFS_FILES,
        ffree,
        bsize: VIRTUAL_STATFS_BLOCK_SIZE,
        namelen: VIRTUAL_STATFS_NAME_MAX,
        frsize: VIRTUAL_STATFS_BLOCK_SIZE,
    }
}

pub open spec fn spec_statfs_non_interference(
    out_a: FuseKStatfsModel,
    out_b: FuseKStatfsModel,
) -> bool {
    out_a == out_b
}

} // verus!
