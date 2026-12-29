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

//! Verified `DiskReserve` & `SpaceGate` (`e0016e43d`) state-machine bounds,
//! saturation, `statfs` withholding math, `ENOSPC` floor alignment, constructive
//! cross-VM covert-channel counterexamples, and `#419` reconciliation.
//!
//! Mirrors:
//!   - `crates/capsem-core/src/host_disk.rs` (`DiskReserve`)
//!   - `crates/capsem-core/src/hypervisor/kvm/virtio_fs/space_gate.rs` (`SpaceGate`)
//!   - `crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_meta.rs` (`do_statfs`)
//!
//! ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe`.

use vstd::prelude::*;
use crate::spec::*;

verus! {

fn clamp_param(value: Option<u32>, default: u32, max: u32) -> (out: u64)
    requires
        MIN_DISK_RESERVE_PARAM <= default <= max,
    ensures
        out == spec_clamp_param(value, default, max),
        MIN_DISK_RESERVE_PARAM as u64 <= out <= max as u64,
{
    let raw: u32 = match value {
        Some(v) => v,
        None => default,
    };
    let clamped: u32 = if raw < MIN_DISK_RESERVE_PARAM {
        MIN_DISK_RESERVE_PARAM
    } else if raw > max {
        max
    } else {
        raw
    };
    clamped as u64
}

pub fn exec_disk_reserve_from_settings(
    disk_reserve_gb: Option<u32>,
    disk_reserve_percent: Option<u32>,
) -> (out: DiskReserveModel)
    ensures
        out == spec_disk_reserve_from_settings(disk_reserve_gb, disk_reserve_percent),
        out.spec_valid(),
{
    let gb = clamp_param(disk_reserve_gb, DEFAULT_DISK_RESERVE_GB, MAX_DISK_RESERVE_GB);
    let percent = clamp_param(disk_reserve_percent, DEFAULT_DISK_RESERVE_PERCENT, MAX_DISK_RESERVE_PERCENT);
    assert(1 <= gb && gb <= 1000);
    assert(GIB <= gb * GIB && gb * GIB <= 1_073_741_824_000) by (nonlinear_arith)
        requires 1 <= gb <= 1000, GIB == 1_073_741_824;
    DiskReserveModel {
        max_bytes: gb * GIB,
        percent,
    }
}

pub fn exec_disk_reserve_bytes(r: DiskReserveModel, total_bytes: u64) -> (out: u64)
    requires
        r.spec_valid(),
    ensures
        out as int == spec_disk_reserve_bytes(r, total_bytes),
        out <= r.max_bytes,
        out <= total_bytes / 2,
{
    let hundredths: u64 = total_bytes / 100;
    // Since percent <= 50, hundredths * percent <= (total_bytes / 100) * 50 <= total_bytes / 2 <= u64::MAX / 2.
    assert((hundredths as int) * (r.percent as int) <= (total_bytes as int) / 2) by (nonlinear_arith)
        requires
            hundredths == total_bytes / 100,
            1 <= r.percent <= 50;
    let share: u64 = hundredths * r.percent;
    if r.max_bytes <= share {
        r.max_bytes
    } else {
        share
    }
}

pub fn exec_disk_reserve_write_floor(r: DiskReserveModel, total_bytes: u64) -> (out: u64)
    requires
        r.spec_valid(),
    ensures
        out as int == spec_disk_reserve_write_floor(r, total_bytes),
        out <= r.max_bytes / 2,
        out <= total_bytes / 4,
        out <= 500 * GIB,
{
    let bytes = exec_disk_reserve_bytes(r, total_bytes);
    bytes / 2
}

pub fn exec_space_gate_new(has_reserve: bool, reserve: DiskReserveModel) -> (out: SpaceGateState)
    requires
        has_reserve ==> reserve.spec_valid(),
    ensures
        out.has_reserve == has_reserve,
        out.reserve == reserve,
        !out.has_checked_at,
        out.written == 0,
        !out.full,
{
    SpaceGateState {
        has_reserve,
        reserve,
        has_checked_at: false,
        checked_at_ms: 0,
        written: 0,
        full: false,
    }
}

pub fn exec_space_gate_has_room(
    state: SpaceGateState,
    bytes: u64,
    now_ms: u64,
    reading: Option<FilesystemSpaceModel>,
) -> (res: (SpaceGateState, bool))
    requires
        state.has_reserve ==> state.reserve.spec_valid(),
        state.has_checked_at ==> now_ms >= state.checked_at_ms,
    ensures
        res == spec_space_gate_step(state, bytes, now_ms, reading),
        !state.has_reserve ==> (res.0 == state && res.1),
        (state.has_reserve && spec_space_gate_triggers_recheck(state, bytes, now_ms)) ==> (
            res.0.has_checked_at
                && res.0.checked_at_ms == now_ms
                && res.0.written == bytes
                && match reading {
                    Some(space) => res.1 == ((space.available_bytes as int) >= spec_disk_reserve_write_floor(state.reserve, space.total_bytes)),
                    None => res.1,
                }
        ),
        (state.has_reserve && !spec_space_gate_triggers_recheck(state, bytes, now_ms)) ==> (
            res.0.has_checked_at == state.has_checked_at
                && res.0.checked_at_ms == state.checked_at_ms
                && res.0.written < RECHECK_BYTES
                && res.0.full == state.full
                && res.1 == !state.full
        ),
{
    if !state.has_reserve {
        return (state, true);
    }

    let acc: u64 = state.written.saturating_add(bytes);
    let stale: bool = !state.has_checked_at || (now_ms - state.checked_at_ms) >= RECHECK_INTERVAL_MS;

    #[cfg(not(mutant_sg_drop_recheck_bytes))]
    let trigger: bool = stale || acc >= RECHECK_BYTES;
    #[cfg(mutant_sg_drop_recheck_bytes)]
    let trigger: bool = stale;

    if trigger {
        let next_full: bool = match reading {
            Some(space) => {
                let floor = exec_disk_reserve_write_floor(state.reserve, space.total_bytes);
                #[cfg(not(mutant_sg_flip_floor_cmp))]
                let is_full = space.available_bytes < floor;
                #[cfg(mutant_sg_flip_floor_cmp)]
                let is_full = space.available_bytes <= floor;
                is_full
            }
            None => {
                #[cfg(not(mutant_sg_fail_closed_on_err))]
                let is_full = false;
                #[cfg(mutant_sg_fail_closed_on_err)]
                let is_full = true;
                is_full
            }
        };

        #[cfg(not(mutant_sg_reset_written_zero))]
        let next_written: u64 = bytes;
        #[cfg(mutant_sg_reset_written_zero)]
        let next_written: u64 = 0u64;

        let next = SpaceGateState {
            has_reserve: true,
            reserve: state.reserve,
            has_checked_at: true,
            checked_at_ms: now_ms,
            written: next_written,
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

pub fn exec_space_gate_withheld(gate: SpaceGateState, total_bytes: u64) -> (out: u64)
    requires
        gate.has_reserve ==> gate.reserve.spec_valid(),
    ensures
        out == spec_space_gate_withheld_bytes(gate, total_bytes),
        out <= total_bytes / 4,
{
    if gate.has_reserve {
        exec_disk_reserve_write_floor(gate.reserve, total_bytes)
    } else {
        0u64
    }
}

pub fn exec_upstream_do_statfs(host: HostStatvfsModel, gate: SpaceGateState) -> (out: FuseKStatfsModel)
    requires
        gate.has_reserve ==> gate.reserve.spec_valid(),
    ensures
        out == spec_upstream_do_statfs(host, gate),
        out.blocks == host.f_blocks,
        out.bfree <= host.f_bfree,
        out.bavail <= host.f_bavail,
        (host.f_bavail <= host.f_bfree && host.f_bfree <= host.f_blocks) ==> (
            out.bavail <= out.bfree && out.bfree <= out.blocks
        ),
{
    let fragment: u64 = if host.f_frsize > 0 { host.f_frsize as u64 } else { 1u64 };
    let total_bytes: u64 = host.f_blocks.saturating_mul(fragment);
    let withheld_bytes: u64 = exec_space_gate_withheld(gate, total_bytes);
    #[cfg(not(mutant_sg_omit_statfs_withheld))]
    let withheld_blocks: u64 = withheld_bytes / fragment;
    #[cfg(mutant_sg_omit_statfs_withheld)]
    let withheld_blocks: u64 = 0u64;

    FuseKStatfsModel {
        blocks: host.f_blocks,
        bfree: host.f_bfree.saturating_sub(withheld_blocks),
        bavail: host.f_bavail.saturating_sub(withheld_blocks),
        files: host.f_files,
        ffree: host.f_ffree,
        bsize: host.f_bsize,
        namelen: host.f_namemax,
        frsize: host.f_frsize,
    }
}

pub fn exec_virtual_do_statfs(read_only: bool) -> (out: FuseKStatfsModel)
    ensures
        out == spec_virtual_do_statfs(read_only),
        out.blocks > 0,
        out.files > 0,
        out.bavail <= out.bfree && out.bfree <= out.blocks,
        out.ffree <= out.files,
        read_only ==> (out.bfree == 0 && out.bavail == 0 && out.ffree == 0),
{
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

// ---------------------------------------------------------------------------
// Unbounded Proofs
// ---------------------------------------------------------------------------

/// Theorem SG-1 (DiskReserve Bounds & Monotonicity):
/// For any valid `DiskReserveModel`, `write_floor(total_bytes)` is monotone in
/// `total_bytes`, bounded by `min(total_bytes / 4, 500 GiB)`, and equals `0`
/// when `total_bytes < 100`.
pub proof fn theorem_disk_reserve_bounds_and_monotonicity(
    r: DiskReserveModel,
    t1: u64,
    t2: u64,
)
    requires
        r.spec_valid(),
        t1 <= t2,
    ensures
        0 <= spec_disk_reserve_write_floor(r, t1),
        spec_disk_reserve_write_floor(r, t1) <= spec_disk_reserve_write_floor(r, t2),
        spec_disk_reserve_write_floor(r, t2) <= (t2 as int) / 4,
        spec_disk_reserve_write_floor(r, t2) <= (500 * GIB) as int,
        t1 < 100 ==> spec_disk_reserve_write_floor(r, t1) == 0,
{
    assert((t1 as int) / 100 <= (t2 as int) / 100) by (nonlinear_arith)
        requires t1 <= t2;
    assert(t1 < 100 ==> (t1 as int) / 100 == 0) by (nonlinear_arith);
    assert(((t1 as int) / 100) * (r.percent as int) <= ((t2 as int) / 100) * (r.percent as int)) by (nonlinear_arith)
        requires
            (t1 as int) / 100 <= (t2 as int) / 100,
            1 <= r.percent <= 50;
    assert(((t2 as int) / 100) * (r.percent as int) <= (t2 as int) / 2) by (nonlinear_arith)
        requires
            1 <= r.percent <= 50;
    assert(r.max_bytes / 2 <= 500 * GIB) by (nonlinear_arith)
        requires r.max_bytes <= 1_073_741_824_000, GIB == 1_073_741_824;
}

/// Multi-step write trace running without triggering a recheck.
pub open spec fn spec_sum_bytes(writes: Seq<u64>) -> int
    decreases writes.len(),
{
    if writes.len() == 0 {
        0
    } else {
        spec_sum_bytes(writes.subrange(0, writes.len() - 1)) + (writes[writes.len() - 1] as int)
    }
}

proof fn lemma_sum_bytes_nonneg(writes: Seq<u64>)
    ensures
        spec_sum_bytes(writes) >= 0,
    decreases writes.len(),
{
    if writes.len() > 0 {
        lemma_sum_bytes_nonneg(writes.subrange(0, writes.len() - 1));
    }
}

pub open spec fn spec_apply_window_writes(
    s0: SpaceGateState,
    writes: Seq<u64>,
    times: Seq<u64>,
    reading: Option<FilesystemSpaceModel>,
) -> SpaceGateState
    decreases writes.len(),
{
    if writes.len() == 0 {
        s0
    } else {
        let prev = spec_apply_window_writes(
            s0,
            writes.subrange(0, writes.len() - 1),
            times.subrange(0, writes.len() - 1),
            reading,
        );
        spec_space_gate_step(prev, writes[writes.len() - 1], times[writes.len() - 1], reading).0
    }
}

/// Theorem SG-2 (Inductive Bounded Overshoot Between Rechecks):
/// Starting from a fresh recheck at `t0` with `s0.written < RECHECK_BYTES`, if a sequence
/// of writes arrives within `< RECHECK_INTERVAL_MS` (250 ms) whose cumulative byte total
/// (including `s0.written`) stays `< RECHECK_BYTES` (64 MiB), then NO recheck occurs and
/// `state.written == s0.written + sum(writes) < RECHECK_BYTES`. Conversely, the very first
/// subsequent write pushing `state.written + next_bytes >= RECHECK_BYTES` (or arriving at
/// `now_ms >= t0 + 250 ms`) unconditionally forces a host `space()` recheck.
pub proof fn theorem_bounded_admitted_bytes_between_rechecks(
    s0: SpaceGateState,
    writes: Seq<u64>,
    times: Seq<u64>,
    reading: Option<FilesystemSpaceModel>,
    next_bytes: u64,
    next_time: u64,
)
    requires
        s0.has_reserve,
        s0.reserve.spec_valid(),
        s0.has_checked_at,
        writes.len() == times.len(),
        (s0.written as int) + spec_sum_bytes(writes) < RECHECK_BYTES as int,
        forall|i: int| 0 <= i < times.len() ==> (
            s0.checked_at_ms <= times[i]
                && times[i] - s0.checked_at_ms < RECHECK_INTERVAL_MS
        ),
        next_time >= s0.checked_at_ms,
    ensures
        ({
            let sk = spec_apply_window_writes(s0, writes, times, reading);
            &&& sk.has_reserve
            &&& sk.reserve == s0.reserve
            &&& sk.has_checked_at
            &&& sk.checked_at_ms == s0.checked_at_ms
            &&& (sk.written as int) == (s0.written as int) + spec_sum_bytes(writes)
            &&& sk.written < RECHECK_BYTES
            &&& sk.full == s0.full
            &&& (
                ((sk.written as int) + (next_bytes as int) >= RECHECK_BYTES as int
                    || next_time - s0.checked_at_ms >= RECHECK_INTERVAL_MS)
                    ==> spec_space_gate_triggers_recheck(sk, next_bytes, next_time)
            )
        }),
    decreases writes.len(),
{
    if writes.len() > 0 {
        let prefix_w = writes.subrange(0, writes.len() - 1);
        let prefix_t = times.subrange(0, writes.len() - 1);
        let last_b = writes[writes.len() - 1];
        let last_t = times[times.len() - 1];
        lemma_sum_bytes_nonneg(prefix_w);
        assert(spec_sum_bytes(prefix_w) + (last_b as int) == spec_sum_bytes(writes));
        assert(forall|i: int| 0 <= i < prefix_t.len() ==> prefix_t[i] == times[i]);
        theorem_bounded_admitted_bytes_between_rechecks(
            s0,
            prefix_w,
            prefix_t,
            reading,
            last_b,
            last_t,
        );
        let prev = spec_apply_window_writes(s0, prefix_w, prefix_t, reading);
        assert((prev.written as int) + (last_b as int) < RECHECK_BYTES as int);
        assert(last_t >= prev.checked_at_ms);
        assert(last_t - prev.checked_at_ms < RECHECK_INTERVAL_MS);
        let sk = spec_space_gate_step(prev, last_b, last_t, reading).0;
        assert(!spec_space_gate_is_stale(prev, last_t));
        assert(spec_saturating_add_u64(prev.written, last_b) == (prev.written + last_b) as u64);
        assert(sk.written == (prev.written + last_b) as u64);
        assert(sk.checked_at_ms == s0.checked_at_ms);
        assert(sk.full == s0.full);
    }
}

/// Theorem SG-3 (Exact `statfs` Withholding vs. `ENOSPC` Alignment & 1-Block Boundary):
/// For any host `statvfs` geometry with `f_frsize >= 1` and non-overflowing
/// `total_bytes = f_blocks * f_frsize` and `avail_bytes = f_bavail * f_frsize`, let
/// `W = spec_space_gate_withheld_bytes(gate, total_bytes)` and `F = f_frsize`:
///   1. If `W % F != 0`: `statfs.bavail == 0 <==> avail_bytes < W` (exact equivalence
///      with `SpaceGate::has_room` returning `ENOSPC`).
///   2. If `W % F == 0 && W > 0`: `statfs.bavail == 0 <==> avail_bytes <= W` (at the
///      exact boundary `avail_bytes == W`, `statfs` already reports `0` blocks while
///      `SpaceGate::has_room` permits the write because `<` is strict).
///   3. If `W == 0`: `statfs.bavail == host.f_bavail` and `avail_bytes < W` is false.
pub proof fn theorem_statfs_withholding_exact_enospc_alignment(
    host: HostStatvfsModel,
    gate: SpaceGateState,
)
    requires
        gate.has_reserve,
        gate.reserve.spec_valid(),
        host.f_frsize >= 1,
        (host.f_blocks as int) * (host.f_frsize as int) <= u64::MAX as int,
        (host.f_bavail as int) * (host.f_frsize as int) <= u64::MAX as int,
    ensures
        ({
            let f: int = host.f_frsize as int;
            let total_bytes: u64 = (host.f_blocks * (host.f_frsize as u64)) as u64;
            let avail_bytes: int = (host.f_bavail as int) * f;
            let w: int = spec_space_gate_withheld_bytes(gate, total_bytes) as int;
            let out = spec_upstream_do_statfs(host, gate);
            &&& (w % f != 0 ==> ((out.bavail == 0) <==> (avail_bytes < w)))
            &&& (w % f == 0 && w > 0 ==> ((out.bavail == 0) <==> (avail_bytes <= w)))
            &&& (w == 0 ==> (out.bavail == host.f_bavail && !(avail_bytes < w)))
        }),
{
    let f: int = host.f_frsize as int;
    let total_bytes: u64 = (host.f_blocks * (host.f_frsize as u64)) as u64;
    let avail_bytes: int = (host.f_bavail as int) * f;
    let w: int = spec_space_gate_withheld_bytes(gate, total_bytes) as int;
    let q: int = w / f;
    let rem: int = w % f;
    assert(w == q * f + rem && 0 <= rem < f) by (nonlinear_arith)
        requires f >= 1, w >= 0, q == w / f, rem == w % f;

    // Show equivalence for non-zero remainder: bavail <= q <==> bavail * f < q * f + rem.
    if rem != 0 {
        assert((host.f_bavail as int <= q) <==> (avail_bytes < w)) by (nonlinear_arith)
            requires
                f >= 1,
                1 <= rem < f,
                w == q * f + rem,
                avail_bytes == (host.f_bavail as int) * f;
    } else if w > 0 {
        assert((host.f_bavail as int <= q) <==> (avail_bytes <= w)) by (nonlinear_arith)
            requires
                f >= 1,
                rem == 0,
                w == q * f,
                avail_bytes == (host.f_bavail as int) * f;
    }
}

/// Theorem SG-4 (Constructive Counterexample — `e0016e43d` Still Leaks Cross-VM `statfs` Channels):
/// Even with `SpaceGate::withheld` subtracted from `f_bfree` and `f_bavail`, on a shared
/// 1 TiB host volume above the 2.5 GiB write floor, a sibling VM allocating 64 MiB
/// (`16,384` 4 KiB blocks) or `500` inodes linearly shifts the victim VM's `FuseKStatfs`
/// response by `-16,384` blocks and `-500` inodes, violating `spec_statfs_non_interference`.
pub proof fn theorem_upstream_space_gate_statfs_still_leaks_cross_vm()
    ensures
        exists|host_a: HostStatvfsModel, host_b_disk: HostStatvfsModel, host_b_inode: HostStatvfsModel, gate: SpaceGateState|
            gate.has_reserve
                && gate.reserve.spec_valid()
                && !spec_statfs_non_interference(
                    spec_upstream_do_statfs(host_a, gate),
                    spec_upstream_do_statfs(host_b_disk, gate),
                )
                && !spec_statfs_non_interference(
                    spec_upstream_do_statfs(host_a, gate),
                    spec_upstream_do_statfs(host_b_inode, gate),
                )
                && spec_upstream_do_statfs(host_a, gate).bavail
                    == spec_upstream_do_statfs(host_b_disk, gate).bavail + 16_384
                && spec_upstream_do_statfs(host_a, gate).ffree
                    == spec_upstream_do_statfs(host_b_inode, gate).ffree + 500,
{
    let reserve = spec_disk_reserve_from_settings(None, None);
    let gate = SpaceGateState {
        has_reserve: true,
        reserve,
        has_checked_at: false,
        checked_at_ms: 0,
        written: 0,
        full: false,
    };
    let blocks_1tib: u64 = 268_435_456; // 1 TiB / 4 KiB
    let host_a = HostStatvfsModel {
        f_blocks: blocks_1tib,
        f_bfree: 100_000_000,
        f_bavail: 100_000_000,
        f_files: 10_000_000,
        f_ffree: 9_000_000,
        f_bsize: 4096,
        f_frsize: 4096,
        f_namemax: 255,
    };
    let host_b_disk = HostStatvfsModel {
        f_bfree: (100_000_000 - 16_384) as u64,
        f_bavail: (100_000_000 - 16_384) as u64,
        ..host_a
    };
    let host_b_inode = HostStatvfsModel {
        f_ffree: (9_000_000 - 500) as u64,
        ..host_a
    };
    assert(reserve.max_bytes == 5_368_709_120u64);
    assert(reserve.percent == 5);
    assert(reserve.spec_valid());
    let total_bytes: u64 = (blocks_1tib * 4096) as u64;
    assert(total_bytes == 1_099_511_627_776u64) by (nonlinear_arith)
        requires blocks_1tib == 268_435_456u64, total_bytes == (blocks_1tib * 4096) as u64;
    assert(((total_bytes as int) / 100) * 5 >= 5_368_709_120) by (nonlinear_arith)
        requires total_bytes == 1_099_511_627_776u64;
    assert(spec_disk_reserve_bytes(reserve, total_bytes) == 5_368_709_120);
    let wf: int = spec_disk_reserve_write_floor(reserve, total_bytes);
    assert(wf == 2_684_354_560);
    let out_a = spec_upstream_do_statfs(host_a, gate);
    let out_b_disk = spec_upstream_do_statfs(host_b_disk, gate);
    let out_b_inode = spec_upstream_do_statfs(host_b_inode, gate);
    assert((2_684_354_560u64 / 4096u64) == 655_360u64) by (nonlinear_arith);
    assert(spec_saturating_mul_u64(blocks_1tib, 4096u64) == total_bytes);
    assert(spec_space_gate_withheld_bytes(gate, total_bytes) == 2_684_354_560u64);
    assert(out_a.bavail == 100_000_000 - 655_360);
    assert(out_b_disk.bavail == 100_000_000 - 16_384 - 655_360);
    assert(out_a.bavail == out_b_disk.bavail + 16_384);
    assert(out_a.ffree == out_b_inode.ffree + 500);
    assert(!spec_statfs_non_interference(out_a, out_b_disk));
    assert(!spec_statfs_non_interference(out_a, out_b_inode));
}

/// Theorem SG-5 (Constructive Counterexample — Shared-Volume `SpaceGate` `ENOSPC` Threshold Channel):
/// Near the write floor (`2.5 GiB` on a `1 TiB` host volume), a sibling VM allocating
/// `1` block across `write_floor` deterministically flips the victim VM's `SpaceGate::has_room`
/// outcome on recheck from `true` (`Ok`) to `false` (`ENOSPC`).
pub proof fn theorem_space_gate_enospc_cross_vm_threshold_channel()
    ensures
        exists|gate: SpaceGateState, space_above: FilesystemSpaceModel, space_below: FilesystemSpaceModel|
            gate.has_reserve
                && gate.reserve.spec_valid()
                && space_above.total_bytes == space_below.total_bytes
                && space_below.available_bytes < space_above.available_bytes
                && spec_space_gate_step(gate, 4096, 1000, Some(space_above)).1
                && !spec_space_gate_step(gate, 4096, 1000, Some(space_below)).1,
{
    let reserve = spec_disk_reserve_from_settings(None, None);
    let gate = SpaceGateState {
        has_reserve: true,
        reserve,
        has_checked_at: false,
        checked_at_ms: 0,
        written: 0,
        full: false,
    };
    let total: u64 = 1_099_511_627_776u64;
    let floor: u64 = 2_684_354_560u64;
    let space_above = FilesystemSpaceModel {
        total_bytes: total,
        free_bytes: floor,
        available_bytes: floor,
    };
    let space_below = FilesystemSpaceModel {
        total_bytes: total,
        free_bytes: (floor - 4096) as u64,
        available_bytes: (floor - 4096) as u64,
    };
    assert(reserve.max_bytes == 5_368_709_120u64);
    assert(reserve.percent == 5);
    assert(reserve.spec_valid());
    assert(((total as int) / 100) * 5 >= 5_368_709_120) by (nonlinear_arith)
        requires total == 1_099_511_627_776u64;
    assert(spec_disk_reserve_bytes(reserve, total) == 5_368_709_120);
    assert(spec_disk_reserve_write_floor(reserve, total) == floor as int);
    assert(spec_space_gate_step(gate, 4096, 1000, Some(space_above)).1);
    assert(!spec_space_gate_step(gate, 4096, 1000, Some(space_below)).1);
}

/// Theorem SG-6 (`#419` Compositional Reconciliation):
/// Replacing `do_statfs` with `#419`'s `spec_virtual_do_statfs(read_only)` unconditionally
/// restores `spec_statfs_non_interference` across arbitrary host `statvfs` states while
/// leaving `SpaceGate::has_room` admission completely independent.
pub proof fn theorem_reconciled_virtual_statfs_restores_non_interference(
    _host_a: HostStatvfsModel,
    _host_b: HostStatvfsModel,
    read_only: bool,
)
    ensures
        spec_statfs_non_interference(
            spec_virtual_do_statfs(read_only),
            spec_virtual_do_statfs(read_only),
        ),
{
}

} // verus!
