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

//! Slice 8D (Pilot C-08): Formal VirtioFS `FUSE_STATFS` Cross-VM Non-Interference
//! (`Spec_VirtioFsStatfsNonInterference`) & Capacity-Bounds Proofs.
//!
//! Proves:
//! 1. Unpatched `FuseProcessor::do_statfs` (`ops_meta.rs` on `upstream-main`) admits
//!    constructive cross-VM covert storage channels on both `Free disk space` (`bfree`/`bavail`)
//!    and `Free file slots` (`ffree`) whenever a sibling VM allocates blocks or inodes on the
//!    shared host volume.
//! 2. Virtualized `VirtualStatfs::to_kstatfs` (`exec_virtual_do_statfs`) unconditionally satisfies
//!    `Spec_VirtioFsStatfsNonInterference` across arbitrary host `statvfs` states and arbitrary
//!    multi-step sibling-VM allocation/deallocation traces, while preserving all POSIX bounds
//!    (`0 < blocks`, `0 < files`, `bavail <= bfree <= blocks`, `ffree <= files`, `bsize == 4096`,
//!    `frsize == 4096`, `namelen == 255`, and zero free counters on read-only shares).
//! 3. Per-VM usage accounting is monotonic and saturates cleanly to `0` under over-quota usage.
//!
//! ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe` in this file.

use vstd::prelude::*;
use crate::spec::*;

verus! {

/// Executable model of `VirtualStatfs::to_kstatfs` in
/// `crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_meta.rs`.
///
/// Accepts `host: HostStatvfs` explicitly as an input to demonstrate non-interference:
/// the verified implementation never depends on `host`, whereas seeded mutant
/// `mutant_statfs_leak_host_free` (M8) leaks `host.f_bfree` / `host.f_ffree`.
/// Seeded mutant `mutant_statfs_ro_nonzero_free` (M9) reports writable free capacity on
/// read-only shares, violating `spec_kstatfs_valid`.
pub fn exec_virtual_do_statfs(host: HostStatvfs, vm: VmStatfsState) -> (out: FuseKStatfsModel)
    ensures
        #[cfg(all(not(mutant_statfs_leak_host_free), not(mutant_statfs_ro_nonzero_free)))]
        (out == spec_virtual_do_statfs(vm)),
        spec_kstatfs_valid(out, vm.read_only),
{
    let _unused_host = host;
    let blocks: u64 = if vm.blocks > 0 { vm.blocks } else { 1 };
    let files: u64 = if vm.files > 0 { vm.files } else { 1 };

    let free_blocks_clean: u64 = if vm.used_blocks <= blocks {
        blocks - vm.used_blocks
    } else {
        0
    };
    let free_files_clean: u64 = if vm.used_files <= files {
        files - vm.used_files
    } else {
        0
    };

    #[cfg(mutant_statfs_leak_host_free)]
    let (bfree, bavail, ffree) = if vm.read_only {
        (0u64, 0u64, 0u64)
    } else {
        let leaked_b = if _unused_host.f_bfree <= blocks {
            _unused_host.f_bfree
        } else {
            blocks
        };
        let leaked_f = if _unused_host.f_ffree <= files {
            _unused_host.f_ffree
        } else {
            files
        };
        (leaked_b, leaked_b, leaked_f)
    };

    #[cfg(all(not(mutant_statfs_leak_host_free), mutant_statfs_ro_nonzero_free))]
    let (bfree, bavail, ffree) = (free_blocks_clean, free_blocks_clean, free_files_clean);

    #[cfg(all(not(mutant_statfs_leak_host_free), not(mutant_statfs_ro_nonzero_free)))]
    let (bfree, bavail, ffree) = if vm.read_only {
        (0u64, 0u64, 0u64)
    } else {
        (free_blocks_clean, free_blocks_clean, free_files_clean)
    };

    FuseKStatfsModel {
        blocks,
        bfree,
        bavail,
        files,
        ffree,
        bsize: VIRTUAL_STATFS_BLOCK_SIZE,
        namelen: VIRTUAL_STATFS_NAME_MAX,
        frsize: VIRTUAL_STATFS_BLOCK_SIZE,
        padding: 0,
    }
}

/// Executable two-world non-interference check: evaluates `exec_virtual_do_statfs` on
/// two arbitrary host `statvfs` states (`host_a`, `host_b`) for the same per-VM state `vm`
/// and proves `Spec_VirtioFsStatfsNonInterference`.
pub fn exec_statfs_non_interference_pair(
    host_a: HostStatvfs,
    host_b: HostStatvfs,
    vm: VmStatfsState,
) -> (pair: (FuseKStatfsModel, FuseKStatfsModel))
    ensures
        Spec_VirtioFsStatfsNonInterference(host_a, host_b, vm, pair.0, pair.1),
{
    let out_a = exec_virtual_do_statfs(host_a, vm);
    let out_b = exec_virtual_do_statfs(host_b, vm);
    (out_a, out_b)
}

/// Models an arbitrary host filesystem step caused by a sibling VM (writing blocks,
/// deleting files, creating inodes, or host background churn).
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum SiblingHostStep {
    /// Sibling VM allocates `delta_blocks` blocks and `delta_files` inodes.
    Allocate { delta_blocks: u64, delta_files: u64 },
    /// Sibling VM frees `delta_blocks` blocks and `delta_files` inodes.
    Free { delta_blocks: u64, delta_files: u64 },
}

pub open spec fn spec_apply_sibling_step(host: HostStatvfs, step: SiblingHostStep) -> HostStatvfs {
    match step {
        SiblingHostStep::Allocate { delta_blocks, delta_files } => {
            let next_bfree: u64 = if delta_blocks <= host.f_bfree {
                (host.f_bfree - delta_blocks) as u64
            } else {
                0
            };
            let next_bavail: u64 = if delta_blocks <= host.f_bavail {
                (host.f_bavail - delta_blocks) as u64
            } else {
                0
            };
            let next_ffree: u64 = if delta_files <= host.f_ffree {
                (host.f_ffree - delta_files) as u64
            } else {
                0
            };
            HostStatvfs {
                f_bfree: next_bfree,
                f_bavail: next_bavail,
                f_ffree: next_ffree,
                ..host
            }
        }
        SiblingHostStep::Free { delta_blocks, delta_files } => {
            let next_bfree: u64 = if host.f_bfree + delta_blocks <= host.f_blocks {
                (host.f_bfree + delta_blocks) as u64
            } else {
                host.f_blocks
            };
            let next_bavail: u64 = if host.f_bavail + delta_blocks <= host.f_blocks {
                (host.f_bavail + delta_blocks) as u64
            } else {
                host.f_blocks
            };
            let next_ffree: u64 = if host.f_ffree + delta_files <= host.f_files {
                (host.f_ffree + delta_files) as u64
            } else {
                host.f_files
            };
            HostStatvfs {
                f_bfree: next_bfree,
                f_bavail: next_bavail,
                f_ffree: next_ffree,
                ..host
            }
        }
    }
}

pub open spec fn spec_apply_sibling_trace(
    host0: HostStatvfs,
    steps: Seq<SiblingHostStep>,
) -> HostStatvfs
    decreases steps.len(),
{
    if steps.len() == 0 {
        host0
    } else {
        let prev = spec_apply_sibling_trace(host0, steps.subrange(0, steps.len() - 1));
        spec_apply_sibling_step(prev, steps[steps.len() - 1])
    }
}

/// Theorem 8D-1 (Constructive Counterexample — Legacy `do_statfs` Covert Storage Channels):
/// On unpatched `ops_meta.rs` (`spec_legacy_do_statfs`), a sibling VM allocating `1024`
/// blocks (4 MiB) or `64` inodes on the shared host volume deterministically alters the
/// victim VM's observed `FuseKStatfs`, violating `Spec_VirtioFsStatfsNonInterference`.
pub proof fn theorem_legacy_statfs_leaks_sibling_vm_allocations()
    ensures
        exists|host_before: HostStatvfs, host_after_disk: HostStatvfs, host_after_inode: HostStatvfs, vm: VmStatfsState|
            !Spec_VirtioFsStatfsNonInterference(
                host_before,
                host_after_disk,
                vm,
                spec_legacy_do_statfs(host_before),
                spec_legacy_do_statfs(host_after_disk),
            )
            && !Spec_VirtioFsStatfsNonInterference(
                host_before,
                host_after_inode,
                vm,
                spec_legacy_do_statfs(host_before),
                spec_legacy_do_statfs(host_after_inode),
            ),
{
    let host_before = HostStatvfs {
        f_blocks: 100_000_000,
        f_bfree: 50_000_000,
        f_bavail: 48_000_000,
        f_files: 10_000_000,
        f_ffree: 9_000_000,
        f_bsize: 4096,
        f_frsize: 4096,
        f_namemax: 255,
    };
    let host_after_disk = spec_apply_sibling_step(
        host_before,
        SiblingHostStep::Allocate { delta_blocks: 1024, delta_files: 0 },
    );
    let host_after_inode = spec_apply_sibling_step(
        host_before,
        SiblingHostStep::Allocate { delta_blocks: 0, delta_files: 64 },
    );
    let vm = VmStatfsState {
        read_only: false,
        blocks: DEFAULT_VIRTUAL_STATFS_BLOCKS,
        used_blocks: 0,
        files: DEFAULT_VIRTUAL_STATFS_FILES,
        used_files: 0,
    };
    assert(spec_legacy_do_statfs(host_before).bfree == 50_000_000);
    assert(spec_legacy_do_statfs(host_after_disk).bfree == 49_998_976);
    assert(spec_legacy_do_statfs(host_before) != spec_legacy_do_statfs(host_after_disk));
    assert(spec_legacy_do_statfs(host_before).ffree == 9_000_000);
    assert(spec_legacy_do_statfs(host_after_inode).ffree == 8_999_936);
    assert(spec_legacy_do_statfs(host_before) != spec_legacy_do_statfs(host_after_inode));
    assert(!Spec_VirtioFsStatfsNonInterference(
        host_before,
        host_after_disk,
        vm,
        spec_legacy_do_statfs(host_before),
        spec_legacy_do_statfs(host_after_disk),
    ));
    assert(!Spec_VirtioFsStatfsNonInterference(
        host_before,
        host_after_inode,
        vm,
        spec_legacy_do_statfs(host_before),
        spec_legacy_do_statfs(host_after_inode),
    ));
}

/// Theorem 8D-2 (Single-Step Cross-VM Non-Interference & POSIX Bounds):
/// For ANY two host `statvfs` states `host_a, host_b` and ANY per-VM share state `vm`,
/// `spec_virtual_do_statfs` satisfies `Spec_VirtioFsStatfsNonInterference`.
pub proof fn theorem_virtual_statfs_non_interference(
    host_a: HostStatvfs,
    host_b: HostStatvfs,
    vm: VmStatfsState,
)
    ensures
        Spec_VirtioFsStatfsNonInterference(
            host_a,
            host_b,
            vm,
            spec_virtual_do_statfs(vm),
            spec_virtual_do_statfs(vm),
        ),
{
}

/// Theorem 8D-3 (Inductive Multi-Step Two-VM Trace Non-Interference):
/// Over an arbitrary sequence of sibling-VM block/inode allocations and frees on the shared
/// host volume (`host_0 -> ... -> host_k`), victim VM `vm_b`'s `FUSE_STATFS` view at step `k`
/// is identically equal to its initial view at step `0` and always satisfies `spec_kstatfs_valid`.
pub proof fn theorem_virtual_statfs_two_vm_trace_non_interference(
    host0: HostStatvfs,
    steps: Seq<SiblingHostStep>,
    vm_b: VmStatfsState,
)
    ensures
        Spec_VirtioFsStatfsNonInterference(
            host0,
            spec_apply_sibling_trace(host0, steps),
            vm_b,
            spec_virtual_do_statfs(vm_b),
            spec_virtual_do_statfs(vm_b),
        ),
    decreases steps.len(),
{
    if steps.len() > 0 {
        theorem_virtual_statfs_two_vm_trace_non_interference(
            host0,
            steps.subrange(0, steps.len() - 1),
            vm_b,
        );
    }
}

/// Theorem 8D-4 (Per-VM Usage Monotonicity & Over-Quota Saturation):
/// Within a single writable VM share of fixed capacity `(blocks, files)`, increasing
/// `used_blocks` or `used_files` monotonically decreases `bfree`/`bavail`/`ffree`
/// (saturating at `0`) while preserving `spec_kstatfs_valid`.
pub proof fn theorem_virtual_statfs_monotonic_per_vm_usage(
    vm1: VmStatfsState,
    vm2: VmStatfsState,
)
    requires
        !vm1.read_only,
        !vm2.read_only,
        vm1.blocks == vm2.blocks,
        vm1.files == vm2.files,
        vm1.used_blocks <= vm2.used_blocks,
        vm1.used_files <= vm2.used_files,
    ensures
        spec_kstatfs_valid(spec_virtual_do_statfs(vm1), false),
        spec_kstatfs_valid(spec_virtual_do_statfs(vm2), false),
        spec_virtual_do_statfs(vm2).bfree <= spec_virtual_do_statfs(vm1).bfree,
        spec_virtual_do_statfs(vm2).bavail <= spec_virtual_do_statfs(vm1).bavail,
        spec_virtual_do_statfs(vm2).ffree <= spec_virtual_do_statfs(vm1).ffree,
        (vm2.used_blocks >= vm2.blocks && vm2.blocks > 0) ==> spec_virtual_do_statfs(vm2).bfree == 0,
        (vm2.used_files >= vm2.files && vm2.files > 0) ==> spec_virtual_do_statfs(vm2).ffree == 0,
{
}

/// Theorem 8D-5 (Default Share Realistic Capacity & Read-Only Zero-Free Guarantee):
/// Default writable shares report 64 GiB (`16_777_216` 4 KiB blocks) and `1_048_576` free
/// inodes; default read-only shares report identical total geometry with `0` free blocks/inodes.
pub proof fn theorem_default_virtual_statfs_realistic_capacity()
    ensures
        ({
            let rw = spec_virtual_do_statfs(VmStatfsState {
                read_only: false,
                blocks: DEFAULT_VIRTUAL_STATFS_BLOCKS,
                used_blocks: 0,
                files: DEFAULT_VIRTUAL_STATFS_FILES,
                used_files: 0,
            });
            let ro = spec_virtual_do_statfs(VmStatfsState {
                read_only: true,
                blocks: DEFAULT_VIRTUAL_STATFS_BLOCKS,
                used_blocks: 0,
                files: DEFAULT_VIRTUAL_STATFS_FILES,
                used_files: 0,
            });
            &&& spec_kstatfs_valid(rw, false)
            &&& spec_kstatfs_valid(ro, true)
            &&& rw.blocks == DEFAULT_VIRTUAL_STATFS_BLOCKS
            &&& rw.bfree == DEFAULT_VIRTUAL_STATFS_BLOCKS
            &&& rw.bavail == DEFAULT_VIRTUAL_STATFS_BLOCKS
            &&& rw.files == DEFAULT_VIRTUAL_STATFS_FILES
            &&& rw.ffree == DEFAULT_VIRTUAL_STATFS_FILES
            &&& ro.blocks == DEFAULT_VIRTUAL_STATFS_BLOCKS
            &&& ro.bfree == 0
            &&& ro.bavail == 0
            &&& ro.files == DEFAULT_VIRTUAL_STATFS_FILES
            &&& ro.ffree == 0
        }),
{
}

} // verus!
