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

//! Track 3: Verus capability-confinement proof for Capsem's
//! `ContainedDir` (`crates/capsem-foundation/src/unix/contained.rs`) vs.
//! `FuseProcessor::do_open`'s path-based `canonicalize()` TOCTOU gap (`B4`,
//! `crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_file.rs:39-65` +
//! `crates/capsem-core/src/hypervisor/fuse/inode_table.rs:128-165`).
//!
//! ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe` in this file.
//! All trusted POSIX syscall contracts live in `./syscall_tcb.rs` (audited <= 80 LoC).
//!
//! Run with:
//!   verus contained_proof.rs
//!
//! Mutant anti-vacuity checks (both MUST fail verification):
//!   verus --cfg mutant_drop_nofollow contained_proof.rs
//!   verus --cfg mutant_skip_fstat_regular contained_proof.rs

#![allow(unused_imports)]
mod syscall_tcb;

use vstd::prelude::*;
use syscall_tcb::*;

verus! {

// ============================================================================
// Part 1: `ContainedDir` capability-confinement proof under concurrent adversary
// ============================================================================

/// Capability handle representing an open directory FD anchored below `root_ino`.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ContainedDir {
    pub fd: RawFd,
}

/// Verified regular file handle guaranteed inside `in_subtree` and opened non-blocking.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ContainedFile {
    pub fd: RawFd,
}

pub open spec fn dir_contained(fs: FsState, dir: ContainedDir) -> bool {
    &&& fs.in_subtree.contains(dir.fd.ino)
    &&& fs.kind.dom().contains(dir.fd.ino)
    &&& fs.kind[dir.fd.ino] == EntryType::Dir
}

pub open spec fn file_contained_regular(fs: FsState, file: ContainedFile) -> bool {
    &&& fs.in_subtree.contains(file.fd.ino)
    &&& fs.kind.dom().contains(file.fd.ino)
    &&& fs.kind[file.fd.ino] == EntryType::RegularFile
    &&& file.fd.nonblock_opened
}

/// Mirrors `contained.rs:216-225`: reject `.`, `..`, `/`.
pub fn check_component(name: u64) -> (res: Result<(), Errno>)
    ensures
        res.is_ok() <==> (name != COMP_DOT && name != COMP_DOTDOT && name != COMP_SLASH),
{
    if name == COMP_DOT || name == COMP_DOTDOT || name == COMP_SLASH {
        Err(Errno::EInval)
    } else {
        Ok(())
    }
}

/// Mirrors `contained.rs:199-201`: `O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`.
pub fn dir_flags() -> (f: OpenFlags)
    ensures
        f.o_directory == true,
        f.o_cloexec == true,
        #[cfg(not(mutant_drop_nofollow))]
        f.o_nofollow == true,
{
    #[cfg(not(mutant_drop_nofollow))]
    {
        OpenFlags {
            o_directory: true,
            o_nofollow: true,
            o_nonblock: false,
            o_cloexec: true,
        }
    }
    #[cfg(mutant_drop_nofollow)]
    {
        // Mutant M1: drop O_NOFOLLOW during directory descent!
        OpenFlags {
            o_directory: true,
            o_nofollow: false,
            o_nonblock: false,
            o_cloexec: true,
        }
    }
}

/// Mirrors `contained.rs:310-321`: single-hop descriptor-relative descent.
pub fn descend(fs: Ghost<FsState>, dir: &ContainedDir, name: u64) -> (res: Result<ContainedDir, Errno>)
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *dir),
    ensures
        match res {
            Ok(child) => dir_contained(fs@, child),
            Err(_) => true,
        }
{
    check_component(name)?;
    let fd = sys_openat(fs, dir.fd.ino, name, dir_flags())?;
    Ok(ContainedDir { fd })
}

/// Mirrors `contained.rs:546-558`: descriptor-relative file open with `O_NOFOLLOW | O_NONBLOCK`
/// followed by post-open `fstat` regular-file verification.
pub fn open_file(fs: Ghost<FsState>, dir: &ContainedDir, name: u64) -> (res: Result<ContainedFile, Errno>)
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *dir),
    ensures
        match res {
            Ok(file) => file_contained_regular(fs@, file),
            Err(_) => true,
        }
{
    check_component(name)?;
    let flags = OpenFlags {
        o_directory: false,
        o_nofollow: true,
        o_nonblock: true,
        o_cloexec: true,
    };
    let fd = sys_openat(fs, dir.fd.ino, name, flags)?;
    #[cfg(not(mutant_skip_fstat_regular))]
    {
        if !sys_fstat_is_regular(fs, &fd) {
            return Err(Errno::EInval);
        }
    }
    Ok(ContainedFile { fd })
}

/// Multi-hop `ContainedDir::walk` + `open_file` under a CONCURRENT ADVERSARIAL MUTATOR
/// that may mutate the host filesystem arbitrarily (`adversarial_step`) between EVERY
/// single `openat` hop!
///
/// Proves Theorem `Spec_ContainedDirConcurrentConfinement`:
/// Starting from a contained root `dir`, walking `rel_dirs` one hop at a time and opening
/// `leaf_name` either returns `Err` or yields a regular file strictly inside `in_subtree`
/// of the final filesystem state — with ZERO single-writer assumption on the host tree.
pub fn walk_and_open_under_adversary(
    root: &ContainedDir,
    rel_dirs: &Vec<u64>,
    leaf_name: u64,
    fs_trace: Ghost<Seq<FsState>>,
) -> (res: Result<ContainedFile, Errno>)
    requires
        fs_trace@.len() == rel_dirs@.len() + 2,
        fs_well_formed(fs_trace@[0]),
        dir_contained(fs_trace@[0], *root),
        forall|t: int| 0 <= t < rel_dirs@.len() + 1 ==>
            adversarial_step(#[trigger] fs_trace@[t], fs_trace@[t + 1]),
    ensures
        match res {
            Ok(file) => file_contained_regular(fs_trace@[(rel_dirs@.len() + 1) as int], file),
            Err(_) => true,
        }
{
    let mut current = *root;
    let mut idx: usize = 0;
    while idx < rel_dirs.len()
        invariant
            idx <= rel_dirs.len(),
            fs_trace@.len() == rel_dirs@.len() + 2,
            fs_well_formed(fs_trace@[idx as int]),
            dir_contained(fs_trace@[idx as int], current),
            forall|t: int| 0 <= t < rel_dirs@.len() + 1 ==>
                adversarial_step(#[trigger] fs_trace@[t], fs_trace@[t + 1]),
        decreases rel_dirs.len() - idx,
    {
        let step_fs: Ghost<FsState> = Ghost(fs_trace@[idx as int]);
        current = descend(step_fs, &current, rel_dirs[idx])?;
        proof {
            // Advance across the adversarial mutation between hop `idx` and `idx + 1`.
            assert(adversarial_step(fs_trace@[idx as int], fs_trace@[(idx + 1) as int]));
        }
        idx += 1;
    }

    // Final adversarial step after opening the leaf file: open FD stays pinned to its
    // regular-file inode inside `in_subtree`.
    let open_fs: Ghost<FsState> = Ghost(fs_trace@[rel_dirs.len() as int]);
    let file = open_file(open_fs, &current, leaf_name)?;
    proof {
        let n: int = rel_dirs@.len() as int;
        assert(adversarial_step(fs_trace@[n], fs_trace@[n + 1]));
    }
    Ok(file)
}

// ============================================================================
// Part 2: Formalizing Live Bug B4 (`FuseProcessor::do_open` path TOCTOU)
// ============================================================================

/// Pure specification of POSIX 2-component path resolution `root / dir_comp / leaf_comp`
/// as executed by `std::fs::OpenOptions::custom_flags(O_NOFOLLOW).open(&path)` in
/// `crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_file.rs:39-65`.
///
/// Key POSIX law: `O_NOFOLLOW` on `open(2)` ONLY refuses a symlink in the FINAL component
/// (`leaf_comp`). It STILL FOLLOWS a symlink in any INTERMEDIATE component (`dir_comp`)!
pub open spec fn posix_path_open_2hop(
    fs: FsState,
    dir_comp: u64,
    leaf_comp: u64,
    final_nofollow: bool,
) -> Option<u64> {
    if !fs.children.dom().contains((fs.root_ino, dir_comp)) {
        None
    } else {
        let mid_ino = fs.children[(fs.root_ino, dir_comp)];
        // Intermediate component: POSIX open(2) ALWAYS follows symlinks here, even with O_NOFOLLOW!
        let resolved_dir = match fs.kind[mid_ino] {
            EntryType::Dir => Some(mid_ino),
            EntryType::Symlink { target } => Some(target),
            _ => None,
        };
        match resolved_dir {
            None => None,
            Some(d) => {
                if !fs.children.dom().contains((d, leaf_comp)) {
                    None
                } else {
                    let leaf_ino = fs.children[(d, leaf_comp)];
                    match fs.kind[leaf_ino] {
                        EntryType::RegularFile => Some(leaf_ino),
                        EntryType::Symlink { target } => {
                            if final_nofollow { None } else { Some(target) }
                        }
                        _ => None,
                    }
                }
            }
        }
    }
}

/// Models `InodeTable::contained_target` (`inode_table.rs:152-155`):
/// At check time `t1`, `dir_comp` is a real in-share directory and `leaf_comp` is a
/// regular file inside `in_subtree` (so `canonicalize()` returns `Ok` inside `root`).
pub open spec fn fuse_contained_target_passes(
    fs_t1: FsState,
    dir_comp: u64,
    leaf_comp: u64,
) -> bool {
    &&& fs_well_formed(fs_t1)
    &&& fs_t1.children.dom().contains((fs_t1.root_ino, dir_comp))
    &&& {
        let d = fs_t1.children[(fs_t1.root_ino, dir_comp)];
        &&& fs_t1.in_subtree.contains(d)
        &&& fs_t1.kind.dom().contains(d)
        &&& fs_t1.kind[d] == EntryType::Dir
        &&& fs_t1.children.dom().contains((d, leaf_comp))
        &&& {
            let f = fs_t1.children[(d, leaf_comp)];
            &&& fs_t1.in_subtree.contains(f)
            &&& fs_t1.kind.dom().contains(f)
            &&& fs_t1.kind[f] == EntryType::RegularFile
        }
    }
}

/// Theorem 2a (Single-Writer Condition):
/// If NO concurrent mutation occurs (`fs_t2 == fs_t1`), `FuseProcessor::do_open`
/// (`contained_target` + `open(&path, O_NOFOLLOW)`) stays inside `in_subtree`.
pub proof fn theorem_fuse_safe_only_under_single_writer(
    fs_t1: FsState,
    dir_comp: u64,
    leaf_comp: u64,
)
    requires
        fuse_contained_target_passes(fs_t1, dir_comp, leaf_comp),
    ensures
        match posix_path_open_2hop(fs_t1, dir_comp, leaf_comp, true) {
            Some(opened_ino) => fs_t1.in_subtree.contains(opened_ino),
            None => false,
        }
{
    let d = fs_t1.children[(fs_t1.root_ino, dir_comp)];
    let f = fs_t1.children[(d, leaf_comp)];
    assert(posix_path_open_2hop(fs_t1, dir_comp, leaf_comp, true) == Some(f));
    assert(fs_t1.in_subtree.contains(f));
}

/// Theorem 2b (Constructive Live Bug B4 Counterexample):
/// Proves that under a valid `adversarial_step(fs_t1, fs_t2)` between
/// `InodeTable::contained_target` (`ops_file.rs:39`) and `OpenOptions::open(&path)`
/// (`ops_file.rs:65`), EVEN WITH `O_NOFOLLOW` set (`final_nofollow == true`),
/// `FuseProcessor::do_open` ESCAPES the share and opens an outside host secret inode!
pub proof fn theorem_b4_fuse_toctou_escape_counterexample()
    ensures
        exists|fs_t1: FsState, fs_t2: FsState, dir_comp: u64, leaf_comp: u64, opened_ino: u64|
            fuse_contained_target_passes(fs_t1, dir_comp, leaf_comp)
            && adversarial_step(fs_t1, fs_t2)
            && posix_path_open_2hop(fs_t2, dir_comp, leaf_comp, true) == Some(opened_ino)
            && !fs_t2.in_subtree.contains(opened_ino),
{
    // Concrete witness inodes:
    let root_ino: u64 = 1;
    let sub_ino: u64 = 2;
    let benign_file_ino: u64 = 3;
    let symlink_ino: u64 = 4;      // planted at `root/sub` during TOCTOU window
    let host_etc_ino: u64 = 900;   // OUTSIDE share: `/etc`
    let host_shadow_ino: u64 = 901; // OUTSIDE share: `/etc/shadow`

    let dir_comp: u64 = 10;        // "sub"
    let leaf_comp: u64 = 20;       // "shadow"

    let subtree_t1: Set<u64> = Set::empty().insert(root_ino).insert(sub_ino).insert(benign_file_ino);
    let kind_t1: Map<u64, EntryType> = Map::empty()
        .insert(root_ino, EntryType::Dir)
        .insert(sub_ino, EntryType::Dir)
        .insert(benign_file_ino, EntryType::RegularFile)
        .insert(host_etc_ino, EntryType::Dir)
        .insert(host_shadow_ino, EntryType::RegularFile);
    let children_t1: Map<(u64, u64), u64> = Map::empty()
        .insert((root_ino, dir_comp), sub_ino)
        .insert((sub_ino, leaf_comp), benign_file_ino)
        .insert((host_etc_ino, leaf_comp), host_shadow_ino);
    let fs_t1 = FsState {
        root_ino,
        in_subtree: subtree_t1,
        kind: kind_t1,
        children: children_t1,
    };

    // At t2, concurrent host mutator replaces `(root_ino, "sub")` with `symlink_ino -> host_etc_ino`.
    let subtree_t2: Set<u64> = subtree_t1.insert(symlink_ino);
    let kind_t2: Map<u64, EntryType> = kind_t1.insert(symlink_ino, EntryType::Symlink { target: host_etc_ino });
    let children_t2: Map<(u64, u64), u64> = Map::empty()
        .insert((root_ino, dir_comp), symlink_ino)
        .insert((sub_ino, leaf_comp), benign_file_ino)
        .insert((host_etc_ino, leaf_comp), host_shadow_ino);
    let fs_t2 = FsState {
        root_ino,
        in_subtree: subtree_t2,
        kind: kind_t2,
        children: children_t2,
    };

    assert(fs_well_formed(fs_t1));
    assert(fuse_contained_target_passes(fs_t1, dir_comp, leaf_comp));
    assert(fs_well_formed(fs_t2));
    assert(adversarial_step(fs_t1, fs_t2));
    // O_NOFOLLOW only inspects final component ("shadow", a RegularFile) and follows
    // intermediate symlink `sub -> /etc`, opening `/etc/shadow` (ino 901)!
    assert(posix_path_open_2hop(fs_t2, dir_comp, leaf_comp, true) == Some(host_shadow_ino));
    assert(!fs_t2.in_subtree.contains(host_shadow_ino));
}

/// Theorem 2c (Hardened `ContainedDir`-Backed `FuseProcessor::do_open_contained`):
/// Replaces path-based `contained_target` + `open(&path)` with descriptor-relative
/// `descend` + `open_file` anchored on `root_dir`. Even when an arbitrary concurrent
/// `adversarial_step` fires between `descend` and `open_file`, the returned file is
/// guaranteed to be a regular file strictly inside `in_subtree`.
pub fn fuse_do_open_contained_2hop(
    root: &ContainedDir,
    dir_comp: u64,
    leaf_comp: u64,
    fs_t1: Ghost<FsState>,
    fs_t2: Ghost<FsState>,
) -> (res: Result<ContainedFile, Errno>)
    requires
        fs_well_formed(fs_t1@),
        dir_contained(fs_t1@, *root),
        adversarial_step(fs_t1@, fs_t2@),
    ensures
        match res {
            Ok(file) => file_contained_regular(fs_t2@, file),
            Err(_) => true,
        }
{
    let sub_dir = descend(fs_t1, root, dir_comp)?;
    // Even if the adversary swaps `root/dir_comp` with `Symlink(/etc)` here (`fs_t1 -> fs_t2`),
    // `sub_dir.fd` remains pinned to the original in-share directory inode!
    let file = open_file(fs_t2, &sub_dir, leaf_comp)?;
    Ok(file)
}

pub fn main() {}

} // verus!
