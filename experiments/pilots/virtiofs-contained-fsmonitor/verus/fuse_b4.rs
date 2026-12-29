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

//! Slice 8B (Pilot C-08): Formal `FuseProcessor` (`InodeTable` + `ops_{file,dir}.rs`)
//! Concurrency Model, Constructive Live Bug `B4` TOCTOU Counterexamples, and Proof of
//! the `ContainedDir`-Backed FUSE Fix (`03-virtiofs-contained-dir.patch`).
//!
//! ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe` in this file.

use vstd::prelude::*;
use crate::spec::*;
use crate::syscall_tcb::*;
use crate::contained_ops::*;

verus! {

// ============================================================================
// 1. Arbitrary-Depth Legacy POSIX Pathname Resolution & `B4` TOCTOU Proofs
// ============================================================================

/// Recursive POSIX multi-component path resolution `root / comps[0] / ... / comps[k-1]`:
/// Every intermediate component (`0 .. k-1`) ALWAYS follows symlinks in the OS kernel!
/// `final_nofollow` (`O_NOFOLLOW` on `open(2)` or `unlink(2)`) applies ONLY to `comps[k-1]`.
pub open spec fn posix_resolve_dir_chain(fs: FsState, cur_dir: u64, comps: Seq<u64>) -> Option<u64>
    decreases comps.len(),
{
    if comps.len() == 0 {
        Some(cur_dir)
    } else if !fs.children.dom().contains((cur_dir, comps[0])) {
        None
    } else {
        let next_ino = fs.children[(cur_dir, comps[0])];
        if !fs.kind.dom().contains(next_ino) {
            None
        } else {
            let resolved = match fs.kind[next_ino] {
                EntryType::Dir { .. } => Some(next_ino),
                EntryType::Symlink { kernel_target_ino, .. } =>
                    if fs.kind.dom().contains(kernel_target_ino) && is_dir_entry(fs.kind[kernel_target_ino]) {
                        Some(kernel_target_ino)
                    } else {
                        None
                    },
                _ => None,
            };
            match resolved {
                Some(d) => posix_resolve_dir_chain(fs, d, comps.subrange(1, comps.len() as int)),
                None => None,
            }
        }
    }
}

/// Legacy `OpenOptions::custom_flags(O_NOFOLLOW).open(&path)` (`ops_file.rs:59-65`).
pub open spec fn posix_path_open_nofollow(
    fs: FsState,
    parent_comps: Seq<u64>,
    leaf_name: u64,
) -> Option<u64> {
    match posix_resolve_dir_chain(fs, fs.root_ino, parent_comps) {
        None => None,
        Some(parent_ino) => {
            if !fs.children.dom().contains((parent_ino, leaf_name)) {
                None
            } else {
                let leaf_ino = fs.children[(parent_ino, leaf_name)];
                if fs.kind.dom().contains(leaf_ino) && is_regular_entry(fs.kind[leaf_ino]) {
                    Some(leaf_ino)
                } else {
                    None
                }
            }
        }
    }
}

/// Legacy `std::fs::remove_file(&path)` (`ops_dir.rs:171`): resolves `parent_comps` by path
/// (following intermediate symlinks!) and unlinks `leaf_name` in the resolved directory!
pub open spec fn posix_path_unlink_target_dir(fs: FsState, parent_comps: Seq<u64>) -> Option<u64> {
    posix_resolve_dir_chain(fs, fs.root_ino, parent_comps)
}

/// Legacy `InodeTable::is_contained_real_path` + `contained_target` (`inode_table.rs:128-155`):
/// At check time `t1`, every component along `parent_comps` is a real non-symlink directory
/// inside `in_subtree` and `leaf_name` is a regular file inside `in_subtree`.
pub open spec fn real_dir_chain_in_subtree(fs: FsState, cur_dir: u64, comps: Seq<u64>) -> Option<u64>
    decreases comps.len(),
{
    if comps.len() == 0 {
        Some(cur_dir)
    } else if !fs.children.dom().contains((cur_dir, comps[0])) {
        None
    } else {
        let c = fs.children[(cur_dir, comps[0])];
        if fs.in_subtree.contains(c) && fs.kind.dom().contains(c) && is_dir_entry(fs.kind[c]) {
            real_dir_chain_in_subtree(fs, c, comps.subrange(1, comps.len() as int))
        } else {
            None
        }
    }
}

pub open spec fn legacy_contained_target_passes(
    fs_t1: FsState,
    parent_comps: Seq<u64>,
    leaf_name: u64,
) -> bool {
    &&& fs_well_formed(fs_t1)
    &&& match real_dir_chain_in_subtree(fs_t1, fs_t1.root_ino, parent_comps) {
        None => false,
        Some(d) =>
            fs_t1.in_subtree.contains(d)
            && fs_t1.children.dom().contains((d, leaf_name))
            && {
                let f = fs_t1.children[(d, leaf_name)];
                fs_t1.in_subtree.contains(f)
                && fs_t1.kind.dom().contains(f)
                && is_regular_entry(fs_t1.kind[f])
            },
    }
}

proof fn lemma_real_chain_matches_posix_when_quiescent(fs: FsState, cur_dir: u64, comps: Seq<u64>)
    requires
        fs_well_formed(fs),
        fs.in_subtree.contains(cur_dir),
        fs.kind.dom().contains(cur_dir),
        is_dir_entry(fs.kind[cur_dir]),
        real_dir_chain_in_subtree(fs, cur_dir, comps).is_some(),
    ensures
        posix_resolve_dir_chain(fs, cur_dir, comps) == real_dir_chain_in_subtree(fs, cur_dir, comps),
    decreases comps.len(),
{
    if comps.len() > 0 {
        let c = fs.children[(cur_dir, comps[0])];
        lemma_real_chain_matches_posix_when_quiescent(fs, c, comps.subrange(1, comps.len() as int));
    }
}

/// Theorem B4-1 (Arbitrary-Depth Single-Writer Sufficiency):
/// If NO concurrent mutation occurs (`fs_t2 == fs_t1`), legacy path-based `FuseProcessor::do_open`
/// (`contained_target` + `open(&path, O_NOFOLLOW)`) opens an in-subtree regular file for ANY depth.
pub proof fn theorem_legacy_fuse_safe_under_quiescent_ancestors(
    fs_t1: FsState,
    parent_comps: Seq<u64>,
    leaf_name: u64,
)
    requires
        legacy_contained_target_passes(fs_t1, parent_comps, leaf_name),
    ensures
        match posix_path_open_nofollow(fs_t1, parent_comps, leaf_name) {
            Some(ino) => fs_t1.in_subtree.contains(ino) && is_regular_entry(fs_t1.kind[ino]),
            None => false,
        },
{
    lemma_real_chain_matches_posix_when_quiescent(fs_t1, fs_t1.root_ino, parent_comps);
}

/// Theorem B4-2 (Constructive Live Bug `B4` Read/Write Escape on `FuseProcessor::do_open`
/// AND Destructive Host Unlink/Create Escape on `do_unlink` / `do_create`):
/// Constructs valid `fs_t1 -> adversarial_step -> fs_t2` where:
/// 1. `legacy_contained_target_passes(fs_t1, [sub], "shadow")` holds at validation time `t1`;
/// 2. Concurrent mutator swaps `(root, "sub")` with `Symlink -> /etc` (`ino 900`, outside share);
/// 3. `FuseProcessor::do_open` (`open(&path, O_NOFOLLOW)`) opens `/etc/shadow` (`ino 901`, OUTSIDE share),
///    AND `FuseProcessor::do_unlink` (`remove_file(&path)`) resolves parent to `/etc` (`ino 900`, OUTSIDE share)!
pub proof fn theorem_b4_legacy_fuse_read_and_unlink_toctou_escape()
    ensures
        exists|fs_t1: FsState, fs_t2: FsState, parent_comps: Seq<u64>, leaf_name: u64, opened_ino: u64, unlink_dir: u64|
            legacy_contained_target_passes(fs_t1, parent_comps, leaf_name)
            && adversarial_step(fs_t1, fs_t2)
            && posix_path_open_nofollow(fs_t2, parent_comps, leaf_name) == Some(opened_ino)
            && !fs_t2.in_subtree.contains(opened_ino)
            && posix_path_unlink_target_dir(fs_t2, parent_comps) == Some(unlink_dir)
            && !fs_t2.in_subtree.contains(unlink_dir),
{
    let host_parent_ino: u64 = 800; // parent of share root (outside share)
    let root_ino: u64 = 1;
    let sub_ino: u64 = 2;
    let benign_file_ino: u64 = 3;
    let planted_sym_ino: u64 = 4;
    let host_etc_ino: u64 = 900;    // `/etc` OUTSIDE share
    let host_shadow_ino: u64 = 901; // `/etc/shadow` OUTSIDE share

    let dir_comp: u64 = 10;         // "sub"
    let leaf_name: u64 = 20;        // "shadow"
    let link_id: u64 = 77;

    let sym_target = SpecSymlinkTarget {
        is_absolute: true,
        under_root_prefix: false,
        has_trailing_slash: false,
        segments: seq![RawName::Clean(dir_comp)],
    };

    let subtree_t1 = Set::empty().insert(root_ino).insert(sub_ino).insert(benign_file_ino);
    let kind_t1 = Map::empty()
        .insert(host_parent_ino, EntryType::Dir { uid: 0, mode: 0o755 })
        .insert(root_ino, EntryType::Dir { uid: 1000, mode: 0o700 })
        .insert(sub_ino, EntryType::Dir { uid: 1000, mode: 0o755 })
        .insert(benign_file_ino, EntryType::RegularFile { uid: 1000, mode: 0o644, nlink: 1 })
        .insert(host_etc_ino, EntryType::Dir { uid: 0, mode: 0o755 })
        .insert(host_shadow_ino, EntryType::RegularFile { uid: 0, mode: 0o600, nlink: 1 });
    let parent_map = Map::empty()
        .insert(root_ino, host_parent_ino)
        .insert(sub_ino, root_ino)
        .insert(benign_file_ino, sub_ino)
        .insert(planted_sym_ino, root_ino);
    let children_t1 = Map::empty()
        .insert((root_ino, dir_comp), sub_ino)
        .insert((sub_ino, leaf_name), benign_file_ino)
        .insert((host_etc_ino, leaf_name), host_shadow_ino);
    let symlinks_map = Map::empty().insert(link_id, sym_target);

    let fs_t1 = FsState {
        root_id: 1,
        root_ino,
        host_uid: 1000,
        in_subtree: subtree_t1,
        parent_of: parent_map,
        kind: kind_t1,
        children: children_t1,
        symlinks: symlinks_map,
    };

    let subtree_t2 = subtree_t1.insert(planted_sym_ino);
    let kind_t2 = kind_t1.insert(
        planted_sym_ino,
        EntryType::Symlink { link_id, kernel_target_ino: host_etc_ino },
    );
    let children_t2 = Map::empty()
        .insert((root_ino, dir_comp), planted_sym_ino)
        .insert((sub_ino, leaf_name), benign_file_ino)
        .insert((host_etc_ino, leaf_name), host_shadow_ino);
    let fs_t2 = FsState {
        root_id: 1,
        root_ino,
        host_uid: 1000,
        in_subtree: subtree_t2,
        parent_of: parent_map,
        kind: kind_t2,
        children: children_t2,
        symlinks: symlinks_map,
    };

    let p_comps = seq![dir_comp];
    let empty_seq: Seq<u64> = Seq::empty();

    assert(p_comps.subrange(1, 1) =~= empty_seq);
    assert(real_dir_chain_in_subtree(fs_t1, sub_ino, empty_seq) == Some(sub_ino));
    assert(real_dir_chain_in_subtree(fs_t1, root_ino, p_comps) == Some(sub_ino));
    assert(fs_well_formed(fs_t1));
    assert(legacy_contained_target_passes(fs_t1, p_comps, leaf_name));

    assert(fs_well_formed(fs_t2));
    assert(adversarial_step(fs_t1, fs_t2));
    assert(posix_resolve_dir_chain(fs_t2, host_etc_ino, empty_seq) == Some(host_etc_ino));
    assert(posix_resolve_dir_chain(fs_t2, root_ino, p_comps) == Some(host_etc_ino));
    assert(posix_path_open_nofollow(fs_t2, p_comps, leaf_name) == Some(host_shadow_ino));
    assert(posix_path_unlink_target_dir(fs_t2, p_comps) == Some(host_etc_ino));
    assert(!fs_t2.in_subtree.contains(host_shadow_ino));
    assert(!fs_t2.in_subtree.contains(host_etc_ino));
}

// ============================================================================
// 2. Hardened `ContainedDir`-Backed `FuseProcessor` (`03-virtiofs-contained-dir.patch`)
// ============================================================================

/// Models `FuseProcessor` + `InodeTable` from `03-virtiofs-contained-dir.patch`:
/// Holds a persistent `root_dir: ContainedDir` capability, `root_active: bool`
/// (`active_root()` inode/dev verification), and `read_only: bool` mount mode.
pub struct PatchedFuseShare {
    pub root_dir: ContainedDir,
    pub root_still_matches: bool,
    pub read_only: bool,
}

impl PatchedFuseShare {
    pub open spec fn inv(&self, fs: FsState) -> bool {
        dir_contained(fs, self.root_dir) && self.root_dir.fd.ino == fs.root_ino
    }

    /// Mirrors `InodeTable::active_root()` (`03-patch` lines 88-92): refuses a replaced share root.
    pub fn active_root(&self, fs: Ghost<FsState>) -> (res: Result<ContainedDir, Errno>)
        requires
            fs_well_formed(fs@),
            self.inv(fs@),
        ensures
            match res {
                Ok(r) => dir_contained(fs@, r) && self.root_still_matches,
                Err(_) => true,
            },
    {
        if !self.root_still_matches {
            return Err(Errno::EAcces);
        }
        Ok(self.root_dir)
    }

    /// Mirrors `InodeTable::open_contained_child_parent` (`03-patch` lines 127-141) under adversary.
    pub fn open_contained_child_parent(
        &self,
        parent_rel: &Vec<RawName>,
        child_name: RawName,
        fs_trace: Ghost<Seq<FsState>>,
    ) -> (res: Result<(ContainedDir, RawName), Errno>)
        requires
            fs_trace@.len() == parent_rel@.len() + 1,
            fs_well_formed(fs_trace@[0]),
            self.inv(fs_trace@[0]),
            forall|t: int| 0 <= t < parent_rel@.len() ==>
                adversarial_step(#[trigger] fs_trace@[t], fs_trace@[t + 1]),
        ensures
            match res {
                Ok((parent_dir, checked_child)) =>
                    dir_contained(fs_trace@[parent_rel@.len() as int], parent_dir)
                    && is_clean_name(checked_child),
                Err(_) => true,
            },
    {
        let checked_child = check_component(child_name)?;
        let root = self.active_root(Ghost(fs_trace@[0]))?;
        let parent_dir = walk_under_adversary(&root, parent_rel, fs_trace)?;
        Ok((parent_dir, checked_child))
    }

    /// Hardened `FuseProcessor::do_open` (`03-patch` lines 494-546):
    /// Enforces `EROFS` on `writable || o_trunc` when `read_only`, resolves intra-workspace
    /// symlinks (`<= 40` hops) strictly inside `root_dir`, and opens regular files via `openat(..., O_NOFOLLOW)`.
    /// Closes Live Bug `B4` unconditionally even under concurrent `adversarial_step`!
    pub fn fuse_do_open(
        &self,
        stored_rel: &Vec<RawName>,
        writable: bool,
        o_trunc: bool,
        fs_resolve: Ghost<FsState>,
        fs_open: Ghost<FsState>,
    ) -> (res: Result<ContainedFile, Errno>)
        requires
            fs_well_formed(fs_resolve@),
            self.inv(fs_resolve@),
            adversarial_step(fs_resolve@, fs_open@),
        ensures
            (self.read_only && (writable || o_trunc)) ==> res == Err(Errno::ERofs),
            match res {
                Ok(file) =>
                    file_contained_regular(fs_open@, file)
                    && (!self.read_only || (!writable && !o_trunc)),
                Err(_) => true,
            },
    {
        if self.read_only && (writable || o_trunc) {
            return Err(Errno::ERofs);
        }
        let root = self.active_root(fs_resolve)?;
        open_resolved_regular_file(fs_resolve, fs_open, &root, stored_rel, false, writable, o_trunc)
    }

    /// Hardened `FuseProcessor::do_create` (new-file branch, `03-patch` lines 556-611):
    /// Walks `parent_rel` via `openat(O_DIRECTORY | O_NOFOLLOW)` under adversary, then creates
    /// exclusively via `O_CREAT | O_EXCL | O_NOFOLLOW` — immune to `B4` intermediate swap!
    pub fn fuse_do_create_new(
        &self,
        parent_rel: &Vec<RawName>,
        child_name: RawName,
        mode: u32,
        fs_trace: Ghost<Seq<FsState>>,
    ) -> (res: (Result<ContainedFile, Errno>, Ghost<FsState>))
        requires
            fs_trace@.len() == parent_rel@.len() + 1,
            fs_well_formed(fs_trace@[0]),
            self.inv(fs_trace@[0]),
            forall|t: int| 0 <= t < parent_rel@.len() ==>
                adversarial_step(#[trigger] fs_trace@[t], fs_trace@[t + 1]),
        ensures
            fs_well_formed(res.1@),
            outside_fs_unchanged(fs_trace@[parent_rel@.len() as int], res.1@),
            match res.0 {
                Ok(file) => file_contained_regular(res.1@, file) && !self.read_only,
                Err(_) => res.1@ == fs_trace@[parent_rel@.len() as int],
            },
    {
        let last_fs: Ghost<FsState> = Ghost(fs_trace@[parent_rel@.len() as int]);
        proof {
            lemma_trace_preserves_well_formed(fs_trace@, parent_rel@.len() as int);
        }
        if self.read_only {
            return (Err(Errno::ERofs), last_fs);
        }
        let (parent_dir, checked_name) = match self.open_contained_child_parent(parent_rel, child_name, fs_trace) {
            Ok(p) => p,
            Err(e) => return (Err(e), last_fs),
        };
        open_create_new_regular_file(last_fs, &parent_dir, checked_name, mode)
    }

    /// Hardened `FuseProcessor::do_unlink` (`03-patch` lines 404-414):
    /// Walks `parent_rel` via `ContainedDir` and unlinks via `unlinkat(..., NoRemoveDir)`.
    /// Even if an intermediate directory is swapped concurrently, outside host files are NEVER unlinked!
    pub fn fuse_do_unlink(
        &self,
        parent_rel: &Vec<RawName>,
        child_name: RawName,
        fs_trace: Ghost<Seq<FsState>>,
    ) -> (res: (Result<(), Errno>, Ghost<FsState>))
        requires
            fs_trace@.len() == parent_rel@.len() + 1,
            fs_well_formed(fs_trace@[0]),
            self.inv(fs_trace@[0]),
            forall|t: int| 0 <= t < parent_rel@.len() ==>
                adversarial_step(#[trigger] fs_trace@[t], fs_trace@[t + 1]),
        ensures
            fs_well_formed(res.1@),
            outside_fs_unchanged(fs_trace@[parent_rel@.len() as int], res.1@),
            res.0.is_ok() ==> !self.read_only,
    {
        let last_fs: Ghost<FsState> = Ghost(fs_trace@[parent_rel@.len() as int]);
        proof {
            lemma_trace_preserves_well_formed(fs_trace@, parent_rel@.len() as int);
        }
        if self.read_only {
            return (Err(Errno::ERofs), last_fs);
        }
        let (parent_dir, checked_name) = match self.open_contained_child_parent(parent_rel, child_name, fs_trace) {
            Ok(p) => p,
            Err(e) => return (Err(e), last_fs),
        };
        remove_non_directory(last_fs, &parent_dir, checked_name)
    }

    /// Hardened `FuseProcessor::rename_impl` (`03-patch` lines 426-440):
    /// Opens both `old_parent` and `new_parent` via `ContainedDir` capabilities and invokes `rename_to`.
    pub fn fuse_do_rename(
        &self,
        old_parent_rel: &Vec<RawName>,
        old_name: RawName,
        new_parent_rel: &Vec<RawName>,
        new_name: RawName,
        fs_old_trace: Ghost<Seq<FsState>>,
        fs_new_trace: Ghost<Seq<FsState>>,
    ) -> (res: (Result<(), Errno>, Ghost<FsState>))
        requires
            fs_old_trace@.len() == old_parent_rel@.len() + 1,
            fs_new_trace@.len() == new_parent_rel@.len() + 1,
            fs_well_formed(fs_old_trace@[0]),
            self.inv(fs_old_trace@[0]),
            fs_new_trace@[0] == fs_old_trace@[old_parent_rel@.len() as int],
            forall|t: int| 0 <= t < old_parent_rel@.len() ==>
                adversarial_step(#[trigger] fs_old_trace@[t], fs_old_trace@[t + 1]),
            forall|t: int| 0 <= t < new_parent_rel@.len() ==>
                adversarial_step(#[trigger] fs_new_trace@[t], fs_new_trace@[t + 1]),
        ensures
            fs_well_formed(res.1@),
            outside_fs_unchanged(fs_new_trace@[new_parent_rel@.len() as int], res.1@),
            res.0.is_ok() ==> !self.read_only,
    {
        let end_fs: Ghost<FsState> = Ghost(fs_new_trace@[new_parent_rel@.len() as int]);
        proof {
            lemma_trace_preserves_well_formed(fs_old_trace@, old_parent_rel@.len() as int);
            lemma_trace_preserves_dir_contained(fs_old_trace@, self.root_dir, old_parent_rel@.len() as int);
            lemma_trace_preserves_well_formed(fs_new_trace@, new_parent_rel@.len() as int);
        }
        if self.read_only {
            return (Err(Errno::ERofs), end_fs);
        }
        let (old_parent, c_old) = match self.open_contained_child_parent(old_parent_rel, old_name, fs_old_trace) {
            Ok(p) => p,
            Err(e) => return (Err(e), end_fs),
        };
        let (new_parent, c_new) = match self.open_contained_child_parent(new_parent_rel, new_name, fs_new_trace) {
            Ok(p) => p,
            Err(e) => return (Err(e), end_fs),
        };
        proof {
            lemma_trace_preserves_dir_contained(fs_new_trace@, old_parent, new_parent_rel@.len() as int);
        }
        rename_to(end_fs, &old_parent, c_old, &new_parent, c_new)
    }

    /// Hardened `FileHandleTable::restore` / `do_setattr(FATTR_SIZE)` (`03-patch` `open_contained_inode_no_follow`):
    /// Walks parents with `O_NOFOLLOW` and opens leaf with `O_NOFOLLOW` (refusing symlinks on leaf!).
    pub fn open_contained_inode_no_follow(
        &self,
        parent_rel: &Vec<RawName>,
        leaf_name: RawName,
        writable: bool,
        fs_trace: Ghost<Seq<FsState>>,
    ) -> (res: Result<ContainedFile, Errno>)
        requires
            fs_trace@.len() == parent_rel@.len() + 1,
            fs_well_formed(fs_trace@[0]),
            self.inv(fs_trace@[0]),
            forall|t: int| 0 <= t < parent_rel@.len() ==>
                adversarial_step(#[trigger] fs_trace@[t], fs_trace@[t + 1]),
        ensures
            match res {
                Ok(file) => file_contained_regular(fs_trace@[parent_rel@.len() as int], file),
                Err(_) => true,
            },
    {
        let last_fs: Ghost<FsState> = Ghost(fs_trace@[parent_rel@.len() as int]);
        proof {
            lemma_trace_preserves_well_formed(fs_trace@, parent_rel@.len() as int);
        }
        let (parent_dir, checked_leaf) = self.open_contained_child_parent(parent_rel, leaf_name, fs_trace)?;
        open_direct_regular_file(last_fs, &parent_dir, checked_leaf, writable, false)
    }
}

} // verus!
