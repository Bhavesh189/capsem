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

//! Slice 8A (Pilot C-08): Multi-component `ContainedDir` capability safety across
//! `open`, `create`, `mkdir`, `rename`, `unlink`, `hard_link`, `create_new_private_file`,
//! and stack-bounded 40-hop intra-root symlink resolution (`resolve_in_root`).
//!
//! ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe` in this file.

use vstd::prelude::*;
use crate::spec::*;
use crate::syscall_tcb::*;

verus! {

/// Mirrors `contained.rs:216-225`: reject empty, `.`, `..`, embedded/trailing `/`, and `\0`.
///
/// Seeded mutants:
/// - `mutant_allow_dotdot_escape` (M2): forgets to reject `RawName::DotDot`!
/// - `mutant_allow_trailing_slash_file` (M3): forgets to reject `RawName::TrailingSlash`!
pub fn check_component(name: RawName) -> (res: Result<RawName, Errno>)
    ensures
        #[cfg(all(not(mutant_allow_dotdot_escape), not(mutant_allow_trailing_slash_file)))]
        (res.is_ok() <==> is_clean_name(name)),
        res matches Ok(checked) ==> checked == name,
{
    match name {
        RawName::Clean(_) => Ok(name),
        RawName::DotDot => {
            #[cfg(mutant_allow_dotdot_escape)]
            { Ok(name) }
            #[cfg(not(mutant_allow_dotdot_escape))]
            { Err(Errno::EInval) }
        }
        RawName::TrailingSlash(_) => {
            #[cfg(mutant_allow_trailing_slash_file)]
            { Ok(name) }
            #[cfg(not(mutant_allow_trailing_slash_file))]
            { Err(Errno::EInval) }
        }
        RawName::Dot | RawName::EmptyOrInvalid => Err(Errno::EInval),
    }
}

/// Mirrors `contained.rs:199-201`: `O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`.
///
/// Seeded mutant `mutant_drop_nofollow` (M1): drops `O_NOFOLLOW`.
pub fn dir_flags() -> (f: OpenFlags)
    ensures
        f.o_directory == true,
        f.o_cloexec == true,
        f.o_creat == false,
        f.writable == false,
        #[cfg(not(mutant_drop_nofollow))]
        (f.o_nofollow == true),
{
    #[cfg(not(mutant_drop_nofollow))]
    let nofollow = true;
    #[cfg(mutant_drop_nofollow)]
    let nofollow = false;

    OpenFlags {
        o_directory: true,
        o_nofollow: nofollow,
        o_nonblock: false,
        o_cloexec: true,
        o_creat: false,
        o_excl: false,
        writable: false,
        o_trunc: false,
    }
}

/// Single-hop directory descent (`contained.rs:310-321`).
pub fn descend(
    fs: Ghost<FsState>,
    dir: &ContainedDir,
    name: RawName,
) -> (res: Result<ContainedDir, Errno>)
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *dir),
    ensures
        match res {
            Ok(child) => dir_contained(fs@, child),
            Err(_) => true,
        },
{
    let checked = check_component(name)?;
    let (fd_res, _fs_out) = sys_openat(fs, dir.fd.ino, checked, dir_flags(), 0);
    let fd = fd_res?;
    Ok(ContainedDir { root_id: dir.root_id, fd })
}

/// Create-if-absent then descend (`contained.rs:324-331`, `mkdir` capability).
/// Proves `mkdir` never crosses a symlink (`EEXIST` on symlink -> `descend` refuses with `ELOOP`)
/// and never modifies outside directories (`outside_fs_unchanged`).
pub fn descend_or_create(
    fs: Ghost<FsState>,
    dir: &ContainedDir,
    name: RawName,
    mode: u32,
) -> (res: (Result<ContainedDir, Errno>, Ghost<FsState>))
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *dir),
    ensures
        fs_well_formed(res.1@),
        outside_fs_unchanged(fs@, res.1@),
        open_fds_preserved(fs@, res.1@),
        match res.0 {
            Ok(child) => dir_contained(res.1@, child),
            Err(_) => true,
        },
{
    let checked = match check_component(name) {
        Ok(c) => c,
        Err(e) => return (Err(e), fs),
    };
    let (mk_res, fs_after_mk) = sys_mkdirat(fs, dir.fd.ino, checked, mode);
    match mk_res {
        Ok(()) | Err(Errno::EExist) => {}
        Err(e) => return (Err(e), fs_after_mk),
    }
    let child_res = descend(fs_after_mk, dir, checked);
    (child_res, fs_after_mk)
}

/// Multi-hop `ContainedDir::walk` (`contained.rs:334-336`) under an arbitrary concurrent
/// adversary interleaved between EVERY `openat` hop!
pub fn walk_under_adversary(
    root: &ContainedDir,
    rel_names: &Vec<RawName>,
    fs_trace: Ghost<Seq<FsState>>,
) -> (res: Result<ContainedDir, Errno>)
    requires
        fs_trace@.len() == rel_names@.len() + 1,
        fs_well_formed(fs_trace@[0]),
        dir_contained(fs_trace@[0], *root),
        forall|t: int| 0 <= t < rel_names@.len() ==>
            adversarial_step(#[trigger] fs_trace@[t], fs_trace@[t + 1]),
    ensures
        match res {
            Ok(leaf_dir) => dir_contained(fs_trace@[rel_names@.len() as int], leaf_dir),
            Err(_) => true,
        },
{
    let mut current = *root;
    let mut idx: usize = 0;
    while idx < rel_names.len()
        invariant
            idx <= rel_names.len(),
            fs_trace@.len() == rel_names@.len() + 1,
            fs_well_formed(fs_trace@[idx as int]),
            dir_contained(fs_trace@[idx as int], current),
            forall|t: int| 0 <= t < rel_names@.len() ==>
                adversarial_step(#[trigger] fs_trace@[t], fs_trace@[t + 1]),
        decreases rel_names.len() - idx,
    {
        current = descend(Ghost(fs_trace@[idx as int]), &current, rel_names[idx])?;
        proof {
            assert(adversarial_step(fs_trace@[idx as int], fs_trace@[(idx + 1) as int]));
        }
        idx += 1;
    }
    Ok(current)
}

/// Multi-hop `ContainedDir::walk_creating` (`contained.rs:339-341`) proving `mkdir -p`
/// never crosses a planted symlink and preserves `outside_fs_unchanged` across all hops.
pub fn walk_creating(
    fs0: Ghost<FsState>,
    root: &ContainedDir,
    rel_names: &Vec<RawName>,
    mode: u32,
) -> (res: (Result<ContainedDir, Errno>, Ghost<FsState>))
    requires
        fs_well_formed(fs0@),
        dir_contained(fs0@, *root),
    ensures
        fs_well_formed(res.1@),
        outside_fs_unchanged(fs0@, res.1@),
        open_fds_preserved(fs0@, res.1@),
        match res.0 {
            Ok(leaf_dir) => dir_contained(res.1@, leaf_dir),
            Err(_) => true,
        },
{
    let mut current = *root;
    let mut cur_fs = fs0;
    let mut idx: usize = 0;
    while idx < rel_names.len()
        invariant
            idx <= rel_names.len(),
            fs_well_formed(cur_fs@),
            outside_fs_unchanged(fs0@, cur_fs@),
            open_fds_preserved(fs0@, cur_fs@),
            dir_contained(cur_fs@, current),
        decreases rel_names.len() - idx,
    {
        let ghost prev_fs = cur_fs@;
        let (step_res, next_fs) = descend_or_create(cur_fs, &current, rel_names[idx], mode);
        proof {
            lemma_outside_unchanged_transitive(fs0@, prev_fs, next_fs@);
            lemma_open_fds_preserved_transitive(fs0@, prev_fs, next_fs@);
        }
        cur_fs = next_fs;
        match step_res {
            Ok(d) => current = d,
            Err(e) => return (Err(e), cur_fs),
        }
        idx += 1;
    }
    (Ok(current), cur_fs)
}

/// Direct regular-file open without `O_CREAT` (`03-virtiofs-contained-dir.patch` `open_direct_regular_file`).
pub fn open_direct_regular_file(
    fs: Ghost<FsState>,
    dir: &ContainedDir,
    name: RawName,
    writable: bool,
    o_trunc: bool,
) -> (res: Result<ContainedFile, Errno>)
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *dir),
    ensures
        match res {
            Ok(file) => file_contained_regular(fs@, file),
            Err(_) => true,
        },
{
    let checked = check_component(name)?;
    if o_trunc && !writable {
        return Err(Errno::EInval);
    }
    #[cfg(not(mutant_drop_nofollow))]
    let nofollow = true;
    #[cfg(mutant_drop_nofollow)]
    let nofollow = false;

    let flags = OpenFlags {
        o_directory: false,
        o_nofollow: nofollow,
        o_nonblock: true,
        o_cloexec: true,
        o_creat: false,
        o_excl: false,
        writable,
        o_trunc,
    };
    let (fd_res, _fs_out) = sys_openat(fs, dir.fd.ino, checked, flags, 0);
    let fd = fd_res?;
    let kind = sys_fstat(fs, &fd);
    match kind {
        EntryType::RegularFile { .. } => Ok(ContainedFile { root_id: dir.root_id, fd }),
        _ => Err(Errno::EAcces),
    }
}

/// Exclusive regular-file creation (`O_CREAT | O_EXCL | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC`,
/// `contained.rs:87` `write_create_new` & `03-virtiofs-contained-dir.patch` `fuse_create_new`).
/// Proves dangling symlinks at `name` fail with `EEXIST` and NEVER create outside targets!
pub fn open_create_new_regular_file(
    fs: Ghost<FsState>,
    dir: &ContainedDir,
    name: RawName,
    mode: u32,
) -> (res: (Result<ContainedFile, Errno>, Ghost<FsState>))
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *dir),
    ensures
        fs_well_formed(res.1@),
        outside_fs_unchanged(fs@, res.1@),
        open_fds_preserved(fs@, res.1@),
        match res.0 {
            Ok(file) =>
                file_contained_regular(res.1@, file)
                && res.1@.kind[file.fd.ino] == EntryType::RegularFile {
                    uid: fs@.host_uid,
                    mode: mode & 0o777,
                    nlink: 1,
                },
            Err(_) => res.1@ == fs@,
        },
{
    let checked = match check_component(name) {
        Ok(c) => c,
        Err(e) => return (Err(e), fs),
    };
    let flags = OpenFlags {
        o_directory: false,
        o_nofollow: true,
        o_nonblock: true,
        o_cloexec: true,
        o_creat: true,
        o_excl: true,
        writable: true,
        o_trunc: false,
    };
    let (fd_res, fs_after) = sys_openat(fs, dir.fd.ino, checked, flags, mode);
    let fd = match fd_res {
        Ok(f) => f,
        Err(e) => return (Err(e), fs_after),
    };
    let kind = sys_fstat(fs_after, &fd);
    match kind {
        EntryType::RegularFile { .. } => (Ok(ContainedFile { root_id: dir.root_id, fd }), fs_after),
        _ => (Err(Errno::EAcces), fs_after),
    }
}

/// Exclusive owner-only `0o600` single-link private file creation (`contained.rs:572-603`).
pub fn create_new_private_file(
    fs: Ghost<FsState>,
    dir: &ContainedDir,
    name: RawName,
    host_uid: u32,
) -> (res: (Result<ContainedFile, Errno>, Ghost<FsState>))
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *dir),
        host_uid == fs@.host_uid,
    ensures
        fs_well_formed(res.1@),
        outside_fs_unchanged(fs@, res.1@),
        match res.0 {
            Ok(file) => private_file_contained(res.1@, file),
            Err(_) => true,
        },
{
    let (file_res, fs_after) = open_create_new_regular_file(fs, dir, name, 0o600);
    let file = match file_res {
        Ok(f) => f,
        Err(e) => return (Err(e), fs_after),
    };
    let kind = sys_fstat(fs_after, &file.fd);
    match kind {
        EntryType::RegularFile { uid, mode, nlink } => {
            if uid != host_uid || nlink != 1 || (mode & 0o777) != 0o600 {
                (Err(Errno::EAcces), fs_after)
            } else {
                proof {
                    // `open_create_new_regular_file` masks `0o600 & 0o777 == 0o600`.
                    assert((0o600u32 & 0o777u32) == 0o600u32) by (bit_vector);
                }
                (Ok(file), fs_after)
            }
        }
        _ => (Err(Errno::EAcces), fs_after),
    }
}

/// Open an existing unshared (`nlink == 1`) regular child (`contained.rs:561-565`).
pub fn open_single_link_file(
    fs: Ghost<FsState>,
    dir: &ContainedDir,
    name: RawName,
) -> (res: Result<ContainedFile, Errno>)
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *dir),
    ensures
        match res {
            Ok(file) =>
                file_contained_regular(fs@, file)
                && match fs@.kind[file.fd.ino] {
                    EntryType::RegularFile { nlink, .. } => nlink == 1,
                    _ => false,
                },
            Err(_) => true,
        },
{
    let file = open_direct_regular_file(fs, dir, name, false, false)?;
    match sys_fstat(fs, &file.fd) {
        EntryType::RegularFile { nlink: 1, .. } => Ok(file),
        _ => Err(Errno::EAcces),
    }
}

/// Inspect child kind without following symlinks (`contained.rs:525-532`).
pub fn entry_kind_no_follow(
    fs: Ghost<FsState>,
    dir: &ContainedDir,
    name: RawName,
) -> (res: Result<Option<EntryType>, Errno>)
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *dir),
    ensures
        match (name, res) {
            (RawName::Clean(id), Ok(Some(k))) =>
                fs@.children.dom().contains((dir.fd.ino, id))
                && k == fs@.kind[fs@.children[(dir.fd.ino, id)]],
            (RawName::Clean(id), Ok(None)) =>
                !fs@.children.dom().contains((dir.fd.ino, id)),
            (_, Ok(_)) => false,
            (_, Err(_)) => true,
        },
{
    let checked = check_component(name)?;
    match sys_fstatat_nofollow(fs, dir.fd.ino, checked) {
        Ok(k) => Ok(Some(k)),
        Err(Errno::ENoEnt) => Ok(None),
        Err(e) => Err(e),
    }
}

/// Remove a non-directory entry (file, symlink as link, or special) without following links
/// (`contained.rs:514-517`, `unlink` capability).
pub fn remove_non_directory(
    fs: Ghost<FsState>,
    dir: &ContainedDir,
    name: RawName,
) -> (res: (Result<(), Errno>, Ghost<FsState>))
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *dir),
    ensures
        fs_well_formed(res.1@),
        outside_fs_unchanged(fs@, res.1@),
        open_fds_preserved(fs@, res.1@),
        res.0.is_err() ==> res.1@ == fs@,
{
    let checked = match check_component(name) {
        Ok(c) => c,
        Err(e) => return (Err(e), fs),
    };
    sys_unlinkat(fs, dir.fd.ino, checked, false)
}

/// Remove a symlink child ONLY if `AT_SYMLINK_NOFOLLOW` confirms it is a symlink (`contained.rs:499-508`).
pub fn remove_symlink(
    fs: Ghost<FsState>,
    dir: &ContainedDir,
    name: RawName,
) -> (res: (Result<(), Errno>, Ghost<FsState>))
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *dir),
    ensures
        fs_well_formed(res.1@),
        outside_fs_unchanged(fs@, res.1@),
        open_fds_preserved(fs@, res.1@),
        match (name, res.0) {
            (RawName::Clean(id), Ok(())) =>
                fs@.children.dom().contains((dir.fd.ino, id))
                && is_symlink_entry(fs@.kind[fs@.children[(dir.fd.ino, id)]]),
            (_, Ok(())) => false,
            (_, Err(_)) => res.1@ == fs@,
        },
{
    let checked = match check_component(name) {
        Ok(c) => c,
        Err(e) => return (Err(e), fs),
    };
    match sys_fstatat_nofollow(fs, dir.fd.ino, checked) {
        Ok(EntryType::Symlink { .. }) => sys_unlinkat(fs, dir.fd.ino, checked, false),
        Ok(_) => (Err(Errno::EInval), fs),
        Err(e) => (Err(e), fs),
    }
}

/// Move a child between two `ContainedDir` capabilities (`contained.rs:453-458`, `rename` capability).
/// Enforces same-root confinement (`self.root_id == to.root_id`) so cross-root rename is impossible!
///
/// Seeded mutant `mutant_allow_cross_root_rename_hardlink` (M4): omits `from_dir.root_id == to_dir.root_id`.
pub fn rename_to(
    fs: Ghost<FsState>,
    from_dir: &ContainedDir,
    from_name: RawName,
    to_dir: &ContainedDir,
    to_name: RawName,
) -> (res: (Result<(), Errno>, Ghost<FsState>))
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *from_dir),
        // `to_dir` is a valid open directory somewhere on the host, and belongs to `fs@` iff `to_dir.root_id == fs@.root_id`:
        fs@.kind.dom().contains(to_dir.fd.ino),
        is_dir_entry(fs@.kind[to_dir.fd.ino]),
        (to_dir.root_id == fs@.root_id) ==> fs@.in_subtree.contains(to_dir.fd.ino),
    ensures
        fs_well_formed(res.1@),
        outside_fs_unchanged(fs@, res.1@),
        open_fds_preserved(fs@, res.1@),
        res.0.is_err() ==> res.1@ == fs@,
{
    #[cfg(not(mutant_allow_cross_root_rename_hardlink))]
    {
        if from_dir.root_id != to_dir.root_id {
            return (Err(Errno::EXdev), fs);
        }
    }
    let c_from = match check_component(from_name) {
        Ok(c) => c,
        Err(e) => return (Err(e), fs),
    };
    let c_to = match check_component(to_name) {
        Ok(c) => c,
        Err(e) => return (Err(e), fs),
    };
    sys_renameat(fs, from_dir.fd.ino, c_from, to_dir.fd.ino, c_to)
}

/// Hard-link a regular file across two `ContainedDir` handles in the same containment root,
/// including Capsem's post-`linkat` race-recovery rollback (`contained.rs:470-494`) if a
/// concurrent writer swapped `from_name` for a symlink between the pre-check and `linkat`!
pub fn hard_link_under_adversary(
    fs_pre: Ghost<FsState>,
    fs_link: Ghost<FsState>,
    from_dir: &ContainedDir,
    from_name: RawName,
    to_dir: &ContainedDir,
    to_name: RawName,
) -> (res: (Result<(), Errno>, Ghost<FsState>))
    requires
        fs_well_formed(fs_pre@),
        adversarial_step(fs_pre@, fs_link@),
        dir_contained(fs_pre@, *from_dir),
        fs_pre@.kind.dom().contains(to_dir.fd.ino),
        is_dir_entry(fs_pre@.kind[to_dir.fd.ino]),
        fs_link@.kind.dom().contains(to_dir.fd.ino),
        is_dir_entry(fs_link@.kind[to_dir.fd.ino]),
        (to_dir.root_id == fs_pre@.root_id) ==> fs_pre@.in_subtree.contains(to_dir.fd.ino),
    ensures
        fs_well_formed(res.1@),
        outside_fs_unchanged(fs_link@, res.1@),
        open_fds_preserved(fs_link@, res.1@),
        match (to_name, res.0) {
            (RawName::Clean(to_id), Ok(())) =>
                res.1@.children.dom().contains((to_dir.fd.ino, to_id))
                && res.1@.in_subtree.contains(res.1@.children[(to_dir.fd.ino, to_id)])
                && is_regular_entry(res.1@.kind[res.1@.children[(to_dir.fd.ino, to_id)]]),
            (_, Ok(())) => false,
            (_, Err(_)) => true,
        },
{
    #[cfg(not(mutant_allow_cross_root_rename_hardlink))]
    {
        if from_dir.root_id != to_dir.root_id {
            return (Err(Errno::EXdev), fs_link);
        }
    }
    let c_from = match check_component(from_name) {
        Ok(c) => c,
        Err(e) => return (Err(e), fs_link),
    };
    let c_to = match check_component(to_name) {
        Ok(c) => c,
        Err(e) => return (Err(e), fs_link),
    };
    // Step 1: Pre-check at `fs_pre` (`contained.rs:479`).
    match entry_kind_no_follow(fs_pre, from_dir, c_from) {
        Ok(Some(EntryType::RegularFile { .. })) => {}
        _ => return (Err(Errno::EInval), fs_link),
    }
    // Concurrent `adversarial_step(fs_pre, fs_link)` may swap `from_name` for a Symlink here!
    // Step 2: `linkat` without `AT_SYMLINK_FOLLOW` (`contained.rs:482-488`).
    let (link_res, fs_after_link) = sys_linkat_nofollow(fs_link, from_dir.fd.ino, c_from, to_dir.fd.ino, c_to);
    if let Err(e) = link_res {
        return (Err(e), fs_after_link);
    }
    // Step 3: Post-check destination; if a swapped symlink/FIFO got linked, unlink and refuse (`contained.rs:489-492`)!
    match entry_kind_no_follow(fs_after_link, to_dir, c_to) {
        Ok(Some(EntryType::RegularFile { .. })) => (Ok(()), fs_after_link),
        _ => {
            let (_rm_res, fs_rolled_back) = remove_non_directory(fs_after_link, to_dir, c_to);
            proof {
                lemma_outside_unchanged_transitive(fs_link@, fs_after_link@, fs_rolled_back@);
                lemma_open_fds_preserved_transitive(fs_link@, fs_after_link@, fs_rolled_back@);
            }
            (Err(Errno::EInval), fs_rolled_back)
        }
    }
}

// ============================================================================
// Stack-Bounded Intra-Root Symlink Resolution (`03-virtiofs-contained-dir.patch`)
// ============================================================================

/// Inductive trace lemma: `adversarial_step` preserves `fs_well_formed` across arbitrary steps.
pub proof fn lemma_trace_preserves_well_formed(fs_trace: Seq<FsState>, k: int)
    requires
        0 <= k < fs_trace.len(),
        fs_well_formed(fs_trace[0]),
        forall|t: int| 0 <= t < fs_trace.len() - 1 ==>
            adversarial_step(#[trigger] fs_trace[t], fs_trace[t + 1]),
    ensures
        fs_well_formed(fs_trace[k]),
        fs_trace[k].root_id == fs_trace[0].root_id,
        fs_trace[k].root_ino == fs_trace[0].root_ino,
    decreases k,
{
    if k > 0 {
        lemma_trace_preserves_well_formed(fs_trace, k - 1);
        assert(adversarial_step(fs_trace[k - 1], fs_trace[k]));
    }
}

/// Inductive trace lemma: open `ContainedDir` capabilities remain `dir_contained` across arbitrary `adversarial_step`s.
pub proof fn lemma_trace_preserves_dir_contained(fs_trace: Seq<FsState>, dir: ContainedDir, k: int)
    requires
        0 <= k < fs_trace.len(),
        dir_contained(fs_trace[0], dir),
        forall|t: int| 0 <= t < fs_trace.len() - 1 ==>
            adversarial_step(#[trigger] fs_trace[t], fs_trace[t + 1]),
    ensures
        dir_contained(fs_trace[k], dir),
    decreases k,
{
    if k > 0 {
        lemma_trace_preserves_dir_contained(fs_trace, dir, k - 1);
        assert(adversarial_step(fs_trace[k - 1], fs_trace[k]));
    }
}

/// Transitivity of `outside_fs_unchanged` across sequential capability operations.
pub proof fn lemma_outside_unchanged_transitive(a: FsState, b: FsState, c: FsState)
    requires
        outside_fs_unchanged(a, b),
        outside_fs_unchanged(b, c),
    ensures
        outside_fs_unchanged(a, c),
{
    assert forall|ino: u64| #[trigger] a.kind.dom().contains(ino) && !a.in_subtree.contains(ino)
        implies !c.in_subtree.contains(ino) by {
        assert(!b.in_subtree.contains(ino));
        assert(b.kind.dom().contains(ino));
    }
    assert forall|ino: u64| !c.in_subtree.contains(ino) implies (
        !a.in_subtree.contains(ino)
        && c.kind.dom().contains(ino) == a.kind.dom().contains(ino)
        && (a.kind.dom().contains(ino) ==> c.kind[ino] == a.kind[ino])
    ) by {
        assert(!b.in_subtree.contains(ino));
        assert(!a.in_subtree.contains(ino));
    }
    assert forall|d: u64, name: u64| !c.in_subtree.contains(d) implies (
        c.children.dom().contains((d, name)) == a.children.dom().contains((d, name))
        && (a.children.dom().contains((d, name)) ==> c.children[(d, name)] == a.children[(d, name)])
    ) by {
        assert(!b.in_subtree.contains(d));
        assert(!a.in_subtree.contains(d));
    }
}

/// Transitivity of `open_fds_preserved` across sequential capability operations.
pub proof fn lemma_open_fds_preserved_transitive(a: FsState, b: FsState, c: FsState)
    requires
        open_fds_preserved(a, b),
        open_fds_preserved(b, c),
    ensures
        open_fds_preserved(a, c),
{
}

/// Helper: reverse-append `parts` onto `pending`.
fn push_reversed_segments(pending: &mut Vec<RawName>, parts: &Vec<RawName>)
{
    let mut idx = parts.len();
    while idx > 0
        invariant idx <= parts.len(),
        decreases idx,
    {
        idx -= 1;
        pending.push(parts[idx]);
    }
}

/// Models `ContainedDir::resolve_in_root` (`03-virtiofs-contained-dir.patch` lines 918-986):
/// Resolves multi-component relative paths with up to `MAX_CONTAINED_SYMLINK_HOPS = 40`
/// intra-root relative/absolute symlinks in user space over an explicit stack of open
/// `ContainedDir` capabilities — NEVER passing `".."` to the OS kernel!
///
/// Proves BOTH:
/// 1. **Total termination** via lexicographic measure `(MAX_CONTAINED_SYMLINK_HOPS + 1 - hops, pending.len())`
///    (symlink cycles return `Err(Errno::ELoop)` after 40 hops);
/// 2. **Unconditional subtree confinement**: every returned `(parent_dir, maybe_leaf)` has
///    `dir_contained(fs@, parent_dir)` and `maybe_leaf` is a clean single segment (`RawName::Clean`).
pub fn resolve_in_root(
    fs: Ghost<FsState>,
    root: &ContainedDir,
    rel_components: &Vec<RawName>,
) -> (res: Result<(ContainedDir, Option<RawName>), Errno>)
    requires
        fs_well_formed(fs@),
        dir_contained(fs@, *root),
    ensures
        match res {
            Ok((parent_dir, Some(leaf))) =>
                dir_contained(fs@, parent_dir) && is_clean_name(leaf),
            Ok((resolved_dir, None)) =>
                dir_contained(fs@, resolved_dir),
            Err(_) => true,
        },
{
    let mut dir_stack: Vec<ContainedDir> = Vec::new();
    dir_stack.push(*root);

    // Pre-validate caller path: only `Clean` or `Dot` allowed up front (`03-patch` lines 921-929).
    let mut pending: Vec<RawName> = Vec::new();
    let mut r_idx = rel_components.len();
    while r_idx > 0
        invariant
            r_idx <= rel_components.len(),
            forall|k: int| 0 <= k < pending@.len() ==> is_clean_name(pending@[k]),
        decreases r_idx,
    {
        r_idx -= 1;
        match rel_components[r_idx] {
            RawName::Clean(id) => pending.push(RawName::Clean(id)),
            RawName::Dot => {}
            _ => return Err(Errno::EAcces),
        }
    }

    let mut hops: usize = 0;
    while pending.len() > 0
        invariant
            dir_stack@.len() >= 1,
            dir_stack@[0] == *root,
            hops <= MAX_CONTAINED_SYMLINK_HOPS,
            fs_well_formed(fs@),
            forall|i: int| 0 <= i < dir_stack@.len() ==> dir_contained(fs@, #[trigger] dir_stack@[i]),
        decreases (MAX_CONTAINED_SYMLINK_HOPS + 1 - hops), pending.len(),
    {
        let seg = pending.pop().unwrap();
        match seg {
            RawName::Dot => {
                continue;
            }
            RawName::DotDot => {
                // Clamped at `root`: `..` above `root` fails closed with `EACCES`!
                if dir_stack.len() <= 1 {
                    #[cfg(mutant_allow_dotdot_escape)]
                    {
                        // Mutant M2: step `root` up to host `parent_of[root]` via `..`!
                        let (p_res, _) = sys_openat(fs, root.fd.ino, RawName::DotDot, dir_flags(), 0);
                        let p_fd = p_res?;
                        dir_stack.set(0, ContainedDir { root_id: root.root_id, fd: p_fd });
                        continue;
                    }
                    #[cfg(not(mutant_allow_dotdot_escape))]
                    {
                        return Err(Errno::EAcces);
                    }
                }
                let _ = dir_stack.pop();
                continue;
            }
            RawName::TrailingSlash(_) | RawName::EmptyOrInvalid => {
                return Err(Errno::EAcces);
            }
            RawName::Clean(clean_id) => {
                let cur_idx = dir_stack.len() - 1;
                let current = dir_stack[cur_idx];
                proof {
                    assert(dir_contained(fs@, dir_stack@[cur_idx as int]));
                }
                let link_opt = sys_readlinkat(fs, current.fd.ino, RawName::Clean(clean_id))?;
                match link_opt {
                    Some(target) => {
                        if hops >= MAX_CONTAINED_SYMLINK_HOPS {
                            return Err(Errno::ELoop);
                        }
                        hops += 1;
                        if target.is_absolute {
                            if !target.under_root_prefix {
                                return Err(Errno::EAcces);
                            }
                            dir_stack.truncate(1);
                        }
                        // Validate symlink target components (`Clean`, `Dot`, `DotDot` only).
                        let mut p_idx: usize = 0;
                        while p_idx < target.segments.len()
                            invariant p_idx <= target.segments.len(),
                            decreases target.segments.len() - p_idx,
                        {
                            match target.segments[p_idx] {
                                RawName::Clean(_) | RawName::Dot | RawName::DotDot => {}
                                _ => return Err(Errno::EAcces),
                            }
                            p_idx += 1;
                        }
                        // If symlink target carried a trailing slash, append `Dot` so the target
                        // MUST descend as a directory (`descend`) rather than resolving as a regular file!
                        if target.has_trailing_slash {
                            pending.push(RawName::Dot);
                        }
                        push_reversed_segments(&mut pending, &target.segments);
                        continue;
                    }
                    None => {
                        if pending.len() == 0 {
                            // Final component: verify child exists without following links (`child_exists_no_follow`).
                            let exists = entry_kind_no_follow(fs, &current, RawName::Clean(clean_id))?;
                            if exists.is_none() {
                                return Err(Errno::ENoEnt);
                            }
                            return Ok((current, Some(RawName::Clean(clean_id))));
                        }
                        let child_dir = descend(fs, &current, RawName::Clean(clean_id))?;
                        dir_stack.push(child_dir);
                    }
                }
            }
        }
    }

    let final_idx = dir_stack.len() - 1;
    let final_dir = dir_stack[final_idx];
    proof {
        assert(dir_contained(fs@, dir_stack@[final_idx as int]));
    }
    Ok((final_dir, None))
}

/// Models `ContainedDir::open_resolved_regular_file` (`03-virtiofs-contained-dir.patch` lines 989-1000):
/// Resolves intra-root symlinks (`<= 40` hops) via `resolve_in_root` and opens the final regular file
/// via `open_direct_regular_file` (`O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC`), even if an `adversarial_step`
/// fires between resolution and the final `openat`!
pub fn open_resolved_regular_file(
    fs_resolve: Ghost<FsState>,
    fs_open: Ghost<FsState>,
    root: &ContainedDir,
    rel_components: &Vec<RawName>,
    has_trailing_slash: bool,
    writable: bool,
    o_trunc: bool,
) -> (res: Result<ContainedFile, Errno>)
    requires
        fs_well_formed(fs_resolve@),
        dir_contained(fs_resolve@, *root),
        adversarial_step(fs_resolve@, fs_open@),
    ensures
        match res {
            Ok(file) => file_contained_regular(fs_open@, file) && !has_trailing_slash,
            Err(_) => true,
        },
{
    #[cfg(not(mutant_allow_trailing_slash_file))]
    {
        if has_trailing_slash {
            return Err(Errno::EIsDir);
        }
    }
    let (parent_dir, maybe_leaf) = resolve_in_root(fs_resolve, root, rel_components)?;
    match maybe_leaf {
        Some(leaf) => open_direct_regular_file(fs_open, &parent_dir, leaf, writable, o_trunc),
        None => Err(Errno::EAcces),
    }
}

} // verus!
