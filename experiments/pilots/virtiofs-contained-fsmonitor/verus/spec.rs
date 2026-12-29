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

//! Human-Audited Specifications & Mathematical Models for Pilot C-08.
//!
//! ZERO `external_body`, ZERO `assume`, ZERO `admit`, ZERO `unsafe` in this file.
//! Defines:
//!   1. POSIX inode graph (`FsState`), component classes (`RawName`), and `*at` postconditions;
//!   2. Capability confinement predicates (`dir_contained`, `file_contained_regular`,
//!      `private_file_contained`, `outside_fs_unchanged`, `adversarial_step`);
//!   3. `FsMonitor` snapshot & `CORE` eventual-reconciliation specifications (`SnapshotEntry`,
//!      `QueuedEvent`, `spec_expected_event`, `spec_unbounded_reconciliation`).

use vstd::prelude::*;

verus! {

pub const MAX_CONTAINED_SYMLINK_HOPS: usize = 40;
pub const POLL_INTERVAL_MIN_MS: u64 = 500;
pub const POLL_INTERVAL_MAX_MS: u64 = 10_000;
pub const POLL_SCAN_DUTY_CYCLE: u64 = 10;
pub const MAX_ENV_BYTES: u64 = 1024 * 1024;

// ============================================================================
// 1. POSIX Filesystem Graph & Component Semantics
// ============================================================================

/// Untrusted path segment spellings at the POSIX syscall boundary.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum RawName {
    /// Clean single filename segment (no `/`, no `\0`, not empty, not `.` or `..`).
    Clean(u64),
    /// `.` current directory segment.
    Dot,
    /// `..` parent directory segment (steps to `fs.parent_of[dir_ino]` in POSIX!).
    DotDot,
    /// Segment ending with `/` (e.g. `"link/"`): POSIX resolves `"link"` as a directory
    /// and applies `O_NOFOLLOW` to the implicit trailing `.`, bypassing `O_NOFOLLOW` on `"link"`!
    TrailingSlash(u64),
    /// Empty string `""`, embedded `'/'`, or NUL byte `'\0'`.
    EmptyOrInvalid,
}

pub struct SpecSymlinkTarget {
    pub is_absolute: bool,
    /// For absolute symlink targets: whether `target.strip_prefix(&root.path)` succeeds
    /// at a component boundary (e.g. `/share/b/f` under `/share`, NOT `/share_evil/f`).
    pub under_root_prefix: bool,
    pub has_trailing_slash: bool,
    pub segments: Seq<RawName>,
}

pub struct ExecSymlinkTarget {
    pub is_absolute: bool,
    pub under_root_prefix: bool,
    pub has_trailing_slash: bool,
    pub segments: Vec<RawName>,
}

impl ExecSymlinkTarget {
    pub open spec fn view(&self) -> SpecSymlinkTarget {
        SpecSymlinkTarget {
            is_absolute: self.is_absolute,
            under_root_prefix: self.under_root_prefix,
            has_trailing_slash: self.has_trailing_slash,
            segments: self.segments@,
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum EntryType {
    Dir { uid: u32, mode: u32 },
    RegularFile { uid: u32, mode: u32, nlink: u64 },
    Symlink { link_id: u64, kernel_target_ino: u64 },
    Special,
}

pub open spec fn is_clean_name(n: RawName) -> bool {
    match n {
        RawName::Clean(_) => true,
        _ => false,
    }
}

pub open spec fn is_dir_entry(e: EntryType) -> bool {
    match e {
        EntryType::Dir { .. } => true,
        _ => false,
    }
}

pub open spec fn is_regular_entry(e: EntryType) -> bool {
    match e {
        EntryType::RegularFile { .. } => true,
        _ => false,
    }
}

pub open spec fn is_symlink_entry(e: EntryType) -> bool {
    match e {
        EntryType::Symlink { .. } => true,
        _ => false,
    }
}

pub struct FsState {
    pub root_id: u64,
    pub root_ino: u64,
    pub host_uid: u32,
    pub in_subtree: Set<u64>,
    pub parent_of: Map<u64, u64>,
    pub kind: Map<u64, EntryType>,
    pub children: Map<(u64, u64), u64>,
    pub symlinks: Map<u64, SpecSymlinkTarget>,
}

/// Well-formedness of a containment subtree inside a larger host POSIX filesystem:
/// - `root_ino` is a `Dir` inside `in_subtree`, whose `..` parent lies OUTSIDE `in_subtree`.
/// - Non-symlink children of any `in_subtree` directory remain inside `in_subtree`.
/// - Symlink children of an `in_subtree` directory reside in `in_subtree` as link inodes,
///   while their `kernel_target_ino` may point ANYWHERE on the host (e.g. `/etc/shadow`).
pub open spec fn fs_well_formed(fs: FsState) -> bool {
    &&& fs.in_subtree.contains(fs.root_ino)
    &&& fs.kind.dom().contains(fs.root_ino)
    &&& is_dir_entry(fs.kind[fs.root_ino])
    &&& fs.parent_of.dom().contains(fs.root_ino)
    &&& !fs.in_subtree.contains(fs.parent_of[fs.root_ino])
    &&& fs.kind.dom().contains(fs.parent_of[fs.root_ino])
    &&& is_dir_entry(fs.kind[fs.parent_of[fs.root_ino]])
    &&& forall|d: u64, name: u64|
        fs.in_subtree.contains(d) && fs.children.dom().contains((d, name)) ==> {
            let c = #[trigger] fs.children[(d, name)];
            &&& fs.kind.dom().contains(c)
            &&& fs.in_subtree.contains(c)
            &&& match fs.kind[c] {
                EntryType::Symlink { link_id, .. } => fs.symlinks.dom().contains(link_id),
                _ => true,
            }
        }
}

/// Frame invariant: every existing host inode outside `fs0.in_subtree` stays outside `fs1.in_subtree`,
/// and every inode/directory entry outside `fs1.in_subtree` retains its exact `fs0` state.
pub open spec fn outside_fs_unchanged(fs0: FsState, fs1: FsState) -> bool {
    &&& fs1.root_id == fs0.root_id
    &&& fs1.root_ino == fs0.root_ino
    &&& fs1.host_uid == fs0.host_uid
    &&& (forall|ino: u64| #[trigger] fs0.in_subtree.contains(ino) ==> fs1.in_subtree.contains(ino))
    &&& (forall|ino: u64| #[trigger] fs0.kind.dom().contains(ino) && !fs0.in_subtree.contains(ino)
        ==> !fs1.in_subtree.contains(ino))
    &&& (forall|ino: u64| !(#[trigger] fs1.in_subtree.contains(ino)) ==> (
        !fs0.in_subtree.contains(ino)
        && fs1.kind.dom().contains(ino) == fs0.kind.dom().contains(ino)
        && (fs0.kind.dom().contains(ino) ==> fs1.kind[ino] == fs0.kind[ino])
    ))
    &&& (forall|d: u64, name: u64|
        #![trigger fs1.children.dom().contains((d, name))]
        #![trigger fs0.children.dom().contains((d, name))]
        !fs1.in_subtree.contains(d) ==> (
            fs1.children.dom().contains((d, name)) == fs0.children.dom().contains((d, name))
            && (fs0.children.dom().contains((d, name)) ==> fs1.children[(d, name)] == fs0.children[(d, name)])
        ))
}

/// Concurrent adversarial mutation between host syscalls (guest / concurrent writer):
/// Arbitrary renames, unlinks, symlink plantings, or FIFO creations may occur inside the share,
/// while open directory/regular-file inodes remain pinned to their kernel inode identity/kind.
pub open spec fn adversarial_step(fs0: FsState, fs1: FsState) -> bool {
    &&& fs_well_formed(fs1)
    &&& fs1.root_id == fs0.root_id
    &&& fs1.root_ino == fs0.root_ino
    &&& fs1.host_uid == fs0.host_uid
    &&& forall|ino: u64| #[trigger] fs0.in_subtree.contains(ino) ==> fs1.in_subtree.contains(ino)
    &&& forall|ino: u64| fs0.in_subtree.contains(ino) && #[trigger] fs0.kind.dom().contains(ino)
        && is_dir_entry(fs0.kind[ino])
        ==> fs1.kind.dom().contains(ino) && is_dir_entry(fs1.kind[ino])
    &&& forall|ino: u64| fs0.in_subtree.contains(ino) && #[trigger] fs0.kind.dom().contains(ino)
        && is_regular_entry(fs0.kind[ino])
        ==> fs1.kind.dom().contains(ino) && is_regular_entry(fs1.kind[ino])
}

/// Preservation of already-open FDs across a host-initiated namespace syscall (`mkdirat`, `unlinkat`, `renameat`, `linkat`).
pub open spec fn open_fds_preserved(fs0: FsState, fs1: FsState) -> bool {
    &&& forall|ino: u64| #[trigger] fs0.in_subtree.contains(ino) ==> fs1.in_subtree.contains(ino)
    &&& forall|ino: u64| fs0.in_subtree.contains(ino) && #[trigger] fs0.kind.dom().contains(ino)
        && is_dir_entry(fs0.kind[ino])
        ==> fs1.kind.dom().contains(ino) && is_dir_entry(fs1.kind[ino])
    &&& forall|ino: u64| fs0.in_subtree.contains(ino) && #[trigger] fs0.kind.dom().contains(ino)
        && is_regular_entry(fs0.kind[ino])
        ==> fs1.kind.dom().contains(ino) && is_regular_entry(fs1.kind[ino])
}

// ============================================================================
// 2. Syscall Types & Trusted POSIX Postconditions
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct OpenFlags {
    pub o_directory: bool,
    pub o_nofollow: bool,
    pub o_nonblock: bool,
    pub o_cloexec: bool,
    pub o_creat: bool,
    pub o_excl: bool,
    pub writable: bool,
    pub o_trunc: bool,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct RawFd {
    pub ino: u64,
    pub nonblock_opened: bool,
    pub cloexec: bool,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Errno {
    ELoop,
    ENotDir,
    EIsDir,
    ENoEnt,
    EExist,
    EInval,
    EAcces,
    ERofs,
    EXdev,
    EIo,
}

pub open spec fn spec_openat_post(
    fs: FsState,
    dir_ino: u64,
    name: RawName,
    flags: OpenFlags,
    mode: u32,
    res: Result<RawFd, Errno>,
    fs_out: FsState,
) -> bool {
    match res {
        Err(_) => fs_out == fs,
        Ok(fd) => {
            &&& fd.nonblock_opened == flags.o_nonblock
            &&& fd.cloexec == flags.o_cloexec
            &&& match name {
                RawName::EmptyOrInvalid => false,
                RawName::Dot => !flags.o_creat && fd.ino == dir_ino && fs_out == fs,
                RawName::DotDot =>
                    !flags.o_creat && fs.parent_of.dom().contains(dir_ino)
                    && fd.ino == fs.parent_of[dir_ino] && fs_out == fs,
                RawName::TrailingSlash(id) => {
                    // POSIX.1-2008 §4.12: trailing slash resolves `id` as a directory (`id/.`),
                    // so `O_NOFOLLOW` does NOT block a symlink at `id`!
                    &&& !flags.o_creat
                    &&& fs_out == fs
                    &&& fs.children.dom().contains((dir_ino, id))
                    &&& match fs.kind[fs.children[(dir_ino, id)]] {
                        EntryType::Dir { .. } => fd.ino == fs.children[(dir_ino, id)],
                        EntryType::Symlink { kernel_target_ino, .. } =>
                            fs.kind.dom().contains(kernel_target_ino)
                            && is_dir_entry(fs.kind[kernel_target_ino])
                            && fd.ino == kernel_target_ino,
                        _ => false,
                    }
                }
                RawName::Clean(id) => {
                    if fs.children.dom().contains((dir_ino, id)) {
                        let c = fs.children[(dir_ino, id)];
                        &&& !(flags.o_creat && flags.o_excl)
                        &&& fs_out == fs
                        &&& match fs.kind[c] {
                            EntryType::Symlink { kernel_target_ino, .. } =>
                                !flags.o_nofollow
                                && fs.kind.dom().contains(kernel_target_ino)
                                && (!flags.o_directory || is_dir_entry(fs.kind[kernel_target_ino]))
                                && fd.ino == kernel_target_ino,
                            EntryType::Dir { .. } => !flags.o_creat && !flags.writable && fd.ino == c,
                            EntryType::RegularFile { .. } => !flags.o_directory && fd.ino == c,
                            EntryType::Special => !flags.o_directory && flags.o_nonblock && fd.ino == c,
                        }
                    } else {
                        // Newly created regular file (`O_CREAT` on absent name):
                        &&& flags.o_creat
                        &&& !flags.o_directory
                        &&& !fs.kind.dom().contains(fd.ino)
                        &&& fs_well_formed(fs_out)
                        &&& outside_fs_unchanged(fs, fs_out)
                        &&& open_fds_preserved(fs, fs_out)
                        &&& fs_out.in_subtree.contains(fd.ino)
                        &&& fs_out.kind.dom().contains(fd.ino)
                        &&& fs_out.kind[fd.ino] == EntryType::RegularFile {
                            uid: fs.host_uid,
                            mode: mode & 0o777,
                            nlink: 1,
                        }
                        &&& fs_out.children.dom().contains((dir_ino, id))
                        &&& fs_out.children[(dir_ino, id)] == fd.ino
                    }
                }
            }
        }
    }
}

pub open spec fn spec_fstatat_nofollow_post(
    fs: FsState,
    dir_ino: u64,
    name: RawName,
    res: Result<EntryType, Errno>,
) -> bool {
    match name {
        RawName::Clean(id) => match res {
            Ok(k) => fs.children.dom().contains((dir_ino, id)) && k == fs.kind[fs.children[(dir_ino, id)]],
            Err(Errno::ENoEnt) => !fs.children.dom().contains((dir_ino, id)),
            Err(_) => true,
        },
        _ => res.is_err(),
    }
}

pub open spec fn spec_readlinkat_post(
    fs: FsState,
    dir_ino: u64,
    name: RawName,
    res: Result<Option<ExecSymlinkTarget>, Errno>,
) -> bool {
    match name {
        RawName::Clean(id) => match res {
            Ok(Some(t)) =>
                fs.children.dom().contains((dir_ino, id))
                && match fs.kind[fs.children[(dir_ino, id)]] {
                    EntryType::Symlink { link_id, .. } =>
                        fs.symlinks.dom().contains(link_id) && t@ == fs.symlinks[link_id],
                    _ => false,
                },
            Ok(None) =>
                fs.children.dom().contains((dir_ino, id))
                && !is_symlink_entry(fs.kind[fs.children[(dir_ino, id)]]),
            Err(_) => true,
        },
        _ => res.is_err(),
    }
}

pub open spec fn spec_mkdirat_post(
    fs: FsState,
    dir_ino: u64,
    name: RawName,
    mode: u32,
    res: Result<(), Errno>,
    fs_out: FsState,
) -> bool {
    match name {
        RawName::Clean(id) => match res {
            Ok(()) => {
                &&& !fs.children.dom().contains((dir_ino, id))
                &&& fs_well_formed(fs_out)
                &&& outside_fs_unchanged(fs, fs_out)
                &&& open_fds_preserved(fs, fs_out)
                &&& fs_out.children.dom().contains((dir_ino, id))
                &&& {
                    let new_ino = fs_out.children[(dir_ino, id)];
                    &&& fs_out.in_subtree.contains(new_ino)
                    &&& fs_out.kind.dom().contains(new_ino)
                    &&& fs_out.kind[new_ino] == EntryType::Dir { uid: fs.host_uid, mode: mode & 0o777 }
                }
            }
            Err(Errno::EExist) => fs.children.dom().contains((dir_ino, id)) && fs_out == fs,
            Err(_) => fs_out == fs,
        },
        _ => res.is_err() && fs_out == fs,
    }
}

pub open spec fn spec_unlinkat_post(
    fs: FsState,
    dir_ino: u64,
    name: RawName,
    remove_dir: bool,
    res: Result<(), Errno>,
    fs_out: FsState,
) -> bool {
    match name {
        RawName::Clean(id) => match res {
            Ok(()) => {
                &&& fs.children.dom().contains((dir_ino, id))
                &&& {
                    let c = fs.children[(dir_ino, id)];
                    if remove_dir { is_dir_entry(fs.kind[c]) } else { !is_dir_entry(fs.kind[c]) }
                }
                &&& fs_well_formed(fs_out)
                &&& outside_fs_unchanged(fs, fs_out)
                &&& open_fds_preserved(fs, fs_out)
                &&& !fs_out.children.dom().contains((dir_ino, id))
            }
            Err(_) => fs_out == fs,
        },
        _ => res.is_err() && fs_out == fs,
    }
}

pub open spec fn spec_renameat_post(
    fs: FsState,
    from_dir_ino: u64,
    from_name: RawName,
    to_dir_ino: u64,
    to_name: RawName,
    res: Result<(), Errno>,
    fs_out: FsState,
) -> bool {
    match (from_name, to_name) {
        (RawName::Clean(from_id), RawName::Clean(to_id)) => match res {
            Ok(()) => {
                &&& fs.children.dom().contains((from_dir_ino, from_id))
                &&& open_fds_preserved(fs, fs_out)
                &&& fs_out.root_id == fs.root_id
                &&& fs_out.root_ino == fs.root_ino
                &&& fs_out.host_uid == fs.host_uid
                &&& fs_out.in_subtree == fs.in_subtree
                &&& fs_out.kind == fs.kind
                &&& fs_out.symlinks == fs.symlinks
                &&& fs_out.parent_of == fs.parent_of
                &&& fs_out.children == fs.children
                    .remove((from_dir_ino, from_id))
                    .insert((to_dir_ino, to_id), fs.children[(from_dir_ino, from_id)])
            }
            Err(_) => fs_out == fs,
        },
        _ => res.is_err() && fs_out == fs,
    }
}

pub open spec fn spec_linkat_nofollow_post(
    fs: FsState,
    from_dir_ino: u64,
    from_name: RawName,
    to_dir_ino: u64,
    to_name: RawName,
    res: Result<(), Errno>,
    fs_out: FsState,
) -> bool {
    match (from_name, to_name) {
        (RawName::Clean(from_id), RawName::Clean(to_id)) => match res {
            Ok(()) => {
                let c = fs.children[(from_dir_ino, from_id)];
                &&& fs.children.dom().contains((from_dir_ino, from_id))
                &&& !fs.children.dom().contains((to_dir_ino, to_id))
                &&& !is_dir_entry(fs.kind[c])
                &&& open_fds_preserved(fs, fs_out)
                &&& fs_out.root_id == fs.root_id
                &&& fs_out.root_ino == fs.root_ino
                &&& fs_out.host_uid == fs.host_uid
                &&& fs_out.in_subtree == fs.in_subtree
                &&& fs_out.symlinks == fs.symlinks
                &&& fs_out.parent_of == fs.parent_of
                &&& fs_out.children == fs.children.insert((to_dir_ino, to_id), c)
                &&& fs_out.kind.dom() == fs.kind.dom()
                &&& forall|ino: u64| #[trigger] fs.kind.dom().contains(ino) ==> (
                    if ino == c {
                        match fs.kind[c] {
                            EntryType::RegularFile { uid, mode, nlink } =>
                                fs_out.kind[c] == EntryType::RegularFile { uid, mode, nlink: saturating_inc_spec(nlink) },
                            other => fs_out.kind[c] == other,
                        }
                    } else {
                        fs_out.kind[ino] == fs.kind[ino]
                    }
                )
            }
            Err(_) => fs_out == fs,
        },
        _ => res.is_err() && fs_out == fs,
    }
}

pub open spec fn saturating_inc_spec(x: u64) -> u64 {
    if x < u64::MAX { (x + 1) as u64 } else { u64::MAX }
}

// ============================================================================
// 3. Top-Level Capability Safety Contracts (Slices 8A & 8B)
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ContainedDir {
    pub root_id: u64,
    pub fd: RawFd,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ContainedFile {
    pub root_id: u64,
    pub fd: RawFd,
}

pub open spec fn dir_contained(fs: FsState, dir: ContainedDir) -> bool {
    &&& dir.root_id == fs.root_id
    &&& fs.in_subtree.contains(dir.fd.ino)
    &&& fs.kind.dom().contains(dir.fd.ino)
    &&& is_dir_entry(fs.kind[dir.fd.ino])
}

pub open spec fn file_contained_regular(fs: FsState, file: ContainedFile) -> bool {
    &&& file.root_id == fs.root_id
    &&& fs.in_subtree.contains(file.fd.ino)
    &&& fs.kind.dom().contains(file.fd.ino)
    &&& is_regular_entry(fs.kind[file.fd.ino])
    &&& file.fd.nonblock_opened
    &&& file.fd.cloexec
}

pub open spec fn private_file_contained(fs: FsState, file: ContainedFile) -> bool {
    &&& file_contained_regular(fs, file)
    &&& fs.kind[file.fd.ino] == EntryType::RegularFile {
        uid: fs.host_uid,
        mode: 0o600,
        nlink: 1,
    }
}

// ============================================================================
// 4. Top-Level `FsMonitor` `CORE` Liveness & Integrity Contracts (Slice 8C)
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum FileKind {
    File,
    Dir,
    Symlink,
    Other,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum FileAction {
    Created,
    Modified,
    Deleted,
    Overflow,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct SnapshotEntry {
    pub kind: FileKind,
    pub len: u64,
    pub modified_secs: u64,
    pub modified_nanos: u32,
    pub changed_secs: i64,
    pub changed_nanos: i64,
    pub ino: u64,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct QueuedEvent {
    pub path: u64,
    pub action: FileAction,
    pub kind: FileKind,
    pub size: Option<u64>,
}

pub open spec fn spec_entry_size(e: SnapshotEntry) -> Option<u64> {
    match e.kind {
        FileKind::File | FileKind::Other => Some(e.len),
        FileKind::Dir | FileKind::Symlink => None,
    }
}

pub open spec fn spec_snapshot_eq(a: SnapshotEntry, b: SnapshotEntry) -> bool {
    a.kind == b.kind
        && a.len == b.len
        && a.modified_secs == b.modified_secs
        && a.modified_nanos == b.modified_nanos
        && a.changed_secs == b.changed_secs
        && a.changed_nanos == b.changed_nanos
        && a.ino == b.ino
}

pub open spec fn spec_expected_event(
    prev: Option<SnapshotEntry>,
    curr: Option<SnapshotEntry>,
    path: u64,
) -> Option<QueuedEvent> {
    match (prev, curr) {
        (None, Some(e)) => Some(QueuedEvent {
            path,
            action: FileAction::Created,
            kind: e.kind,
            size: spec_entry_size(e),
        }),
        (Some(e), None) => Some(QueuedEvent {
            path,
            action: FileAction::Deleted,
            kind: e.kind,
            size: None,
        }),
        (Some(before), Some(after)) => {
            if !spec_snapshot_eq(before, after) {
                Some(QueuedEvent {
                    path,
                    action: FileAction::Modified,
                    kind: after.kind,
                    size: spec_entry_size(after),
                })
            } else {
                None
            }
        }
        (None, None) => None,
    }
}

pub open spec fn strictly_sorted(paths: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < paths.len() ==> paths[i] < paths[j]
}

/// Exact unbounded reconciliation stream over `paths[0..upto]` (`fs_monitor.rs:178-212`).
pub open spec fn spec_reconciliation_prefix(
    paths: Seq<u64>,
    prev: Seq<Option<SnapshotEntry>>,
    curr: Seq<Option<SnapshotEntry>>,
    upto: int,
) -> Seq<QueuedEvent>
    decreases upto,
{
    if upto <= 0 {
        Seq::empty()
    } else {
        let prefix = spec_reconciliation_prefix(paths, prev, curr, upto - 1);
        match spec_expected_event(prev[upto - 1], curr[upto - 1], paths[upto - 1]) {
            Some(ev) => prefix.push(ev),
            None => prefix,
        }
    }
}

/// Number of remaining paths in `0..upto` where recorded baseline differs from quiescent disk.
pub open spec fn spec_diff_count(
    prev: Seq<Option<SnapshotEntry>>,
    curr: Seq<Option<SnapshotEntry>>,
    upto: int,
) -> nat
    decreases upto,
{
    if upto <= 0 {
        0
    } else {
        let rest = spec_diff_count(prev, curr, upto - 1);
        match (prev[upto - 1], curr[upto - 1]) {
            (None, None) => rest,
            (Some(a), Some(b)) => if spec_snapshot_eq(a, b) { rest } else { rest + 1 },
            _ => rest + 1,
        }
    }
}

// ============================================================================
// 5. Top-Level VirtioFS `FUSE_STATFS` Non-Interference Contract (Slice 8D)
// ============================================================================

/// Virtual block and fragment size reported by `FUSE_STATFS` (4 KiB).
pub const VIRTUAL_STATFS_BLOCK_SIZE: u32 = 4096;
/// Virtual maximum filename length reported by `FUSE_STATFS` (POSIX `NAME_MAX`).
pub const VIRTUAL_STATFS_NAME_MAX: u32 = 255;
/// Default per-share virtual block capacity (64 GiB in 4 KiB blocks).
pub const DEFAULT_VIRTUAL_STATFS_BLOCKS: u64 = 16_777_216;
/// Default per-share virtual inode capacity (matches VirtioFS checkpoint limit).
pub const DEFAULT_VIRTUAL_STATFS_FILES: u64 = 1_048_576;

/// Abstract host filesystem `libc::statvfs` counters on a shared host volume.
///
/// Any co-resident VM writing files or creating/unlinking inodes on the same host
/// volume mutates `f_bfree`, `f_bavail`, and `f_ffree` here.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct HostStatvfs {
    pub f_blocks: u64,
    pub f_bfree: u64,
    pub f_bavail: u64,
    pub f_files: u64,
    pub f_ffree: u64,
    pub f_bsize: u32,
    pub f_frsize: u32,
    pub f_namemax: u32,
}

/// Per-VM VirtioFS share capacity and accounting state (`VirtualStatfs` + `read_only`).
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct VmStatfsState {
    pub read_only: bool,
    pub blocks: u64,
    pub used_blocks: u64,
    pub files: u64,
    pub used_files: u64,
}

/// Wire-level `FuseKStatfs` reply returned to the guest kernel by `FUSE_STATFS`.
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct FuseKStatfsModel {
    pub blocks: u64,
    pub bfree: u64,
    pub bavail: u64,
    pub files: u64,
    pub ffree: u64,
    pub bsize: u32,
    pub namelen: u32,
    pub frsize: u32,
    pub padding: u32,
}

/// Human-audited POSIX validity & bounds invariant for any `FUSE_STATFS` response.
pub open spec fn spec_kstatfs_valid(out: FuseKStatfsModel, read_only: bool) -> bool {
    &&& out.blocks > 0
    &&& out.files > 0
    &&& out.bavail <= out.bfree
    &&& out.bfree <= out.blocks
    &&& out.ffree <= out.files
    &&& out.bsize == VIRTUAL_STATFS_BLOCK_SIZE
    &&& out.frsize == VIRTUAL_STATFS_BLOCK_SIZE
    &&& out.namelen == VIRTUAL_STATFS_NAME_MAX
    &&& out.padding == 0
    &&& (read_only ==> (out.bfree == 0 && out.bavail == 0 && out.ffree == 0))
}

/// Unpatched `FuseProcessor::do_statfs` (`ops_meta.rs` on `upstream-main`):
/// forwards raw host `libc::statvfs` counters directly into the guest reply.
pub open spec fn spec_legacy_do_statfs(host: HostStatvfs) -> FuseKStatfsModel {
    FuseKStatfsModel {
        blocks: host.f_blocks,
        bfree: host.f_bfree,
        bavail: host.f_bavail,
        files: host.f_files,
        ffree: host.f_ffree,
        bsize: host.f_bsize,
        namelen: host.f_namemax,
        frsize: host.f_frsize,
        padding: 0,
    }
}

/// Patched `VirtualStatfs::to_kstatfs` (`ops_meta.rs`):
/// derives every `FuseKStatfs` field strictly from per-VM bounded state.
pub open spec fn spec_virtual_do_statfs(vm: VmStatfsState) -> FuseKStatfsModel {
    let blocks: u64 = if vm.blocks > 0 { vm.blocks } else { 1 };
    let files: u64 = if vm.files > 0 { vm.files } else { 1 };
    let free_blocks: u64 = if vm.read_only {
        0
    } else if vm.used_blocks <= blocks {
        (blocks - vm.used_blocks) as u64
    } else {
        0
    };
    let free_files: u64 = if vm.read_only {
        0
    } else if vm.used_files <= files {
        (files - vm.used_files) as u64
    } else {
        0
    };
    FuseKStatfsModel {
        blocks,
        bfree: free_blocks,
        bavail: free_blocks,
        files,
        ffree: free_files,
        bsize: VIRTUAL_STATFS_BLOCK_SIZE,
        namelen: VIRTUAL_STATFS_NAME_MAX,
        frsize: VIRTUAL_STATFS_BLOCK_SIZE,
        padding: 0,
    }
}

/// Human-audited top-level cross-VM `FUSE_STATFS` non-interference contract
/// (`Spec_VirtioFsStatfsNonInterference`):
///
/// For any two arbitrary host `statvfs` states `host_a` and `host_b` (differing
/// arbitrarily in host free blocks, available blocks, total blocks, free inodes,
/// total inodes, or geometry due to sibling VMs or host activity) and any per-VM
/// share state `vm`, a conformant `do_statfs` implementation returns identical
/// `FuseKStatfsModel` values satisfying `spec_kstatfs_valid`.
#[allow(non_snake_case)]
pub open spec fn Spec_VirtioFsStatfsNonInterference(
    host_a: HostStatvfs,
    host_b: HostStatvfs,
    vm: VmStatfsState,
    out_a: FuseKStatfsModel,
    out_b: FuseKStatfsModel,
) -> bool {
    &&& out_a == out_b
    &&& spec_kstatfs_valid(out_a, vm.read_only)
    &&& spec_kstatfs_valid(out_b, vm.read_only)
}

} // verus!
