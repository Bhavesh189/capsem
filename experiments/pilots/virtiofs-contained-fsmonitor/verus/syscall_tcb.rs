// Copyright 2026 Google LLC
// SPDX-License-Identifier: Apache-2.0
//! Audited Trusted POSIX `*at` Syscall Boundary (`<= 80` LoC).
//! Every `#[verifier::external_body]` in Pilot C-08 is isolated in this single file.
use vstd::prelude::*;
use crate::spec::*;

verus! {

#[verifier::external_body]
pub fn sys_openat(
    fs: Ghost<FsState>, dir_ino: u64, name: RawName, flags: OpenFlags, mode: u32,
) -> (res: (Result<RawFd, Errno>, Ghost<FsState>))
    requires fs_well_formed(fs@), fs@.in_subtree.contains(dir_ino), is_dir_entry(fs@.kind[dir_ino]),
    ensures spec_openat_post(fs@, dir_ino, name, flags, mode, res.0, res.1@),
{ unimplemented!() }

#[verifier::external_body]
pub fn sys_fstat(fs: Ghost<FsState>, fd: &RawFd) -> (kind: EntryType)
    requires fs@.kind.dom().contains(fd.ino),
    ensures kind == fs@.kind[fd.ino],
{ unimplemented!() }

#[verifier::external_body]
pub fn sys_fstatat_nofollow(
    fs: Ghost<FsState>, dir_ino: u64, name: RawName,
) -> (res: Result<EntryType, Errno>)
    requires fs_well_formed(fs@), fs@.in_subtree.contains(dir_ino), is_dir_entry(fs@.kind[dir_ino]),
    ensures spec_fstatat_nofollow_post(fs@, dir_ino, name, res),
{ unimplemented!() }

#[verifier::external_body]
pub fn sys_readlinkat(
    fs: Ghost<FsState>, dir_ino: u64, name: RawName,
) -> (res: Result<Option<ExecSymlinkTarget>, Errno>)
    requires fs_well_formed(fs@), fs@.in_subtree.contains(dir_ino), is_dir_entry(fs@.kind[dir_ino]),
    ensures spec_readlinkat_post(fs@, dir_ino, name, res),
{ unimplemented!() }

#[verifier::external_body]
pub fn sys_mkdirat(
    fs: Ghost<FsState>, dir_ino: u64, name: RawName, mode: u32,
) -> (res: (Result<(), Errno>, Ghost<FsState>))
    requires fs_well_formed(fs@), fs@.in_subtree.contains(dir_ino), is_dir_entry(fs@.kind[dir_ino]),
    ensures spec_mkdirat_post(fs@, dir_ino, name, mode, res.0, res.1@),
{ unimplemented!() }

#[verifier::external_body]
pub fn sys_unlinkat(
    fs: Ghost<FsState>, dir_ino: u64, name: RawName, remove_dir: bool,
) -> (res: (Result<(), Errno>, Ghost<FsState>))
    requires fs_well_formed(fs@), fs@.in_subtree.contains(dir_ino), is_dir_entry(fs@.kind[dir_ino]),
    ensures spec_unlinkat_post(fs@, dir_ino, name, remove_dir, res.0, res.1@),
{ unimplemented!() }

#[verifier::external_body]
pub fn sys_renameat(
    fs: Ghost<FsState>, from_dir_ino: u64, from_name: RawName, to_dir_ino: u64, to_name: RawName,
) -> (res: (Result<(), Errno>, Ghost<FsState>))
    requires
        fs_well_formed(fs@),
        fs@.kind.dom().contains(from_dir_ino), is_dir_entry(fs@.kind[from_dir_ino]),
        fs@.kind.dom().contains(to_dir_ino), is_dir_entry(fs@.kind[to_dir_ino]),
    ensures spec_renameat_post(fs@, from_dir_ino, from_name, to_dir_ino, to_name, res.0, res.1@),
{ unimplemented!() }

#[verifier::external_body]
pub fn sys_linkat_nofollow(
    fs: Ghost<FsState>, from_dir_ino: u64, from_name: RawName, to_dir_ino: u64, to_name: RawName,
) -> (res: (Result<(), Errno>, Ghost<FsState>))
    requires
        fs_well_formed(fs@),
        fs@.kind.dom().contains(from_dir_ino), is_dir_entry(fs@.kind[from_dir_ino]),
        fs@.kind.dom().contains(to_dir_ino), is_dir_entry(fs@.kind[to_dir_ino]),
    ensures spec_linkat_nofollow_post(fs@, from_dir_ino, from_name, to_dir_ino, to_name, res.0, res.1@),
{ unimplemented!() }

} // verus!
