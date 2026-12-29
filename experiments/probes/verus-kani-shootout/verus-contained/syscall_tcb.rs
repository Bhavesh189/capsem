// Copyright 2026 Google LLC
// SPDX-License-Identifier: Apache-2.0
//! Audited Trusted POSIX Syscall & Filesystem Boundary (`<= 80` LoC).
use vstd::prelude::*;

verus! {
pub const COMP_DOT: u64 = 0;
pub const COMP_DOTDOT: u64 = 1;
pub const COMP_SLASH: u64 = 2;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum EntryType { Dir, RegularFile, Symlink { target: u64 }, Special }

pub struct FsState {
    pub root_ino: u64,
    pub in_subtree: Set<u64>,
    pub kind: Map<u64, EntryType>,
    pub children: Map<(u64, u64), u64>,
}

/// Non-symlink entries under `in_subtree` stay in `in_subtree`; symlinks may point outside.
pub open spec fn fs_well_formed(fs: FsState) -> bool {
    &&& fs.in_subtree.contains(fs.root_ino)
    &&& fs.kind.dom().contains(fs.root_ino)
    &&& fs.kind[fs.root_ino] == EntryType::Dir
    &&& forall|d: u64, name: u64|
        fs.in_subtree.contains(d) && fs.children.dom().contains((d, name)) ==> {
            let c = fs.children[(d, name)];
            fs.kind.dom().contains(c) && (match fs.kind[c] {
                EntryType::Symlink { .. } => true,
                _ => fs.in_subtree.contains(c),
            })
        }
}

/// Concurrent adversarial mutator between syscalls (open FD inodes remain stable).
pub open spec fn adversarial_step(fs0: FsState, fs1: FsState) -> bool {
    &&& fs_well_formed(fs1) && fs1.root_ino == fs0.root_ino
    &&& forall|ino: u64| fs0.in_subtree.contains(ino) ==> fs1.in_subtree.contains(ino)
    &&& forall|ino: u64| fs0.in_subtree.contains(ino) && fs0.kind.dom().contains(ino)
        && fs0.kind[ino] == EntryType::Dir
        ==> fs1.kind.dom().contains(ino) && fs1.kind[ino] == EntryType::Dir
    &&& forall|ino: u64| fs0.in_subtree.contains(ino) && fs0.kind.dom().contains(ino)
        && fs0.kind[ino] == EntryType::RegularFile
        ==> fs1.kind.dom().contains(ino) && fs1.kind[ino] == EntryType::RegularFile
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct OpenFlags { pub o_directory: bool, pub o_nofollow: bool, pub o_nonblock: bool, pub o_cloexec: bool }

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct RawFd { pub ino: u64, pub nonblock_opened: bool }

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Errno { ELoop, ENotDir, ENoEnt, EInval, EAcces }

#[verifier::external_body]
pub fn sys_openat(fs: Ghost<FsState>, dir_ino: u64, name: u64, flags: OpenFlags) -> (res: Result<RawFd, Errno>)
    requires
        fs_well_formed(fs@), fs@.in_subtree.contains(dir_ino),
        name != COMP_DOT && name != COMP_DOTDOT && name != COMP_SLASH,
    ensures match res {
        Ok(fd) => fs@.children.dom().contains((dir_ino, name)) && fd.nonblock_opened == flags.o_nonblock
            && match fs@.kind[fs@.children[(dir_ino, name)]] {
                EntryType::Symlink { target } => !flags.o_nofollow && fd.ino == target,
                EntryType::Dir => fd.ino == fs@.children[(dir_ino, name)],
                EntryType::RegularFile => !flags.o_directory && fd.ino == fs@.children[(dir_ino, name)],
                EntryType::Special => !flags.o_directory && flags.o_nonblock && fd.ino == fs@.children[(dir_ino, name)],
            },
        Err(_) => true,
    }
{ unimplemented!() }

#[verifier::external_body]
pub fn sys_fstat_is_regular(fs: Ghost<FsState>, fd: &RawFd) -> (is_reg: bool)
    requires fs@.kind.dom().contains(fd.ino),
    ensures is_reg <==> (fs@.kind[fd.ino] == EntryType::RegularFile),
{ unimplemented!() }

} // verus!
