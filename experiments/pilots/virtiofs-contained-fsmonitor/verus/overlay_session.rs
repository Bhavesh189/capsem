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

//! Slice 8A+ (Pilot C-08): Verification of `crates/capsem-core/src/session/overlay.rs`
//! (`adopt_system_overlay` & `open_system_overlay`, Citadel guard `test_system_overlay_outside_share.py`).
//!
//! Proves that migrating legacy `<session>/guest/system/rootfs.img` to host-only
//! `<session>/system/rootfs.img` NEVER follows a guest-planted symlink at `system` or
//! `rootfs.img`, removes planted symlinks safely without touching their outside targets,
//! and opens ONLY a real regular file strictly inside the session subtree.
//!
//! ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe` in this file.

use vstd::prelude::*;
use crate::spec::*;
use crate::contained_ops::*;

verus! {

pub const NAME_SYSTEM: u64 = 1001;
pub const NAME_GUEST: u64 = 1002;
pub const NAME_ROOTFS_IMG: u64 = 1003;

/// Models `adopt_system_overlay` (`crates/capsem-core/src/session/overlay.rs:47-85`).
///
/// Seeded mutant `mutant_overlay_skip_remove_symlink` (M7): accepts `EntryType::Symlink`
/// at `host/rootfs.img` without removing it and failing closed!
pub fn adopt_system_overlay(
    fs0: Ghost<FsState>,
    session_root: &ContainedDir,
) -> (res: (Result<ContainedDir, Errno>, Ghost<FsState>))
    requires
        fs_well_formed(fs0@),
        dir_contained(fs0@, *session_root),
    ensures
        fs_well_formed(res.1@),
        outside_fs_unchanged(fs0@, res.1@),
        open_fds_preserved(fs0@, res.1@),
        match res.0 {
            Ok(host_system_dir) =>
                dir_contained(res.1@, host_system_dir)
                && res.1@.children.dom().contains((host_system_dir.fd.ino, NAME_ROOTFS_IMG))
                && is_regular_entry(res.1@.kind[res.1@.children[(host_system_dir.fd.ino, NAME_ROOTFS_IMG)]]),
            Err(_) => true,
        },
{
    let sys_name = RawName::Clean(NAME_SYSTEM);
    let guest_name = RawName::Clean(NAME_GUEST);
    let img_name = RawName::Clean(NAME_ROOTFS_IMG);

    let mut cur_fs = fs0;
    let sys_kind = match entry_kind_no_follow(cur_fs, session_root, sys_name) {
        Ok(k) => k,
        Err(e) => return (Err(e), cur_fs),
    };

    // Step 1: Resolve or create host-only `<session>/system/` (`0o700`), retiring legacy compat symlink.
    let host_dir = match sys_kind {
        Some(EntryType::Dir { .. }) => {
            match descend(cur_fs, session_root, sys_name) {
                Ok(d) => d,
                Err(e) => return (Err(e), cur_fs),
            }
        }
        Some(EntryType::Symlink { .. }) => {
            let (rm_res, fs1) = remove_symlink(cur_fs, session_root, sys_name);
            cur_fs = fs1;
            if let Err(e) = rm_res {
                return (Err(e), cur_fs);
            }
            let (mk_res, fs2) = descend_or_create(cur_fs, session_root, sys_name, 0o700);
            proof {
                lemma_outside_unchanged_transitive(fs0@, fs1@, fs2@);
                lemma_open_fds_preserved_transitive(fs0@, fs1@, fs2@);
            }
            cur_fs = fs2;
            match mk_res {
                Ok(d) => d,
                Err(e) => return (Err(e), cur_fs),
            }
        }
        None => {
            let (mk_res, fs1) = descend_or_create(cur_fs, session_root, sys_name, 0o700);
            cur_fs = fs1;
            match mk_res {
                Ok(d) => d,
                Err(e) => return (Err(e), cur_fs),
            }
        }
        Some(EntryType::RegularFile { .. }) | Some(EntryType::Special) => {
            return (Err(Errno::EAcces), cur_fs);
        }
    };

    // Step 2: If `<session>/system/rootfs.img` is absent, migrate legacy `<session>/guest/system/rootfs.img`.
    let img_kind = match entry_kind_no_follow(cur_fs, &host_dir, img_name) {
        Ok(k) => k,
        Err(e) => return (Err(e), cur_fs),
    };
    if img_kind.is_none() {
        if let Ok(guest_dir) = descend(cur_fs, session_root, guest_name) {
            if let Ok(legacy_sys) = descend(cur_fs, &guest_dir, sys_name) {
                if let Ok(Some(_)) = entry_kind_no_follow(cur_fs, &legacy_sys, img_name) {
                    let ghost before_ren = cur_fs@;
                    let (ren_res, fs_ren) = rename_to(cur_fs, &legacy_sys, img_name, &host_dir, img_name);
                    proof {
                        lemma_outside_unchanged_transitive(fs0@, before_ren, fs_ren@);
                        lemma_open_fds_preserved_transitive(fs0@, before_ren, fs_ren@);
                    }
                    cur_fs = fs_ren;
                    if let Err(e) = ren_res {
                        return (Err(e), cur_fs);
                    }
                }
            }
        }
    }

    // Step 3: Verify `host/rootfs.img` is a regular file; if guest planted a symlink/FIFO, retire link & refuse!
    match entry_kind_no_follow(cur_fs, &host_dir, img_name) {
        Ok(Some(EntryType::RegularFile { .. })) => (Ok(host_dir), cur_fs),
        Ok(Some(EntryType::Symlink { .. })) => {
            #[cfg(mutant_overlay_skip_remove_symlink)]
            {
                return (Ok(host_dir), cur_fs);
            }
            #[cfg(not(mutant_overlay_skip_remove_symlink))]
            {
                let ghost before_clean = cur_fs@;
                let (_rm, fs_clean) = remove_symlink(cur_fs, &host_dir, img_name);
                proof {
                    lemma_outside_unchanged_transitive(fs0@, before_clean, fs_clean@);
                    lemma_open_fds_preserved_transitive(fs0@, before_clean, fs_clean@);
                }
                (Err(Errno::EAcces), fs_clean)
            }
        }
        Ok(_) => (Err(Errno::EAcces), cur_fs),
        Err(e) => (Err(e), cur_fs),
    }
}

/// Models `open_system_overlay` (`crates/capsem-core/src/session/overlay.rs:29-33`).
pub fn open_system_overlay(
    fs_dir: Ghost<FsState>,
    fs_open: Ghost<FsState>,
    session_root: &ContainedDir,
) -> (res: Result<ContainedFile, Errno>)
    requires
        fs_well_formed(fs_dir@),
        dir_contained(fs_dir@, *session_root),
        adversarial_step(fs_dir@, fs_open@),
    ensures
        match res {
            Ok(img) => file_contained_regular(fs_open@, img),
            Err(_) => true,
        },
{
    let sys_dir = descend(fs_dir, session_root, RawName::Clean(NAME_SYSTEM))?;
    open_direct_regular_file(fs_open, &sys_dir, RawName::Clean(NAME_ROOTFS_IMG), false, false)
}

} // verus!
