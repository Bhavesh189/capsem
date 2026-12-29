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

//! Pure executable model and Kani CBMC harnesses for `InodeTable` (`2 GiB`
//! budget + path-index bijection + `ENOMEM` atomicity + constructive `rename_path`
//! budget-bypass reproducer, `be6a9bb91`).

pub const MAX_TABLE_BYTES: usize = 2 * 1024 * 1024 * 1024;
pub const ENTRY_OVERHEAD_BYTES: usize = 192;
pub const MAX_CHECKPOINT_PATH_BYTES: usize = 4096;
pub const ENSURE_ROOM_BYTES: usize = ENTRY_OVERHEAD_BYTES + MAX_CHECKPOINT_PATH_BYTES;

pub const ERRNO_ENOENT: i32 = 2;
pub const ERRNO_ENOMEM: i32 = 12;

/// Small bounded component path (`[u8; 4]` where each component is a non-zero
/// byte ID and `0` pads unused trailing slots) for exhaustive CBMC model checking.
/// Supports component-wise `starts_with` / `strip_prefix` / `join` with custom
/// byte-length weights so path-growth renames (Bug #1) are faithfully modeled.
#[derive(Clone, Copy, Debug)]
pub struct SmallPath {
    pub comps: [u8; 4],
    pub depth: usize,
    pub byte_len: usize,
}

impl PartialEq for SmallPath {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.depth == other.depth
            && self.byte_len == other.byte_len
            && self.comps[0] == other.comps[0]
            && self.comps[1] == other.comps[1]
            && self.comps[2] == other.comps[2]
            && self.comps[3] == other.comps[3]
    }
}
impl Eq for SmallPath {}

impl SmallPath {
    pub const fn new(comps: [u8; 4], depth: usize, byte_len: usize) -> Self {
        Self {
            comps,
            depth,
            byte_len,
        }
    }

    pub const fn entry_bytes(&self) -> usize {
        ENTRY_OVERHEAD_BYTES + self.byte_len
    }

    #[inline(always)]
    pub fn starts_with(&self, prefix: &Self) -> bool {
        if prefix.depth > self.depth {
            return false;
        }
        (prefix.depth < 1 || self.comps[0] == prefix.comps[0])
            && (prefix.depth < 2 || self.comps[1] == prefix.comps[1])
            && (prefix.depth < 3 || self.comps[2] == prefix.comps[2])
            && (prefix.depth < 4 || self.comps[3] == prefix.comps[3])
    }

    pub fn rewrite_prefix(&self, old_p: &Self, new_p: &Self) -> Option<Self> {
        if !self.starts_with(old_p) {
            return None;
        }
        let suffix_depth = self.depth - old_p.depth;
        if new_p.depth + suffix_depth > 4 {
            return None;
        }
        let mut comps = [0u8; 4];
        let mut i = 0;
        while i < new_p.depth {
            comps[i] = new_p.comps[i];
            i += 1;
        }
        let mut j = 0;
        while j < suffix_depth {
            comps[new_p.depth + j] = self.comps[old_p.depth + j];
            j += 1;
        }
        let suffix_bytes = self.byte_len.saturating_sub(old_p.byte_len);
        Some(Self {
            comps,
            depth: new_p.depth + suffix_depth,
            byte_len: new_p.byte_len + suffix_bytes,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InodeSlot {
    pub occupied: bool,
    pub ino: u64,
    pub path: SmallPath,
    pub refcount: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathIndexSlot {
    pub occupied: bool,
    pub path: SmallPath,
    pub ino: u64,
}

/// Bounded dual-map mirror of `InodeTable` (`entries` + `by_path` + `charged_bytes`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundedInodeTable<const CAP: usize> {
    pub entries: [InodeSlot; CAP],
    pub by_path: [PathIndexSlot; CAP],
    pub charged_bytes: usize,
    pub max_bytes: usize,
    pub next_ino: u64,
    pub root_path: SmallPath,
}

impl<const CAP: usize> BoundedInodeTable<CAP> {
    pub fn new(root_path: SmallPath, max_bytes: usize) -> Self {
        let mut tbl = Self {
            entries: [InodeSlot {
                occupied: false,
                ino: 0,
                path: SmallPath::new([0; 4], 0, 0),
                refcount: 0,
            }; CAP],
            by_path: [PathIndexSlot {
                occupied: false,
                path: SmallPath::new([0; 4], 0, 0),
                ino: 0,
            }; CAP],
            charged_bytes: 0,
            max_bytes,
            next_ino: 2,
            root_path,
        };
        tbl.insert(1, root_path, u64::MAX / 2);
        tbl
    }

    pub fn get_by_ino(&self, ino: u64) -> Option<SmallPath> {
        let mut i = 0;
        while i < CAP {
            if self.entries[i].occupied && self.entries[i].ino == ino {
                return Some(self.entries[i].path);
            }
            i += 1;
        }
        None
    }

    pub fn get_by_path(&self, path: SmallPath) -> Option<u64> {
        let mut i = 0;
        while i < CAP {
            if self.by_path[i].occupied && self.by_path[i].path == path {
                return Some(self.by_path[i].ino);
            }
            i += 1;
        }
        None
    }

    fn insert(&mut self, ino: u64, path: SmallPath, refcount: u64) {
        self.charged_bytes += path.entry_bytes();
        // Update or insert into by_path
        let mut p_idx = None;
        let mut i = 0;
        while i < CAP {
            if self.by_path[i].occupied && self.by_path[i].path == path {
                p_idx = Some(i);
                break;
            }
            if !self.by_path[i].occupied && p_idx.is_none() {
                p_idx = Some(i);
            }
            i += 1;
        }
        if let Some(idx) = p_idx {
            self.by_path[idx] = PathIndexSlot {
                occupied: true,
                path,
                ino,
            };
        }
        // Update or insert into entries
        let mut e_idx = None;
        let mut j = 0;
        while j < CAP {
            if self.entries[j].occupied && self.entries[j].ino == ino {
                e_idx = Some(j);
                break;
            }
            if !self.entries[j].occupied && e_idx.is_none() {
                e_idx = Some(j);
            }
            j += 1;
        }
        if let Some(idx) = e_idx {
            self.entries[idx] = InodeSlot {
                occupied: true,
                ino,
                path,
                refcount,
            };
        }
    }

    fn remove(&mut self, ino: u64) {
        let mut i = 0;
        while i < CAP {
            if self.entries[i].occupied && self.entries[i].ino == ino {
                let p = self.entries[i].path;
                self.entries[i].occupied = false;
                self.charged_bytes -= p.entry_bytes();
                #[cfg(not(mutant_it_orphan_by_path_on_forget))]
                {
                    let mut j = 0;
                    while j < CAP {
                        if self.by_path[j].occupied && self.by_path[j].path == p {
                            self.by_path[j].occupied = false;
                            break;
                        }
                        j += 1;
                    }
                }
                return;
            }
            i += 1;
        }
    }

    pub fn ensure_room_for(&self, bytes: usize) -> Result<(), i32> {
        if self.charged_bytes.saturating_add(bytes) > self.max_bytes {
            return Err(ERRNO_ENOMEM);
        }
        Ok(())
    }

    pub fn ensure_room(&self) -> Result<(), i32> {
        self.ensure_room_for(ENSURE_ROOM_BYTES)
    }

    pub fn count_entries(&self) -> usize {
        let mut n = 0;
        let mut i = 0;
        while i < CAP {
            if self.entries[i].occupied {
                n += 1;
            }
            i += 1;
        }
        n
    }

    pub fn lookup(&mut self, resolved: Option<SmallPath>) -> Result<u64, i32> {
        let entry_path = resolved.ok_or(ERRNO_ENOENT)?;
        if let Some(ino) = self.get_by_path(entry_path) {
            let mut i = 0;
            while i < CAP {
                if self.entries[i].occupied && self.entries[i].ino == ino {
                    self.entries[i].refcount = self.entries[i].refcount.saturating_add(1);
                    break;
                }
                i += 1;
            }
            return Ok(ino);
        }
        self.ensure_room_for(entry_path.entry_bytes())?;
        if self.count_entries() >= CAP {
            return Err(ERRNO_ENOMEM);
        }
        let ino = self.next_ino;
        self.next_ino += 1;
        self.insert(ino, entry_path, 1);
        Ok(ino)
    }

    pub fn forget(&mut self, ino: u64, nlookup: u64) {
        #[cfg(not(mutant_it_allow_forget_root))]
        if ino <= 1 {
            return;
        }
        let mut should_remove = false;
        let mut i = 0;
        while i < CAP {
            if self.entries[i].occupied && self.entries[i].ino == ino {
                self.entries[i].refcount = self.entries[i].refcount.saturating_sub(nlookup);
                should_remove = self.entries[i].refcount == 0;
                break;
            }
            i += 1;
        }
        if should_remove {
            self.remove(ino);
        }
    }

    pub fn invalidate_file(&mut self, path: SmallPath) {
        if let Some(ino) = self.get_by_path(path) {
            if ino != 1 {
                self.remove(ino);
            }
        }
    }

    pub fn invalidate_tree(&mut self, prefix: SmallPath) {
        let mut to_remove = [0u64; CAP];
        let mut n = 0;
        let mut i = 0;
        while i < CAP {
            if self.entries[i].occupied
                && self.entries[i].ino != 1
                && self.entries[i].path.starts_with(&prefix)
            {
                to_remove[n] = self.entries[i].ino;
                n += 1;
            }
            i += 1;
        }
        let mut k = 0;
        while k < n {
            self.remove(to_remove[k]);
            k += 1;
        }
    }

    /// Mirrors `InodeTable::rename_path(&mut self, old_path, new_path)` (exact upstream behavior,
    /// including no `max_bytes` check so CBMC can witness Bug #1).
    pub fn rename_path(&mut self, old_path: SmallPath, new_path: SmallPath, is_file: bool) {
        if old_path == new_path {
            return;
        }
        let mut moved = [0u64; CAP];
        let mut moved_len = 0usize;
        if is_file {
            #[cfg(not(mutant_it_skip_rename_invalidate_dest))]
            self.invalidate_file(new_path);
            if let Some(ino) = self.get_by_path(old_path) {
                if ino != 1 {
                    moved[0] = ino;
                    moved_len = 1;
                }
            }
        } else {
            let mut i = 0;
            while i < CAP {
                if self.entries[i].occupied
                    && self.entries[i].ino != 1
                    && self.entries[i].path.starts_with(&old_path)
                {
                    moved[moved_len] = self.entries[i].ino;
                    moved_len += 1;
                }
                i += 1;
            }
            self.invalidate_tree(new_path);
        }
        let mut k = 0;
        while k < moved_len {
            let ino = moved[k];
            let mut found = None;
            let mut i = 0;
            while i < CAP {
                if self.entries[i].occupied && self.entries[i].ino == ino {
                    found = Some((self.entries[i].path, self.entries[i].refcount));
                    break;
                }
                i += 1;
            }
            if let Some((cur_path, rc)) = found {
                if let Some(rewritten) = cur_path.rewrite_prefix(&old_path, &new_path) {
                    self.remove(ino);
                    self.insert(ino, rewritten, rc);
                }
            }
            k += 1;
        }
    }

    pub fn assert_bijection_and_accounting(&self) {
        // 1. Root inode 1 must always exist at root_path.
        assert_eq!(self.get_by_ino(1), Some(self.root_path));
        assert_eq!(self.get_by_path(self.root_path), Some(1));

        // 2. Forward & reverse bijection + exact charged_bytes sum.
        let mut entry_count = 0usize;
        let mut sum_bytes = 0usize;
        let mut i = 0;
        while i < CAP {
            if self.entries[i].occupied {
                entry_count += 1;
                let e = self.entries[i];
                assert!(e.ino >= 1 && e.ino < self.next_ino);
                assert!(e.refcount > 0);
                assert_eq!(self.get_by_path(e.path), Some(e.ino));
                sum_bytes += e.path.entry_bytes();
            }
            i += 1;
        }
        let mut path_count = 0usize;
        let mut j = 0;
        while j < CAP {
            if self.by_path[j].occupied {
                path_count += 1;
                let bp = self.by_path[j];
                assert_eq!(self.get_by_ino(bp.ino), Some(bp.path));
            }
            j += 1;
        }
        assert_eq!(entry_count, path_count);
        assert_eq!(self.charged_bytes, sum_bytes);
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    fn pick_path(id: u8) -> SmallPath {
        // Structured tree under root `[1]` (byte_len=2):
        //   0: [1, 2]       ("/r/a",      len=4)
        //   1: [1, 3]       ("/r/b",      len=4)
        //   2: [1, 2, 4]    ("/r/a/x",    len=6)
        //   3: [1, 3, 4]    ("/r/b/x",    len=6)
        //   4: [1, 5]       ("/r/long..", len=20)
        match id % 5 {
            0 => SmallPath::new([1, 2, 0, 0], 2, 4),
            1 => SmallPath::new([1, 3, 0, 0], 2, 4),
            2 => SmallPath::new([1, 2, 4, 0], 3, 6),
            3 => SmallPath::new([1, 3, 4, 0], 3, 6),
            _ => SmallPath::new([1, 5, 0, 0], 2, 20),
        }
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn kani_inode_table_bijection_budget_and_rename() {
        let root = SmallPath::new([1, 0, 0, 0], 1, 2); // entry_bytes = 194
        // Budget in 194..=1000 exercises tight ENOMEM, multi-entry states, and Bug #1
        let max_bytes: usize = 194 + usize::from(kani::any::<u16>() % 800);
        let mut tbl: BoundedInodeTable<5> = BoundedInodeTable::new(root, max_bytes);
        tbl.assert_bijection_and_accounting();
        assert!(tbl.charged_bytes <= max_bytes);

        let mut saw_rename_bypass = false;
        let mut step = 0usize;
        while step < 3 {
            let op = kani::any::<u8>() % 5;
            match op {
                0 => {
                    // lookup
                    let p = pick_path(kani::any());
                    let existed = tbl.get_by_path(p);
                    let before_bytes = tbl.charged_bytes;
                    let res = tbl.lookup(Some(p));
                    match existed {
                        Some(old_ino) => {
                            assert_eq!(res, Ok(old_ino));
                            assert_eq!(tbl.charged_bytes, before_bytes);
                            kani::cover!(true, "lookup existing path succeeded without extra charge");
                        }
                        None => match res {
                            Ok(new_ino) => {
                                assert_eq!(tbl.get_by_path(p), Some(new_ino));
                                assert_eq!(tbl.charged_bytes, before_bytes + p.entry_bytes());
                                assert!(tbl.charged_bytes <= max_bytes);
                                kani::cover!(true, "lookup inserted fresh inode within budget");
                            }
                            Err(ERRNO_ENOMEM) => {
                                assert_eq!(tbl.charged_bytes, before_bytes);
                                kani::cover!(true, "lookup rejected over-budget with ENOMEM and zero mutation");
                            }
                            Err(_) => unreachable!(),
                        },
                    }
                }
                1 => {
                    // forget (including root ino 1 and unknown ino)
                    let ino = u64::from(kani::any::<u8>() % 5);
                    let nlookup = u64::from(kani::any::<u8>() % 3);
                    tbl.forget(ino, nlookup);
                    kani::cover!(ino == 1, "forget(1) preserved root inode");
                }
                2 => {
                    // file rename overwrite (including short -> long path Bug #1)
                    let old_p = pick_path(kani::any());
                    let new_p = pick_path(kani::any());
                    if old_p.depth == 2 && new_p.depth == 2 && old_p != new_p {
                        let had_old = tbl.get_by_path(old_p).is_some();
                        let had_new = tbl.get_by_path(new_p).is_some();
                        tbl.rename_path(old_p, new_p, true);
                        if tbl.charged_bytes > max_bytes {
                            saw_rename_bypass = true;
                        }
                        kani::cover!(had_old && had_new, "file rename overwrite preserved bijection");
                    }
                }
                3 => {
                    // directory subtree rename [1,2] -> [1,3] or [1,2] -> [1,5]
                    let old_p = SmallPath::new([1, 2, 0, 0], 2, 4);
                    let new_p = if kani::any() {
                        SmallPath::new([1, 3, 0, 0], 2, 4)
                    } else {
                        SmallPath::new([1, 5, 0, 0], 2, 20)
                    };
                    let had_child = tbl.get_by_path(SmallPath::new([1, 2, 4, 0], 3, 6)).is_some();
                    tbl.rename_path(old_p, new_p, false);
                    if tbl.charged_bytes > max_bytes {
                        saw_rename_bypass = true;
                    }
                    kani::cover!(had_child, "dir subtree rename moved descendant inodes cleanly");
                }
                _ => {
                    // invalidate_tree on [1, 2]
                    tbl.invalidate_tree(SmallPath::new([1, 2, 0, 0], 2, 4));
                }
            }
            tbl.assert_bijection_and_accounting();
            step += 1;
        }
        // Constructively witness Bug #1: rename_path can push charged_bytes > max_bytes!
        kani::cover!(saw_rename_bypass, "BUG #1 witnessed: rename_path pushed charged_bytes > max_bytes");
    }
}
