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

//! Pure executable model and Kani CBMC harnesses for `DirListing` (`64 MiB`)
//! and `FileHandleTable` directory-budget conservation (`be6a9bb91`).

pub const DIR_ENTRY_BYTES: usize = 16; // size_of::<DirSlot>()
pub const MAX_DIR_LISTING_BYTES: usize = 64 * 1024 * 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirSlotModel {
    pub ino: u64,
    pub type_: u32,
    pub name_end: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirBudgetExceeded;

/// Fixed-capacity mirror of `DirListing` (`dir_listing.rs`) suitable for
/// both zero-heap CBMC model checking and live `proptest!` parity testing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundedDirListing<const MAX_SLOTS: usize, const MAX_NAMES: usize> {
    pub slots: [DirSlotModel; MAX_SLOTS],
    pub slots_len: usize,
    pub names: [u8; MAX_NAMES],
    pub names_len: usize,
}

impl<const MAX_SLOTS: usize, const MAX_NAMES: usize> BoundedDirListing<MAX_SLOTS, MAX_NAMES> {
    pub const fn new() -> Self {
        Self {
            slots: [DirSlotModel {
                ino: 0,
                type_: 0,
                name_end: 0,
            }; MAX_SLOTS],
            slots_len: 0,
            names: [0u8; MAX_NAMES],
            names_len: 0,
        }
    }

    pub const fn charged_bytes(&self) -> usize {
        self.slots_len * DIR_ENTRY_BYTES + self.names_len
    }

    pub const fn len(&self) -> usize {
        self.slots_len
    }

    pub const fn is_empty(&self) -> bool {
        self.slots_len == 0
    }

    pub fn push(
        &mut self,
        name: &[u8],
        ino: u64,
        type_: u32,
        budget: usize,
    ) -> Result<(), DirBudgetExceeded> {
        let charged = self
            .charged_bytes()
            .saturating_add(DIR_ENTRY_BYTES)
            .saturating_add(name.len());

        #[cfg(not(mutant_dl_ignore_max_cap))]
        let cap = budget.min(MAX_DIR_LISTING_BYTES);
        #[cfg(mutant_dl_ignore_max_cap)]
        let cap = budget;

        #[cfg(mutant_dl_mutate_on_enomem)]
        {
            if self.names_len + name.len() <= MAX_NAMES {
                let mut k = 0;
                while k < name.len() {
                    self.names[self.names_len + k] = name[k];
                    k += 1;
                }
                self.names_len += name.len();
            }
            if charged > cap || self.slots_len >= MAX_SLOTS || self.names_len > MAX_NAMES {
                return Err(DirBudgetExceeded);
            }
            self.slots[self.slots_len] = DirSlotModel {
                ino,
                type_,
                name_end: self.names_len as u32,
            };
            self.slots_len += 1;
            return Ok(());
        }

        #[cfg(not(mutant_dl_mutate_on_enomem))]
        {
            if charged > cap || self.slots_len >= MAX_SLOTS || self.names_len + name.len() > MAX_NAMES
            {
                return Err(DirBudgetExceeded);
            }
            let mut k = 0;
            while k < name.len() {
                self.names[self.names_len + k] = name[k];
                k += 1;
            }
            self.names_len += name.len();
            self.slots[self.slots_len] = DirSlotModel {
                ino,
                type_,
                name_end: self.names_len as u32,
            };
            self.slots_len += 1;
            Ok(())
        }
    }

    /// Mirrors `DirListing::iter_from(start)` indexed at `offset`.
    pub fn iter_entry(&self, start: usize, offset: usize) -> Option<(&[u8], u64, u32)> {
        let s = start.min(self.slots_len);
        let idx = s.checked_add(offset)?;
        if idx >= self.slots_len {
            return None;
        }
        let name_start = if idx == 0 {
            0
        } else {
            self.slots[idx - 1].name_end as usize
        };
        let slot = self.slots[idx];
        let name_end = slot.name_end as usize;
        Some((&self.names[name_start..name_end], slot.ino, slot.type_))
    }
}

/// Dynamic Vec-backed mirror of `DirListing` for `proptest!` parity testing.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VecDirListing {
    pub slots: Vec<DirSlotModel>,
    pub names: Vec<u8>,
}

impl VecDirListing {
    pub fn charged_bytes(&self) -> usize {
        self.slots.len() * DIR_ENTRY_BYTES + self.names.len()
    }

    pub fn push(
        &mut self,
        name: &[u8],
        ino: u64,
        type_: u32,
        budget: usize,
    ) -> Result<(), DirBudgetExceeded> {
        let charged = self.charged_bytes() + DIR_ENTRY_BYTES + name.len();
        if charged > budget.min(MAX_DIR_LISTING_BYTES) {
            return Err(DirBudgetExceeded);
        }
        self.names.extend_from_slice(name);
        self.slots.push(DirSlotModel {
            ino,
            type_,
            name_end: self.names.len() as u32,
        });
        Ok(())
    }

    pub fn iter_from(&self, start: usize) -> Vec<(&[u8], u64, u32)> {
        let start = start.min(self.slots.len());
        let mut name_start = start
            .checked_sub(1)
            .map_or(0, |prev| self.slots[prev].name_end as usize);
        let mut out = Vec::with_capacity(self.slots.len() - start);
        for slot in &self.slots[start..] {
            let name_end = slot.name_end as usize;
            out.push((&self.names[name_start..name_end], slot.ino, slot.type_));
            name_start = name_end;
        }
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HandleSlot {
    Empty,
    File { fh: u64 },
    Dir { fh: u64, charged: usize },
}

/// Bounded mirror of `FileHandleTable` directory-budget accounting.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundedDirHandleTable<const CAP: usize> {
    pub slots: [HandleSlot; CAP],
    pub count: usize,
    pub next_fh: u64,
    pub dir_bytes: usize,
    pub dir_budget: usize,
}

impl<const CAP: usize> BoundedDirHandleTable<CAP> {
    pub const fn new(dir_budget: usize) -> Self {
        Self {
            slots: [HandleSlot::Empty; CAP],
            count: 0,
            next_fh: 1,
            dir_bytes: 0,
            dir_budget,
        }
    }

    pub const fn is_full(&self) -> bool {
        self.count >= CAP
    }

    pub const fn dir_budget_remaining(&self) -> usize {
        self.dir_budget.saturating_sub(self.dir_bytes)
    }

    pub fn sum_dir_charges(&self) -> usize {
        let mut sum = 0usize;
        let mut i = 0;
        while i < CAP {
            if let HandleSlot::Dir { charged, .. } = self.slots[i] {
                sum += charged;
            }
            i += 1;
        }
        sum
    }

    pub fn alloc_file(&mut self) -> Option<u64> {
        if self.is_full() {
            return None;
        }
        let fh = self.next_fh;
        self.next_fh += 1;
        let mut i = 0;
        while i < CAP {
            if self.slots[i] == HandleSlot::Empty {
                self.slots[i] = HandleSlot::File { fh };
                self.count += 1;
                return Some(fh);
            }
            i += 1;
        }
        None
    }

    /// Mirrors `do_opendir` + `FileHandleTable::alloc_dir` (enforcing `dir_budget_remaining`).
    pub fn opendir_commit(&mut self, charged: usize) -> Result<u64, i32> {
        if self.is_full() {
            return Err(24); // EMFILE
        }
        if charged > self.dir_budget_remaining() {
            return Err(12); // ENOMEM
        }
        let fh = self.next_fh;
        self.next_fh += 1;
        let mut i = 0;
        while i < CAP {
            if self.slots[i] == HandleSlot::Empty {
                self.slots[i] = HandleSlot::Dir { fh, charged };
                self.count += 1;
                self.dir_bytes += charged;
                return Ok(fh);
            }
            i += 1;
        }
        Err(24)
    }

    pub fn remove(&mut self, fh: u64) {
        let mut i = 0;
        while i < CAP {
            match self.slots[i] {
                HandleSlot::Dir { fh: id, charged } if id == fh => {
                    self.slots[i] = HandleSlot::Empty;
                    self.count -= 1;
                    #[cfg(not(mutant_dl_leak_on_release))]
                    {
                        self.dir_bytes -= charged;
                    }
                    let _ = charged;
                    return;
                }
                HandleSlot::File { fh: id } if id == fh => {
                    self.slots[i] = HandleSlot::Empty;
                    self.count -= 1;
                    return;
                }
                _ => {}
            }
            i += 1;
        }
    }

    /// Models `FileHandleTable::restore` recomputing `dir_bytes` from restored handles.
    pub fn restore_from_charges(
        fhs: &[u64],
        charges: &[usize],
        dir_budget: usize,
    ) -> Option<Self> {
        if fhs.len() != charges.len() || fhs.len() > CAP {
            return None;
        }
        let mut tbl = Self::new(dir_budget);
        let mut max_fh = 0u64;
        let mut i = 0;
        while i < fhs.len() {
            let fh = fhs[i];
            if fh == 0 {
                return None;
            }
            // Reject duplicate fh
            let mut j = 0;
            while j < i {
                if fhs[j] == fh {
                    return None;
                }
                j += 1;
            }
            let c = charges[i];
            let next_bytes = tbl.dir_bytes.checked_add(c)?;
            if next_bytes > dir_budget.min(MAX_DIR_LISTING_BYTES) {
                return None;
            }
            tbl.dir_bytes = next_bytes;
            tbl.slots[i] = HandleSlot::Dir { fh, charged: c };
            tbl.count += 1;
            if fh > max_fh {
                max_fh = fh;
            }
            i += 1;
        }
        tbl.next_fh = max_fh.checked_add(1)?;
        Some(tbl)
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    #[kani::proof]
    #[kani::unwind(6)]
    fn kani_dir_listing_push_budget_and_iter_from() {
        let mut listing: BoundedDirListing<3, 16> = BoundedDirListing::new();
        let budget: usize = usize::from(kani::any::<u8>() % 96);
        let mut expected_names = [[0u8; 4]; 3];
        let mut expected_lens = [0usize; 3];
        let mut expected_inos = [0u64; 3];
        let mut expected_count = 0usize;

        let mut step = 0usize;
        while step < 3 {
            let nlen = usize::from(kani::any::<u8>() % 5); // 0..=4 bytes
            let buf: [u8; 4] = kani::any();
            let ino: u64 = kani::any();
            let type_: u32 = kani::any();
            let prev_slots_len = listing.slots_len;
            let prev_names_len = listing.names_len;
            let prev_charged = listing.charged_bytes();

            let res = listing.push(&buf[..nlen], ino, type_, budget);
            let needed = prev_charged + DIR_ENTRY_BYTES + nlen;
            if needed <= budget {
                assert!(res.is_ok());
                assert_eq!(listing.slots_len, prev_slots_len + 1);
                assert_eq!(listing.names_len, prev_names_len + nlen);
                assert_eq!(listing.charged_bytes(), needed);
                assert!(listing.charged_bytes() <= budget);
                expected_names[expected_count] = buf;
                expected_lens[expected_count] = nlen;
                expected_inos[expected_count] = ino;
                expected_count += 1;
                kani::cover!(true, "DirListing::push admitted within budget");
            } else {
                assert_eq!(res, Err(DirBudgetExceeded));
                // Atomic ENOMEM non-mutation!
                assert_eq!(listing.slots_len, prev_slots_len);
                assert_eq!(listing.names_len, prev_names_len);
                assert_eq!(listing.charged_bytes(), prev_charged);
                kani::cover!(true, "DirListing::push rejected at budget with zero mutation");
            }
            step += 1;
        }

        // Verify iter_from round-trip from symbolic start (including past-the-end & usize::MAX)
        let start_choice: usize = match kani::any::<u8>() % 5 {
            0 => 0,
            1 => 1,
            2 => 2,
            3 => 3,
            _ => usize::MAX,
        };
        let mut off = 0usize;
        while off < 4 {
            let entry = listing.iter_entry(start_choice, off);
            if start_choice < expected_count && start_choice + off < expected_count {
                let idx = start_choice + off;
                let (name, ino, _) = entry.expect("entry in bounds");
                assert_eq!(ino, expected_inos[idx]);
                assert_eq!(name.len(), expected_lens[idx]);
                let mut b = 0usize;
                while b < expected_lens[idx] {
                    assert_eq!(name[b], expected_names[idx][b]);
                    b += 1;
                }
                kani::cover!(start_choice > 0, "iter_from mid-listing slice succeeded");
            } else {
                assert!(entry.is_none());
                kani::cover!(start_choice == usize::MAX, "iter_from(usize::MAX) returns None safely");
            }
            off += 1;
        }
    }

    #[kani::proof]
    #[kani::unwind(8)]
    fn kani_dir_handle_table_budget_conservation_and_restore() {
        let dir_budget: usize = usize::from(kani::any::<u8>());
        let mut tbl: BoundedDirHandleTable<3> = BoundedDirHandleTable::new(dir_budget);
        let mut opened_fhs = [0u64; 4];

        let mut step = 0usize;
        while step < 4 {
            let op: u8 = kani::any::<u8>() % 4;
            let prev_bytes = tbl.dir_bytes;
            let prev_count = tbl.count;
            match op {
                0 => {
                    // opendir
                    let charged = usize::from(kani::any::<u8>());
                    match tbl.opendir_commit(charged) {
                        Ok(fh) => {
                            opened_fhs[step] = fh;
                            assert_eq!(tbl.dir_bytes, prev_bytes + charged);
                            assert!(tbl.dir_bytes <= dir_budget);
                            kani::cover!(charged > 0, "opendir charged non-zero dir_bytes");
                        }
                        Err(12) => {
                            assert_eq!(tbl.dir_bytes, prev_bytes);
                            assert_eq!(tbl.count, prev_count);
                            kani::cover!(true, "opendir ENOMEM left table unchanged");
                        }
                        Err(_) => {
                            assert_eq!(tbl.dir_bytes, prev_bytes);
                            assert_eq!(tbl.count, prev_count);
                            kani::cover!(true, "opendir EMFILE left table unchanged");
                        }
                    }
                }
                1 => {
                    // alloc_file (does not alter dir_bytes)
                    let _ = tbl.alloc_file();
                    assert_eq!(tbl.dir_bytes, prev_bytes);
                }
                2 => {
                    // releasedir on an existing or previously opened fh
                    let idx = usize::from(kani::any::<u8>() % 4);
                    let fh = opened_fhs[idx];
                    tbl.remove(fh);
                    // Double release is idempotent and cannot underflow!
                    let after_first = tbl.dir_bytes;
                    tbl.remove(fh);
                    assert_eq!(tbl.dir_bytes, after_first);
                    kani::cover!(after_first < prev_bytes, "releasedir returned dir_bytes cleanly");
                }
                _ => {
                    // remove unknown handle
                    tbl.remove(999);
                    assert_eq!(tbl.dir_bytes, prev_bytes);
                }
            }
            assert_eq!(tbl.dir_bytes, tbl.sum_dir_charges());
            assert!(tbl.dir_bytes <= dir_budget);
            step += 1;
        }

        // Checkpoint-restore recomputes exact dir_bytes
        let c0 = usize::from(kani::any::<u8>() % 64);
        let c1 = usize::from(kani::any::<u8>() % 64);
        if let Some(restored) = BoundedDirHandleTable::<3>::restore_from_charges(&[1, 2], &[c0, c1], dir_budget) {
            assert_eq!(restored.dir_bytes, c0 + c1);
            assert_eq!(restored.dir_bytes, restored.sum_dir_charges());
            assert!(restored.dir_bytes <= dir_budget);
            kani::cover!(c0 > 0 && c1 > 0, "restore recomputed multi-handle dir_bytes");
        } else {
            assert!(c0 + c1 > dir_budget);
            kani::cover!(true, "restore rejected over-budget checkpoint");
        }
    }
}
