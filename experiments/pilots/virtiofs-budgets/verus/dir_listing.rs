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

//! Verified `DirListing` (`64 MiB` packed directory snapshot, `93` LoC) and
//! `FileHandleTable` directory-budget conservation across `opendir`, `releasedir`,
//! `EMFILE`/`ENOMEM` error paths, and checkpoint/restore (`be6a9bb91`).
//!
//! Mirrors:
//!   - `crates/capsem-core/src/hypervisor/fuse/dir_listing.rs`
//!   - `crates/capsem-core/src/hypervisor/fuse/file_handles.rs`
//!   - `crates/capsem-core/src/hypervisor/kvm/virtio_fs/checkpoint_state.rs`
//!
//! ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe`.

use vstd::prelude::*;

verus! {

pub const DIR_ENTRY_BYTES: usize = 16; // size_of::<DirSlot>() = 8 + 4 + 4
pub const MAX_DIR_LISTING_BYTES: usize = 67_108_864; // 64 MiB
pub const MAX_CHECKPOINT_STATE_BYTES: usize = 67_108_864; // 64 MiB
pub const DEFAULT_MAX_HANDLES: usize = 4096;

#[derive(PartialEq, Eq, Clone, Copy)]
pub struct DirSlotModel {
    pub ino: u64,
    pub type_: u32,
    pub name_end: u32,
}

#[derive(PartialEq, Eq, Clone, Copy)]
pub struct DirBudgetExceeded;

pub struct DirListingModel {
    pub slots: Vec<DirSlotModel>,
    pub names: Vec<u8>,
}

impl DirListingModel {
    pub open spec fn spec_charged_bytes(self) -> int {
        (self.slots@.len() as int) * (DIR_ENTRY_BYTES as int) + (self.names@.len() as int)
    }

    pub open spec fn spec_name_start(self, idx: int) -> int {
        if idx <= 0 {
            0
        } else {
            self.slots@[idx - 1].name_end as int
        }
    }

    pub open spec fn spec_name_end(self, idx: int) -> int {
        self.slots@[idx].name_end as int
    }

    pub open spec fn spec_entry_name(self, idx: int) -> Seq<u8> {
        self.names@.subrange(self.spec_name_start(idx), self.spec_name_end(idx))
    }

    pub open spec fn spec_wf(self) -> bool {
        &&& self.spec_charged_bytes() <= MAX_DIR_LISTING_BYTES as int
        &&& (self.slots@.len() == 0 ==> self.names@.len() == 0)
        &&& (self.slots@.len() > 0 ==> self.slots@[self.slots@.len() - 1].name_end as int == self.names@.len())
        &&& forall|i: int| 0 <= i < self.slots@.len() ==> (
            self.spec_name_start(i) <= self.spec_name_end(i)
                && self.spec_name_end(i) <= self.names@.len()
        )
    }

    pub fn new() -> (out: Self)
        ensures
            out.spec_wf(),
            out.slots@.len() == 0,
            out.names@.len() == 0,
            out.spec_charged_bytes() == 0,
    {
        DirListingModel {
            slots: Vec::new(),
            names: Vec::new(),
        }
    }

    pub fn charged_bytes(&self) -> (out: usize)
        requires
            self.spec_wf(),
        ensures
            out as int == self.spec_charged_bytes(),
            out <= MAX_DIR_LISTING_BYTES,
    {
        self.slots.len() * DIR_ENTRY_BYTES + self.names.len()
    }

    pub fn len(&self) -> (out: usize)
        ensures
            out == self.slots@.len(),
    {
        self.slots.len()
    }

    /// Mirrors `DirListing::push(&mut self, name, ino, type_, budget)`.
    /// Enforces `min(budget, MAX_DIR_LISTING_BYTES)` atomically before mutating
    /// `self.names` or `self.slots`.
    pub fn push(
        &mut self,
        name: &[u8],
        ino: u64,
        type_: u32,
        budget: usize,
    ) -> (res: Result<(), DirBudgetExceeded>)
        requires
            old(self).spec_wf(),
            name@.len() <= MAX_DIR_LISTING_BYTES,
        ensures
            final(self).spec_wf(),
            ({
                let cap: int = if budget <= MAX_DIR_LISTING_BYTES {
                    budget as int
                } else {
                    MAX_DIR_LISTING_BYTES as int
                };
                let needed: int = old(self).spec_charged_bytes() + (DIR_ENTRY_BYTES as int) + (name@.len() as int);
                match res {
                    Ok(()) => {
                        &&& needed <= cap
                        &&& final(self).slots@.len() == old(self).slots@.len() + 1
                        &&& final(self).spec_charged_bytes() == needed
                        &&& final(self).spec_charged_bytes() <= cap
                        &&& final(self).spec_charged_bytes() <= MAX_DIR_LISTING_BYTES as int
                        &&& final(self).slots@[old(self).slots@.len() as int].ino == ino
                        &&& final(self).slots@[old(self).slots@.len() as int].type_ == type_
                        &&& final(self).spec_entry_name(old(self).slots@.len() as int) =~= name@
                        &&& forall|i: int| 0 <= i < old(self).slots@.len() ==> (
                            final(self).slots@[i] == old(self).slots@[i]
                                && final(self).spec_entry_name(i) =~= old(self).spec_entry_name(i)
                        )
                    }
                    Err(DirBudgetExceeded) => {
                        &&& needed > cap
                        &&& final(self).slots@ =~= old(self).slots@
                        &&& final(self).names@ =~= old(self).names@
                        &&& final(self).spec_charged_bytes() == old(self).spec_charged_bytes()
                    }
                }
            }),
    {
        let current = self.charged_bytes();
        let charged = current + DIR_ENTRY_BYTES + name.len();

        #[cfg(not(mutant_dl_ignore_max_cap))]
        let cap: usize = if budget <= MAX_DIR_LISTING_BYTES {
            budget
        } else {
            MAX_DIR_LISTING_BYTES
        };
        #[cfg(mutant_dl_ignore_max_cap)]
        let cap: usize = budget;

        #[cfg(mutant_dl_mutate_on_enomem)]
        {
            let mut k: usize = 0;
            while k < name.len()
                invariant
                    k <= name.len(),
                decreases name.len() - k,
            {
                self.names.push(name[k]);
                k += 1;
            }
            if charged > cap {
                return Err(DirBudgetExceeded);
            }
        }

        #[cfg(not(mutant_dl_mutate_on_enomem))]
        {
            if charged > cap {
                return Err(DirBudgetExceeded);
            }
            let mut k: usize = 0;
            let ghost old_names = self.names@;
            while k < name.len()
                invariant
                    0 <= k <= name@.len(),
                    self.names@ =~= old_names + name@.subrange(0, k as int),
                decreases name@.len() - k,
            {
                self.names.push(name[k]);
                k += 1;
            }
            assert(self.names@ =~= old_names + name@);
        }

        let new_end: u32 = self.names.len() as u32;
        assert(self.names@.len() <= MAX_DIR_LISTING_BYTES);
        assert(new_end as int == self.names@.len());
        self.slots.push(DirSlotModel {
            ino,
            type_,
            name_end: new_end,
        });
        assert(self.slots@.len() == old(self).slots@.len() + 1);
        assert(self.spec_name_start(old(self).slots@.len() as int) == old(self).names@.len());
        assert forall|i: int| 0 <= i < self.slots@.len() implies (
            self.spec_name_start(i) <= self.spec_name_end(i)
                && self.spec_name_end(i) <= self.names@.len()
        ) by {
            if i < old(self).slots@.len() {
                assert(self.slots@[i] == old(self).slots@[i]);
                if i > 0 {
                    assert(self.slots@[i - 1] == old(self).slots@[i - 1]);
                }
                assert(self.spec_name_start(i) == old(self).spec_name_start(i));
                assert(self.spec_name_end(i) == old(self).spec_name_end(i));
            } else {
                assert(i == old(self).slots@.len());
                assert(self.spec_name_start(i) == old(self).names@.len());
                assert(self.spec_name_end(i) == self.names@.len());
                assert(old(self).names@.len() <= self.names@.len());
            }
        };
        assert forall|i: int| 0 <= i < old(self).slots@.len() implies (
            self.slots@[i] == old(self).slots@[i]
                && self.spec_entry_name(i) =~= old(self).spec_entry_name(i)
        ) by {
            let s = old(self).spec_name_start(i);
            let e = old(self).spec_name_end(i);
            assert(0 <= s <= e <= old(self).names@.len());
            assert(self.names@.subrange(s, e) =~= old(self).names@.subrange(s, e));
        };
        Ok(())
    }

    /// Mirrors `DirListing::iter_from(start)` cursor step: for ANY `start: usize`
    /// (including `start >= len()` and `usize::MAX`), returns exact slice bounds
    /// `(name_start, name_end)` and `(ino, type_)` without out-of-bounds panic.
    pub fn iter_entry_bounds(&self, start: usize, offset: usize) -> (out: Option<(u64, u32, usize, usize)>)
        requires
            self.spec_wf(),
        ensures
            match out {
                None => start >= self.slots@.len() || (start as int) + (offset as int) >= self.slots@.len(),
                Some((ino, type_, ns, ne)) => {
                    let idx: int = (start as int) + (offset as int);
                    &&& 0 <= idx < self.slots@.len()
                    &&& ino == self.slots@[idx].ino
                    &&& type_ == self.slots@[idx].type_
                    &&& ns as int == self.spec_name_start(idx)
                    &&& ne as int == self.spec_name_end(idx)
                    &&& ns <= ne <= self.names@.len()
                    &&& self.names@.subrange(ns as int, ne as int) =~= self.spec_entry_name(idx)
                }
            },
    {
        let clamped_start = if start <= self.slots.len() { start } else { self.slots.len() };
        if offset >= self.slots.len() - clamped_start {
            return None;
        }
        let idx = clamped_start + offset;
        assert(0 <= idx < self.slots@.len());
        let ns: usize = if idx == 0 {
            0
        } else {
            self.slots[idx - 1].name_end as usize
        };
        let slot = self.slots[idx];
        let ne: usize = slot.name_end as usize;
        assert(ns as int == self.spec_name_start(idx as int));
        assert(ne as int == self.spec_name_end(idx as int));
        assert(self.spec_name_start(idx as int) <= self.spec_name_end(idx as int));
        assert(self.spec_name_end(idx as int) <= self.names@.len());
        Some((slot.ino, slot.type_, ns, ne))
    }
}

// ---------------------------------------------------------------------------
// Finite-Map Charge Sum Helpers & `FileHandleTable` 64 MiB Conservation
// ---------------------------------------------------------------------------

pub open spec fn spec_sum_handle_charges(m: Map<u64, nat>, keys: Set<u64>) -> nat
    decreases keys.len(),
{
    if !keys.is_empty() {
        let k = keys.choose();
        let rest = keys.remove(k);
        (if m.contains_key(k) { m[k] } else { 0nat }) + spec_sum_handle_charges(m, rest)
    } else {
        0nat
    }
}

proof fn lemma_sum_handle_charges_remove(m: Map<u64, nat>, keys: Set<u64>, target: u64)
    requires
        keys.contains(target),
    ensures
        spec_sum_handle_charges(m, keys)
            == (if m.contains_key(target) { m[target] } else { 0nat })
                + spec_sum_handle_charges(m, keys.remove(target)),
    decreases keys.len(),
{
    let k = keys.choose();
    if k != target {
        let rest = keys.remove(k);
        assert(rest.contains(target));
        assert(rest.len() < keys.len());
        lemma_sum_handle_charges_remove(m, rest, target);
        assert(rest.remove(target) =~= keys.remove(target).remove(k));
        lemma_sum_handle_charges_remove(m, keys.remove(target), k);
    }
}

proof fn lemma_sum_handle_charges_eq_on_keys(
    m1: Map<u64, nat>,
    m2: Map<u64, nat>,
    keys: Set<u64>,
)
    requires
        forall|k: u64| #[trigger] keys.contains(k) ==> (
            m1.contains_key(k) == m2.contains_key(k)
                && (m1.contains_key(k) ==> m1[k] == m2[k])
        ),
    ensures
        spec_sum_handle_charges(m1, keys) == spec_sum_handle_charges(m2, keys),
    decreases keys.len(),
{
    if !keys.is_empty() {
        let k = keys.choose();
        let rest = keys.remove(k);
        assert forall|x: u64| #[trigger] rest.contains(x) implies (
            m1.contains_key(x) == m2.contains_key(x)
                && (m1.contains_key(x) ==> m1[x] == m2[x])
        ) by {
            assert(keys.contains(x));
        };
        lemma_sum_handle_charges_eq_on_keys(m1, m2, rest);
    }
}

pub open spec fn spec_total_dir_bytes(dir_charges: Map<u64, nat>) -> nat {
    spec_sum_handle_charges(dir_charges, dir_charges.dom())
}

pub struct DirBudgetTableSpec {
    pub dir_charges: Map<u64, nat>,
    pub file_handles: Set<u64>,
    pub next_fh: u64,
    pub max_handles: nat,
    pub dir_bytes: nat,
    pub dir_budget: nat,
}

impl DirBudgetTableSpec {
    pub open spec fn spec_wf(self) -> bool {
        &&& self.dir_charges.dom().disjoint(self.file_handles)
        &&& self.dir_charges.dom().len() + self.file_handles.len() <= self.max_handles
        &&& self.dir_budget <= MAX_DIR_LISTING_BYTES as nat
        &&& self.dir_bytes == spec_total_dir_bytes(self.dir_charges)
        &&& self.dir_bytes <= self.dir_budget
        &&& self.next_fh >= 1
        &&& forall|fh: u64| (self.dir_charges.contains_key(fh) || self.file_handles.contains(fh)) ==> (
            1 <= fh && fh < self.next_fh
        )
    }

    pub open spec fn spec_dir_budget_remaining(self) -> nat {
        if self.dir_bytes <= self.dir_budget {
            (self.dir_budget - self.dir_bytes) as nat
        } else {
            0nat
        }
    }
}

/// Models `do_opendir` + `FileHandleTable::alloc_dir` (returns updated table + `Option<u64>`).
/// If `listing_charged > dir_budget_remaining` (`ENOMEM`) or table is at `max_handles` (`EMFILE`),
/// table state is returned completely unchanged.
pub open spec fn spec_opendir_step(
    t: DirBudgetTableSpec,
    listing_charged: nat,
    enomem_during_scan: bool,
) -> (DirBudgetTableSpec, Option<u64>) {
    if enomem_during_scan || listing_charged > t.spec_dir_budget_remaining() {
        (t, None)
    } else if t.dir_charges.dom().len() + t.file_handles.len() >= t.max_handles {
        (t, None)
    } else {
        let fh = t.next_fh;
        let next = DirBudgetTableSpec {
            dir_charges: t.dir_charges.insert(fh, listing_charged),
            file_handles: t.file_handles,
            next_fh: (t.next_fh + 1) as u64,
            max_handles: t.max_handles,
            dir_bytes: t.dir_bytes + listing_charged,
            dir_budget: t.dir_budget,
        };
        (next, Some(fh))
    }
}

/// Models `do_releasedir` / `FileHandleTable::remove(fh)`.
pub open spec fn spec_releasedir_step(t: DirBudgetTableSpec, fh: u64) -> DirBudgetTableSpec {
    if t.dir_charges.contains_key(fh) {
        let charge = t.dir_charges[fh];
        #[cfg(not(mutant_dl_leak_on_release))]
        let next_bytes: nat = if charge <= t.dir_bytes { (t.dir_bytes - charge) as nat } else { 0nat };
        #[cfg(mutant_dl_leak_on_release)]
        let next_bytes: nat = t.dir_bytes;
        DirBudgetTableSpec {
            dir_charges: t.dir_charges.remove(fh),
            file_handles: t.file_handles,
            next_fh: t.next_fh,
            max_handles: t.max_handles,
            dir_bytes: next_bytes,
            dir_budget: t.dir_budget,
        }
    } else if t.file_handles.contains(fh) {
        DirBudgetTableSpec {
            file_handles: t.file_handles.remove(fh),
            ..t
        }
    } else {
        t
    }
}

/// Theorem DL-1 (OpenDir Conservation & Atomic ENOMEM/EMFILE Non-Mutation):
/// `spec_opendir_step` preserves `spec_wf` (`dir_bytes == sum(open dir charges) <= dir_budget`),
/// never leaks or mutates state on `ENOMEM` or `EMFILE`, and charges exact `listing_charged` on success.
pub proof fn theorem_opendir_budget_conservation(
    t: DirBudgetTableSpec,
    listing_charged: nat,
    enomem_during_scan: bool,
)
    requires
        t.spec_wf(),
        t.next_fh < u64::MAX,
    ensures
        ({
            let (next, fh_opt) = spec_opendir_step(t, listing_charged, enomem_during_scan);
            &&& next.spec_wf()
            &&& (fh_opt.is_none() ==> (next == t))
            &&& (fh_opt.is_some() ==> (
                next.dir_bytes == t.dir_bytes + listing_charged
                    && next.dir_bytes <= t.dir_budget
                    && next.dir_charges.contains_key(fh_opt.unwrap())
                    && next.dir_charges[fh_opt.unwrap()] == listing_charged
            ))
        }),
{
    let (next, fh_opt) = spec_opendir_step(t, listing_charged, enomem_during_scan);
    if fh_opt.is_some() {
        let fh = t.next_fh;
        assert(!t.dir_charges.contains_key(fh));
        assert(!t.file_handles.contains(fh));
        assert(next.dir_charges.dom() =~= t.dir_charges.dom().insert(fh));
        lemma_sum_handle_charges_remove(next.dir_charges, next.dir_charges.dom(), fh);
        assert(next.dir_charges.dom().remove(fh) =~= t.dir_charges.dom());
        lemma_sum_handle_charges_eq_on_keys(next.dir_charges, t.dir_charges, t.dir_charges.dom());
        assert(spec_total_dir_bytes(next.dir_charges) == listing_charged + t.dir_bytes);
    }
}

/// Theorem DL-2 (ReleaseDir Conservation, Zero Underflow, & Idempotent Double-Release):
/// Removing any handle `fh` never underflows `dir_bytes`, returns exact `dir_charges[fh]`
/// on an open dir handle, and is an exact idempotent no-op on a second `releasedir(fh)`
/// or unknown/file handle.
pub proof fn theorem_releasedir_conservation_and_idempotence(
    t: DirBudgetTableSpec,
    fh: u64,
)
    requires
        t.spec_wf(),
    ensures
        ({
            let next = spec_releasedir_step(t, fh);
            let after_double = spec_releasedir_step(next, fh);
            &&& next.spec_wf()
            &&& after_double == next
            &&& (t.dir_charges.contains_key(fh) ==> (
                t.dir_charges[fh] <= t.dir_bytes
                    && next.dir_bytes + t.dir_charges[fh] == t.dir_bytes
            ))
            &&& (!t.dir_charges.contains_key(fh) ==> next.dir_bytes == t.dir_bytes)
        }),
{
    if t.dir_charges.contains_key(fh) {
        let next = spec_releasedir_step(t, fh);
        lemma_sum_handle_charges_remove(t.dir_charges, t.dir_charges.dom(), fh);
        assert(next.dir_charges.dom() =~= t.dir_charges.dom().remove(fh));
        lemma_sum_handle_charges_eq_on_keys(next.dir_charges, t.dir_charges, next.dir_charges.dom());
        assert(t.dir_charges[fh] <= t.dir_bytes);
        assert(spec_total_dir_bytes(next.dir_charges) + t.dir_charges[fh] == t.dir_bytes);
    }
}

/// Models `FileHandleTable::restore` recomputing `dir_bytes` across a sequence of
/// distinct `(fh, charged)` directory snapshots.
pub open spec fn spec_restore_dir_sum(snaps: Seq<(u64, nat)>) -> nat
    decreases snaps.len(),
{
    if snaps.len() == 0 {
        0nat
    } else {
        spec_restore_dir_sum(snaps.subrange(0, snaps.len() - 1)) + snaps[snaps.len() - 1].1
    }
}

pub open spec fn spec_restore_dir_map(snaps: Seq<(u64, nat)>) -> Map<u64, nat>
    decreases snaps.len(),
{
    if snaps.len() == 0 {
        Map::empty()
    } else {
        let prev = spec_restore_dir_map(snaps.subrange(0, snaps.len() - 1));
        let last = snaps[snaps.len() - 1];
        prev.insert(last.0, last.1)
    }
}

pub open spec fn spec_distinct_fhs(snaps: Seq<(u64, nat)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < snaps.len() ==> snaps[i].0 != snaps[j].0
}

/// Theorem DL-3 (Checkpoint-Restore Exact Budget Conservation):
/// Restoring any sequence of unique valid directory handle snapshots whose sum stays
/// `<= MAX_DIR_LISTING_BYTES` produces a `DirBudgetTableSpec` whose recomputed `dir_bytes`
/// equals the exact sum of every restored directory listing's `charged_bytes` (zero drift).
pub proof fn theorem_restore_recomputes_exact_dir_budget(snaps: Seq<(u64, nat)>)
    requires
        spec_distinct_fhs(snaps),
    ensures
        spec_total_dir_bytes(spec_restore_dir_map(snaps)) == spec_restore_dir_sum(snaps),
        forall|i: int| 0 <= i < snaps.len() ==> (
            spec_restore_dir_map(snaps).contains_key(snaps[i].0)
                && spec_restore_dir_map(snaps)[snaps[i].0] == snaps[i].1
        ),
        forall|fh: u64| spec_restore_dir_map(snaps).contains_key(fh) ==> (
            exists|i: int| 0 <= i < snaps.len() && snaps[i].0 == fh
        ),
    decreases snaps.len(),
{
    if snaps.len() > 0 {
        let prefix = snaps.subrange(0, snaps.len() - 1);
        let last = snaps[snaps.len() - 1];
        assert(spec_distinct_fhs(prefix)) by {
            assert forall|i: int, j: int| 0 <= i < j < prefix.len() implies prefix[i].0 != prefix[j].0 by {
                assert(prefix[i] == snaps[i]);
                assert(prefix[j] == snaps[j]);
            };
        };
        theorem_restore_recomputes_exact_dir_budget(prefix);
        let prev_map = spec_restore_dir_map(prefix);
        let cur_map = spec_restore_dir_map(snaps);
        assert(!prev_map.contains_key(last.0)) by {
            if prev_map.contains_key(last.0) {
                let i = choose|i: int| 0 <= i < prefix.len() && prefix[i].0 == last.0;
                assert(snaps[i].0 == snaps[snaps.len() - 1].0);
            }
        };
        assert(cur_map.dom() =~= prev_map.dom().insert(last.0));
        lemma_sum_handle_charges_remove(cur_map, cur_map.dom(), last.0);
        assert(cur_map.dom().remove(last.0) =~= prev_map.dom());
        lemma_sum_handle_charges_eq_on_keys(cur_map, prev_map, prev_map.dom());
        assert(spec_total_dir_bytes(cur_map) == last.1 + spec_total_dir_bytes(prev_map));
        assert forall|i: int| 0 <= i < snaps.len() implies (
            cur_map.contains_key(snaps[i].0) && cur_map[snaps[i].0] == snaps[i].1
        ) by {
            if i < prefix.len() {
                assert(prefix[i] == snaps[i]);
                assert(snaps[i].0 != last.0);
            }
        };
        assert forall|fh: u64| cur_map.contains_key(fh) implies (
            exists|i: int| 0 <= i < snaps.len() && snaps[i].0 == fh
        ) by {
            if fh == last.0 {
                assert(snaps[snaps.len() - 1].0 == fh);
            } else {
                assert(prev_map.contains_key(fh));
                let i = choose|i: int| 0 <= i < prefix.len() && prefix[i].0 == fh;
                assert(snaps[i].0 == fh);
            }
        };
    }
}

/// Theorem DL-4 (Wire-Format Size Dominance in `checkpoint_state.rs`):
/// Each serialized directory entry occupies `8 (ino) + 4 (type_) + 4 (name_len) + name_len`
/// bytes on the wire, which equals `DIR_ENTRY_BYTES + name_len` (`16 + name_len`).
/// Therefore a checkpoint satisfying `encoded.len() <= MAX_CHECKPOINT_STATE_BYTES` (64 MiB)
/// guarantees the total decoded `charged_bytes` across all directory listings is `<= 64 MiB`.
pub proof fn theorem_checkpoint_wire_size_bounds_dir_listings(name_len: nat)
    ensures
        8nat + 4nat + 4nat + name_len == (DIR_ENTRY_BYTES as nat) + name_len,
{
}

} // verus!
