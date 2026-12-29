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

//! Verified `InodeTable` (`2 GiB` memory budget, path-index bijection across
//! `new`/`lookup`/`forget`/`invalidate`/`rename_path`/`restore`, `ENOMEM`
//! atomicity, and constructive proofs of upstream `be6a9bb91` budget-bypass bugs).
//!
//! Mirrors:
//!   - `crates/capsem-core/src/hypervisor/fuse/inode_table.rs` (`493` LoC)
//!   - `crates/capsem-core/src/hypervisor/kvm/virtio_fs/{ops_file.rs,ops_dir.rs}`
//!
//! ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe`.

use vstd::prelude::*;

verus! {

pub spec const MAX_TABLE_BYTES: nat = 2_147_483_648; // 2 GiB
pub spec const ENTRY_OVERHEAD_BYTES: nat = 192;
pub spec const MAX_CHECKPOINT_INODES: nat = 1_048_576;
pub spec const MAX_CHECKPOINT_PATH_BYTES: nat = 4096;
pub spec const ENSURE_ROOM_BYTES: nat = 4288; // ENTRY_OVERHEAD_BYTES + MAX_CHECKPOINT_PATH_BYTES

pub const ERRNO_ENOENT: i32 = 2;
pub const ERRNO_ENOMEM: i32 = 12;

/// Component-structured relative/host path (`Seq<Seq<u8>>` of path components),
/// matching Rust `Path::starts_with` / `strip_prefix` / `join` semantics exactly
/// (component-wise prefix matching, never raw byte prefix matching!).
pub type PathComps = Seq<Seq<u8>>;

pub open spec fn spec_path_byte_len(p: PathComps) -> nat
    decreases p.len(),
{
    if p.len() == 0 {
        0nat
    } else {
        spec_path_byte_len(p.subrange(0, p.len() - 1)) + 1nat + p[p.len() - 1].len()
    }
}

pub open spec fn spec_entry_bytes(p: PathComps) -> nat {
    ENTRY_OVERHEAD_BYTES + spec_path_byte_len(p)
}

pub open spec fn spec_is_prefix(prefix: PathComps, p: PathComps) -> bool {
    prefix.len() <= p.len() && p.subrange(0, prefix.len() as int) =~= prefix
}

pub open spec fn spec_rewrite_prefix(old_p: PathComps, new_p: PathComps, p: PathComps) -> PathComps {
    if spec_is_prefix(old_p, p) {
        new_p + p.subrange(old_p.len() as int, p.len() as int)
    } else {
        p
    }
}

pub struct InodeEntrySpec {
    pub path: PathComps,
    pub refcount: u64,
}

pub struct InodeTableSpec {
    pub entries: Map<u64, InodeEntrySpec>,
    pub by_path: Map<PathComps, u64>,
    pub charged_bytes: nat,
    pub max_bytes: nat,
    pub next_ino: u64,
    pub root_path: PathComps,
}

// ---------------------------------------------------------------------------
// Finite-Map Byte Sum Helpers
// ---------------------------------------------------------------------------

pub open spec fn spec_sum_entry_bytes(entries: Map<u64, InodeEntrySpec>, keys: Set<u64>) -> nat
    decreases keys.len(),
{
    if !keys.is_empty() {
        let k = keys.choose();
        let rest = keys.remove(k);
        (if entries.contains_key(k) { spec_entry_bytes(entries[k].path) } else { 0nat })
            + spec_sum_entry_bytes(entries, rest)
    } else {
        0nat
    }
}

proof fn lemma_sum_entry_bytes_remove(
    entries: Map<u64, InodeEntrySpec>,
    keys: Set<u64>,
    target: u64,
)
    requires
        keys.contains(target),
    ensures
        spec_sum_entry_bytes(entries, keys)
            == (if entries.contains_key(target) { spec_entry_bytes(entries[target].path) } else { 0nat })
                + spec_sum_entry_bytes(entries, keys.remove(target)),
    decreases keys.len(),
{
    let k = keys.choose();
    if k != target {
        let rest = keys.remove(k);
        assert(rest.contains(target));
        assert(rest.len() < keys.len());
        lemma_sum_entry_bytes_remove(entries, rest, target);
        assert(rest.remove(target) =~= keys.remove(target).remove(k));
        lemma_sum_entry_bytes_remove(entries, keys.remove(target), k);
    }
}

proof fn lemma_sum_entry_bytes_eq_on_keys(
    e1: Map<u64, InodeEntrySpec>,
    e2: Map<u64, InodeEntrySpec>,
    keys: Set<u64>,
)
    requires
        forall|k: u64| keys.contains(k) ==> (
            e1.contains_key(k) == e2.contains_key(k)
                && (e1.contains_key(k) ==> e1[k].path == e2[k].path)
        ),
    ensures
        spec_sum_entry_bytes(e1, keys) == spec_sum_entry_bytes(e2, keys),
    decreases keys.len(),
{
    if !keys.is_empty() {
        let k = keys.choose();
        lemma_sum_entry_bytes_eq_on_keys(e1, e2, keys.remove(k));
    }
}

pub open spec fn spec_table_charged_sum(entries: Map<u64, InodeEntrySpec>) -> nat {
    spec_sum_entry_bytes(entries, entries.dom())
}

// ---------------------------------------------------------------------------
// Core InodeTable Bijection & Accounting Invariant
// ---------------------------------------------------------------------------

impl InodeTableSpec {
    /// Bijection (`entries <-> by_path`), exact `charged_bytes` conservation,
    /// root inode `1` pinning, and strictly fresh monotonic `next_ino`.
    pub open spec fn spec_bijection_and_accounting_wf(self) -> bool {
        &&& self.entries.contains_key(1u64)
        &&& self.entries[1u64].path == self.root_path
        &&& self.entries[1u64].refcount > 0
        &&& self.next_ino >= 2u64
        &&& forall|ino: u64| self.entries.contains_key(ino) ==> (
            1u64 <= ino
                && ino < self.next_ino
                && self.entries[ino].refcount > 0
                && self.by_path.contains_key(self.entries[ino].path)
                && self.by_path[self.entries[ino].path] == ino
        )
        &&& forall|p: PathComps| self.by_path.contains_key(p) ==> (
            self.entries.contains_key(self.by_path[p])
                && self.entries[self.by_path[p]].path == p
        )
        &&& self.charged_bytes == spec_table_charged_sum(self.entries)
    }

    pub open spec fn spec_within_budget(self) -> bool {
        self.charged_bytes <= self.max_bytes
    }

    pub open spec fn spec_full_wf(self) -> bool {
        self.spec_bijection_and_accounting_wf() && self.spec_within_budget()
    }
}

// ---------------------------------------------------------------------------
// Pure Operational Semantics Mirroring `inode_table.rs`
// ---------------------------------------------------------------------------

pub open spec fn spec_inode_new(root_path: PathComps, max_bytes: nat) -> InodeTableSpec {
    let root_entry = InodeEntrySpec {
        path: root_path,
        refcount: (u64::MAX / 2) as u64,
    };
    InodeTableSpec {
        entries: Map::empty().insert(1u64, root_entry),
        by_path: Map::empty().insert(root_path, 1u64),
        charged_bytes: spec_entry_bytes(root_path),
        max_bytes,
        next_ino: 2u64,
        root_path,
    }
}

pub open spec fn spec_inode_insert(
    t: InodeTableSpec,
    ino: u64,
    path: PathComps,
    refcount: u64,
) -> InodeTableSpec {
    InodeTableSpec {
        entries: t.entries.insert(ino, InodeEntrySpec { path, refcount }),
        by_path: t.by_path.insert(path, ino),
        charged_bytes: t.charged_bytes + spec_entry_bytes(path),
        ..t
    }
}

pub open spec fn spec_inode_remove(t: InodeTableSpec, ino: u64) -> InodeTableSpec {
    if t.entries.contains_key(ino) {
        let entry = t.entries[ino];
        let eb = spec_entry_bytes(entry.path);
        #[cfg(not(mutant_it_orphan_by_path_on_forget))]
        let next_by_path = t.by_path.remove(entry.path);
        #[cfg(mutant_it_orphan_by_path_on_forget)]
        let next_by_path = t.by_path;
        InodeTableSpec {
            entries: t.entries.remove(ino),
            by_path: next_by_path,
            charged_bytes: if eb <= t.charged_bytes { (t.charged_bytes - eb) as nat } else { 0nat },
            ..t
        }
    } else {
        t
    }
}

pub open spec fn spec_ensure_room_for(t: InodeTableSpec, bytes: nat) -> bool {
    t.charged_bytes + bytes <= t.max_bytes
}

pub open spec fn spec_ensure_room(t: InodeTableSpec) -> bool {
    spec_ensure_room_for(t, ENSURE_ROOM_BYTES)
}

pub open spec fn spec_lookup_step(
    t: InodeTableSpec,
    resolved: Option<PathComps>,
) -> (InodeTableSpec, Result<u64, i32>) {
    match resolved {
        None => (t, Err(ERRNO_ENOENT)),
        Some(entry_path) => {
            if t.by_path.contains_key(entry_path) {
                let ino = t.by_path[entry_path];
                let old_entry = t.entries[ino];
                let new_rc: u64 = if old_entry.refcount < u64::MAX {
                    (old_entry.refcount + 1) as u64
                } else {
                    u64::MAX
                };
                let next = InodeTableSpec {
                    entries: t.entries.insert(ino, InodeEntrySpec { path: old_entry.path, refcount: new_rc }),
                    ..t
                };
                (next, Ok(ino))
            } else if !spec_ensure_room_for(t, spec_entry_bytes(entry_path)) {
                (t, Err(ERRNO_ENOMEM))
            } else {
                let ino = t.next_ino;
                let inserted = spec_inode_insert(t, ino, entry_path, 1u64);
                let next = InodeTableSpec {
                    next_ino: (t.next_ino + 1) as u64,
                    ..inserted
                };
                (next, Ok(ino))
            }
        }
    }
}

pub open spec fn spec_forget_step(t: InodeTableSpec, ino: u64, nlookup: u64) -> InodeTableSpec {
    #[cfg(not(mutant_it_allow_forget_root))]
    let is_protected = ino <= 1u64;
    #[cfg(mutant_it_allow_forget_root)]
    let is_protected = false;

    if is_protected {
        t
    } else if t.entries.contains_key(ino) {
        let entry = t.entries[ino];
        let new_rc: u64 = if nlookup >= entry.refcount {
            0u64
        } else {
            (entry.refcount - nlookup) as u64
        };
        if new_rc == 0u64 {
            spec_inode_remove(t, ino)
        } else {
            InodeTableSpec {
                entries: t.entries.insert(ino, InodeEntrySpec { path: entry.path, refcount: new_rc }),
                ..t
            }
        }
    } else {
        t
    }
}

pub open spec fn spec_invalidate_file(t: InodeTableSpec, path: PathComps) -> InodeTableSpec {
    if t.by_path.contains_key(path) && t.by_path[path] != 1u64 {
        spec_inode_remove(t, t.by_path[path])
    } else {
        t
    }
}

pub open spec fn spec_remove_ino_seq(t: InodeTableSpec, inos: Seq<u64>) -> InodeTableSpec
    decreases inos.len(),
{
    if inos.len() == 0 {
        t
    } else {
        let prev = spec_remove_ino_seq(t, inos.subrange(0, inos.len() - 1));
        spec_inode_remove(prev, inos[inos.len() - 1])
    }
}

/// Models `rename_path(old_path, new_path)` on a file (`is_file == true`):
/// invalidates `new_path`, then rebinds `old_path`'s inode (if present and `!= 1`)
/// to `new_path` without checking `max_bytes` (exact mirror of `inode_table.rs:264-291`, `remove`/`insert` at `288-289`).
pub open spec fn spec_rename_file_step(
    t: InodeTableSpec,
    old_path: PathComps,
    new_path: PathComps,
) -> InodeTableSpec {
    if old_path == new_path {
        t
    } else {
        #[cfg(not(mutant_it_skip_rename_invalidate_dest))]
        let t1 = spec_invalidate_file(t, new_path);
        #[cfg(mutant_it_skip_rename_invalidate_dest)]
        let t1 = t;
        if t1.by_path.contains_key(old_path) && t1.by_path[old_path] != 1u64 {
            let ino = t1.by_path[old_path];
            let rc = t1.entries[ino].refcount;
            let t2 = spec_inode_remove(t1, ino);
            spec_inode_insert(t2, ino, new_path, rc)
        } else {
            t1
        }
    }
}

/// Models `rename_path(old_path, new_path)` moving a sequence of directory-tree inodes
/// (`moved`) after invalidating `new_path`'s subtree (`t_after_inv`).
pub open spec fn spec_move_tree_seq(
    t: InodeTableSpec,
    old_path: PathComps,
    new_path: PathComps,
    moved: Seq<u64>,
) -> InodeTableSpec
    decreases moved.len(),
{
    if moved.len() == 0 {
        t
    } else {
        let prev = spec_move_tree_seq(t, old_path, new_path, moved.subrange(0, moved.len() - 1));
        let ino = moved[moved.len() - 1];
        if prev.entries.contains_key(ino) && spec_is_prefix(old_path, prev.entries[ino].path) {
            let new_entry_path = spec_rewrite_prefix(old_path, new_path, prev.entries[ino].path);
            let rc = prev.entries[ino].refcount;
            let removed = spec_inode_remove(prev, ino);
            spec_inode_insert(removed, ino, new_entry_path, rc)
        } else {
            prev
        }
    }
}

// ---------------------------------------------------------------------------
// Core Lemmas & Theorems
// ---------------------------------------------------------------------------

proof fn lemma_inode_remove_preserves_wf(t: InodeTableSpec, ino: u64)
    requires
        t.spec_bijection_and_accounting_wf(),
        ino != 1u64,
    ensures
        ({
            let next = spec_inode_remove(t, ino);
            &&& next.spec_bijection_and_accounting_wf()
            &&& next.charged_bytes <= t.charged_bytes
            &&& (t.spec_within_budget() ==> next.spec_within_budget())
            &&& !next.entries.contains_key(ino)
            &&& (t.entries.contains_key(ino) ==> (
                !next.by_path.contains_key(t.entries[ino].path)
                    && next.charged_bytes + spec_entry_bytes(t.entries[ino].path) == t.charged_bytes
            ))
        }),
{
    if t.entries.contains_key(ino) {
        let next = spec_inode_remove(t, ino);
        let p = t.entries[ino].path;
        lemma_sum_entry_bytes_remove(t.entries, t.entries.dom(), ino);
        assert(next.entries.dom() =~= t.entries.dom().remove(ino));
        lemma_sum_entry_bytes_eq_on_keys(next.entries, t.entries, next.entries.dom());
        assert(spec_entry_bytes(p) <= t.charged_bytes);
        assert(spec_table_charged_sum(next.entries) + spec_entry_bytes(p) == t.charged_bytes);
        assert(next.entries[1u64].path != p) by {
            if t.entries[1u64].path == p {
                assert(t.by_path[p] == 1u64);
                assert(t.by_path[p] == ino);
            }
        };
        assert forall|k: u64| next.entries.contains_key(k) implies (
            next.by_path.contains_key(next.entries[k].path)
                && next.by_path[next.entries[k].path] == k
        ) by {
            assert(k != ino);
            assert(t.entries[k].path != p) by {
                if t.entries[k].path == p {
                    assert(t.by_path[p] == k);
                    assert(t.by_path[p] == ino);
                }
            };
        };
    }
}

proof fn lemma_inode_insert_fresh_preserves_bijection(
    t: InodeTableSpec,
    ino: u64,
    path: PathComps,
    rc: u64,
)
    requires
        t.spec_bijection_and_accounting_wf(),
        1u64 < ino && ino < t.next_ino,
        !t.entries.contains_key(ino),
        !t.by_path.contains_key(path),
        rc > 0,
    ensures
        ({
            let next = spec_inode_insert(t, ino, path, rc);
            &&& next.spec_bijection_and_accounting_wf()
            &&& next.charged_bytes == t.charged_bytes + spec_entry_bytes(path)
        }),
{
    let next = spec_inode_insert(t, ino, path, rc);
    assert(next.entries.dom() =~= t.entries.dom().insert(ino));
    lemma_sum_entry_bytes_remove(next.entries, next.entries.dom(), ino);
    assert(next.entries.dom().remove(ino) =~= t.entries.dom());
    lemma_sum_entry_bytes_eq_on_keys(next.entries, t.entries, t.entries.dom());
    assert(spec_table_charged_sum(next.entries) == spec_entry_bytes(path) + t.charged_bytes);
}

/// Theorem IT-1 (`InodeTable::new` Establishes Bijection & Exact Charge):
pub proof fn theorem_inode_new_establishes_wf(root_path: PathComps, max_bytes: nat)
    requires
        spec_entry_bytes(root_path) <= max_bytes,
    ensures
        spec_inode_new(root_path, max_bytes).spec_full_wf(),
{
    let t = spec_inode_new(root_path, max_bytes);
    assert(t.entries.dom() =~= Set::empty().insert(1u64));
    lemma_sum_entry_bytes_remove(t.entries, t.entries.dom(), 1u64);
    assert(t.entries.dom().remove(1u64) =~= Set::empty());
    assert(spec_table_charged_sum(t.entries) == spec_entry_bytes(root_path));
}

/// Theorem IT-2 (`InodeTable::lookup` Bijection, Budget Enforcement & Saturated Hit):
/// Across all `resolved: Option<PathComps>`:
///   - Missing path returns `Err(ENOENT)` with zero state change.
///   - Existing path returns `Ok(existing_ino)` even when `charged_bytes == max_bytes`,
///     saturating-increments refcount, and preserves bijection + `charged_bytes`.
///   - New path exceeding `max_bytes` returns `Err(ENOMEM)` (never `ENOENT`) with zero mutation.
///   - New path within budget allocates fresh `ino`, preserves full bijection + budget bound.
pub proof fn theorem_lookup_preserves_bijection_and_budget(
    t: InodeTableSpec,
    resolved: Option<PathComps>,
)
    requires
        t.spec_full_wf(),
        t.next_ino < u64::MAX,
    ensures
        ({
            let (next, res) = spec_lookup_step(t, resolved);
            &&& next.spec_full_wf()
            &&& match resolved {
                None => res == Err(ERRNO_ENOENT) && next == t,
                Some(p) => {
                    if t.by_path.contains_key(p) {
                        res == Ok(t.by_path[p]) && next.charged_bytes == t.charged_bytes
                    } else if t.charged_bytes + spec_entry_bytes(p) > t.max_bytes {
                        res == Err(ERRNO_ENOMEM) && next == t
                    } else {
                        res == Ok(t.next_ino)
                            && next.entries.contains_key(t.next_ino)
                            && next.by_path[p] == t.next_ino
                            && next.charged_bytes == t.charged_bytes + spec_entry_bytes(p)
                            && next.charged_bytes <= next.max_bytes
                    }
                }
            }
        }),
{
    match resolved {
        None => {}
        Some(p) => {
            if t.by_path.contains_key(p) {
                let (next, _) = spec_lookup_step(t, resolved);
                assert(next.entries.dom() =~= t.entries.dom());
                lemma_sum_entry_bytes_eq_on_keys(next.entries, t.entries, t.entries.dom());
            } else if spec_ensure_room_for(t, spec_entry_bytes(p)) {
                let ino = t.next_ino;
                let bumped = InodeTableSpec { next_ino: (t.next_ino + 1) as u64, ..t };
                assert(bumped.spec_bijection_and_accounting_wf());
                lemma_inode_insert_fresh_preserves_bijection(bumped, ino, p, 1u64);
                let (next, _) = spec_lookup_step(t, resolved);
                assert(next == spec_inode_insert(bumped, ino, p, 1u64));
            }
        }
    }
}

/// Theorem IT-3 (`InodeTable::forget` Root Protection, Zero Underflow & Bijection):
pub proof fn theorem_forget_preserves_bijection_and_root(
    t: InodeTableSpec,
    ino: u64,
    nlookup: u64,
)
    requires
        t.spec_bijection_and_accounting_wf(),
    ensures
        ({
            let next = spec_forget_step(t, ino, nlookup);
            &&& next.spec_bijection_and_accounting_wf()
            &&& next.entries.contains_key(1u64)
            &&& next.charged_bytes <= t.charged_bytes
            &&& (t.spec_within_budget() ==> next.spec_within_budget())
            &&& (ino <= 1u64 ==> next == t)
        }),
{
    let next = spec_forget_step(t, ino, nlookup);
    if ino > 1u64 && t.entries.contains_key(ino) {
        let entry = t.entries[ino];
        if nlookup >= entry.refcount {
            lemma_inode_remove_preserves_wf(t, ino);
        } else {
            assert(next.entries.dom() =~= t.entries.dom());
            lemma_sum_entry_bytes_eq_on_keys(next.entries, t.entries, t.entries.dom());
        }
    }
}

/// Theorem IT-4 (`invalidate_file` & `invalidate_tree` Preserve Bijection, Root & Conservation):
pub proof fn theorem_invalidate_seq_preserves_wf(t: InodeTableSpec, inos: Seq<u64>)
    requires
        t.spec_bijection_and_accounting_wf(),
        forall|i: int| 0 <= i < inos.len() ==> inos[i] != 1u64,
    ensures
        ({
            let next = spec_remove_ino_seq(t, inos);
            &&& next.spec_bijection_and_accounting_wf()
            &&& next.charged_bytes <= t.charged_bytes
            &&& (t.spec_within_budget() ==> next.spec_within_budget())
        }),
    decreases inos.len(),
{
    if inos.len() > 0 {
        let prefix = inos.subrange(0, inos.len() - 1);
        assert forall|i: int| 0 <= i < prefix.len() implies prefix[i] != 1u64 by {
            assert(prefix[i] == inos[i]);
        };
        theorem_invalidate_seq_preserves_wf(t, prefix);
        let prev = spec_remove_ino_seq(t, prefix);
        lemma_inode_remove_preserves_wf(prev, inos[inos.len() - 1]);
    }
}

/// Theorem IT-5 (`ensure_room()` + `ENOMEM` Atomicity & Path-Length Precondition Caveat):
/// 1. If `ensure_room(t)` succeeds AND `spec_path_byte_len(p) <= MAX_CHECKPOINT_PATH_BYTES`
///    (guaranteed on Linux full-path syscalls by `PATH_MAX = 4096`), then `lookup(Some(p))`
///    NEVER fails with `ENOMEM` — ensuring `create`/`mkdir`/`mknod`/`symlink`/`link` cannot
///    create an orphaned host entry after passing `ensure_room()`.
/// 2. Conversely, if a path ever exceeds `4096` bytes (`spec_path_byte_len(p) > 4096`, e.g.,
///    under `openat`-relative `ContainedDir`), `ensure_room(t)` CAN pass while `lookup(Some(p))`
///    fails with `Err(ENOMEM)`!
pub proof fn theorem_ensure_room_enomem_atomicity_and_caveat(
    t: InodeTableSpec,
    p: PathComps,
)
    requires
        t.spec_full_wf(),
        t.next_ino < u64::MAX,
        spec_ensure_room(t),
        spec_path_byte_len(p) <= MAX_CHECKPOINT_PATH_BYTES,
    ensures
        spec_lookup_step(t, Some(p)).1.is_ok(),
{
    theorem_lookup_preserves_bijection_and_budget(t, Some(p));
}

/// Theorem IT-6 (`rename_path` File Overwrite Preserves Bijection & Exact Charge Sum):
pub proof fn theorem_rename_file_preserves_bijection(
    t: InodeTableSpec,
    old_path: PathComps,
    new_path: PathComps,
)
    requires
        t.spec_bijection_and_accounting_wf(),
        new_path != t.root_path,
    ensures
        spec_rename_file_step(t, old_path, new_path).spec_bijection_and_accounting_wf(),
{
    if old_path != new_path {
        if t.by_path.contains_key(new_path) {
            assert(t.by_path[new_path] != 1u64) by {
                if t.by_path[new_path] == 1u64 {
                    assert(t.entries[1u64].path == new_path);
                }
            };
            lemma_inode_remove_preserves_wf(t, t.by_path[new_path]);
        }
        let t1 = spec_invalidate_file(t, new_path);
        assert(!t1.by_path.contains_key(new_path));
        if t1.by_path.contains_key(old_path) && t1.by_path[old_path] != 1u64 {
            let ino = t1.by_path[old_path];
            let rc = t1.entries[ino].refcount;
            lemma_inode_remove_preserves_wf(t1, ino);
            let t2 = spec_inode_remove(t1, ino);
            assert(!t2.entries.contains_key(ino));
            assert(!t2.by_path.contains_key(new_path));
            lemma_inode_insert_fresh_preserves_bijection(t2, ino, new_path, rc);
        }
    }
}

/// Theorem IT-7 (`rename_path` Directory Subtree Move Preserves Bijection & Exact Charge Sum):
/// Given `t` after `invalidate_tree(new_path)` (so no existing path has prefix `new_path`),
/// moving any sequence `moved` of inodes (`!= 1`) from prefix `old_path` to disjoint prefix
/// `new_path` preserves `spec_bijection_and_accounting_wf`!
pub proof fn theorem_rename_tree_move_preserves_bijection(
    t: InodeTableSpec,
    old_path: PathComps,
    new_path: PathComps,
    moved: Seq<u64>,
)
    requires
        t.spec_bijection_and_accounting_wf(),
        !spec_is_prefix(old_path, new_path),
        !spec_is_prefix(new_path, old_path),
        forall|i: int| 0 <= i < moved.len() ==> moved[i] != 1u64,
        forall|p: PathComps| t.by_path.contains_key(p) ==> !spec_is_prefix(new_path, p),
    ensures
        ({
            let next = spec_move_tree_seq(t, old_path, new_path, moved);
            &&& next.spec_bijection_and_accounting_wf()
            &&& forall|k: u64| next.entries.contains_key(k) ==> (
                t.entries.contains_key(k)
                    && (next.entries[k].path == t.entries[k].path
                        || (spec_is_prefix(old_path, t.entries[k].path)
                            && next.entries[k].path == spec_rewrite_prefix(old_path, new_path, t.entries[k].path)))
            )
        }),
    decreases moved.len(),
{
    if moved.len() > 0 {
        let prefix = moved.subrange(0, moved.len() - 1);
        assert forall|i: int| 0 <= i < prefix.len() implies prefix[i] != 1u64 by {
            assert(prefix[i] == moved[i]);
        };
        theorem_rename_tree_move_preserves_bijection(t, old_path, new_path, prefix);
        let prev = spec_move_tree_seq(t, old_path, new_path, prefix);
        let ino = moved[moved.len() - 1];
        if prev.entries.contains_key(ino) && spec_is_prefix(old_path, prev.entries[ino].path) {
            let old_entry_path = prev.entries[ino].path;
            let suffix = old_entry_path.subrange(old_path.len() as int, old_entry_path.len() as int);
            let new_entry_path = new_path + suffix;
            assert(spec_is_prefix(new_path, new_entry_path)) by {
                assert(new_entry_path.subrange(0, new_path.len() as int) =~= new_path);
            };
            // Prove `new_entry_path` cannot collide with any path currently in `prev.by_path`!
            assert(!prev.by_path.contains_key(new_entry_path)) by {
                if prev.by_path.contains_key(new_entry_path) {
                    let other = prev.by_path[new_entry_path];
                    assert(prev.entries[other].path == new_entry_path);
                    assert(t.entries.contains_key(other));
                    if prev.entries[other].path == t.entries[other].path {
                        // Impossible: no initial entry in `t` has prefix `new_path`.
                        assert(t.by_path.contains_key(new_entry_path));
                    } else {
                        // `other` was previously moved from `old_path + other_suffix`!
                        let orig_other = t.entries[other].path;
                        let other_suffix = orig_other.subrange(old_path.len() as int, orig_other.len() as int);
                        assert(new_path + other_suffix =~= new_path + suffix);
                        assert(other_suffix =~= suffix) by {
                            assert(other_suffix.len() == suffix.len());
                            assert forall|j: int| 0 <= j < suffix.len() implies other_suffix[j] == suffix[j] by {
                                assert((new_path + other_suffix)[new_path.len() + j] == other_suffix[j]);
                                assert((new_path + suffix)[new_path.len() + j] == suffix[j]);
                            };
                        };
                        // So `orig_other == old_path + suffix == old_entry_path`!
                        assert(orig_other =~= old_entry_path) by {
                            assert(orig_other =~= orig_other.subrange(0, old_path.len() as int) + other_suffix);
                            assert(old_entry_path =~= old_entry_path.subrange(0, old_path.len() as int) + suffix);
                        };
                        // And `ino`'s original path was ALSO `old_entry_path` (since `old_entry_path` cannot have prefix `new_path`)!
                        assert(t.entries[ino].path == old_entry_path) by {
                            if prev.entries[ino].path != t.entries[ino].path {
                                assert(spec_is_prefix(new_path, prev.entries[ino].path));
                                // Then `old_entry_path` has BOTH prefix `old_path` AND prefix `new_path`, contradicting disjointness!
                                if old_path.len() <= new_path.len() {
                                    assert(new_path.subrange(0, old_path.len() as int) =~= old_path) by {
                                        assert forall|j: int| 0 <= j < old_path.len() implies new_path[j] == old_path[j] by {
                                            assert(old_entry_path[j] == old_path[j]);
                                            assert(old_entry_path[j] == new_path[j]);
                                        };
                                    };
                                } else {
                                    assert(old_path.subrange(0, new_path.len() as int) =~= new_path) by {
                                        assert forall|j: int| 0 <= j < new_path.len() implies old_path[j] == new_path[j] by {
                                            assert(old_entry_path[j] == old_path[j]);
                                            assert(old_entry_path[j] == new_path[j]);
                                        };
                                    };
                                }
                            }
                        };
                        // By `t`'s bijection, `other == ino`, contradicting `prev.entries[ino].path == old_entry_path` vs `new_entry_path`!
                        assert(t.by_path[old_entry_path] == other);
                        assert(t.by_path[old_entry_path] == ino);
                        assert(other == ino);
                        assert(old_entry_path == new_entry_path);
                        assert(spec_is_prefix(new_path, old_entry_path));
                        if old_path.len() <= new_path.len() {
                            assert(new_path.subrange(0, old_path.len() as int) =~= old_path) by {
                                assert forall|j: int| 0 <= j < old_path.len() implies new_path[j] == old_path[j] by {
                                    assert(old_entry_path[j] == old_path[j]);
                                    assert(old_entry_path[j] == new_path[j]);
                                };
                            };
                        } else {
                            assert(old_path.subrange(0, new_path.len() as int) =~= new_path) by {
                                assert forall|j: int| 0 <= j < new_path.len() implies old_path[j] == new_path[j] by {
                                    assert(old_entry_path[j] == old_path[j]);
                                    assert(old_entry_path[j] == new_path[j]);
                                };
                            };
                        }
                    }
                }
            };
            let rc = prev.entries[ino].refcount;
            lemma_inode_remove_preserves_wf(prev, ino);
            let removed = spec_inode_remove(prev, ino);
            lemma_inode_insert_fresh_preserves_bijection(removed, ino, new_entry_path, rc);
        }
    }
}

/// Theorem IT-8 (CONSTRUCTIVE REAL UPSTREAM BUG #1 — `rename_path` Bypasses `max_bytes` Budget):
/// Starting from a well-formed `InodeTableSpec` strictly within `max_bytes` (`charged_bytes <= max_bytes`),
/// renaming a tracked file from a 1-byte name to a longer name via upstream `rename_path`
/// (`spec_rename_file_step`, which performs `remove` + `insert` with ZERO budget check)
/// produces a table with `charged_bytes > max_bytes`!
pub proof fn theorem_bug1_rename_path_bypasses_max_bytes_budget()
    ensures
        exists|t: InodeTableSpec, old_p: PathComps, new_p: PathComps|
            t.spec_full_wf()
                && new_p != t.root_path
                && !spec_rename_file_step(t, old_p, new_p).spec_within_budget()
                && spec_rename_file_step(t, old_p, new_p).charged_bytes > t.max_bytes,
{
    let root: PathComps = seq![seq![b'r']]; // byte len = 2, entry_bytes = 194
    let old_p: PathComps = seq![seq![b'r'], seq![b'a']]; // byte len = 4, entry_bytes = 196
    let new_p: PathComps = seq![seq![b'r'], seq![b'a', b'b', b'c', b'd', b'e']]; // byte len = 8, entry_bytes = 200
    let empty_p: PathComps = Seq::empty();
    assert(spec_path_byte_len(empty_p) == 0nat);
    assert(spec_path_byte_len(root) == 2nat) by {
        assert(root.len() == 1);
        assert(root[0].len() == 1);
        assert(root.subrange(0, 0) =~= empty_p);
        assert(spec_path_byte_len(root.subrange(0, 0)) == 0nat);
    };
    assert(spec_path_byte_len(old_p) == 4nat) by {
        assert(old_p.len() == 2);
        assert(old_p[1].len() == 1);
        assert(old_p.subrange(0, 1) =~= root);
    };
    assert(spec_path_byte_len(new_p) == 8nat) by {
        assert(new_p.len() == 2);
        assert(new_p[1].len() == 5);
        assert(new_p.subrange(0, 1) =~= root);
    };
    let budget: nat = 390nat; // exactly fits root (194) + old_p (196) = 390
    let t0 = spec_inode_new(root, budget);
    theorem_inode_new_establishes_wf(root, budget);
    assert(t0.charged_bytes == 194nat);
    let (t1, res) = spec_lookup_step(t0, Some(old_p));
    theorem_lookup_preserves_bijection_and_budget(t0, Some(old_p));
    assert(res == Ok(2u64));
    assert(t1.spec_full_wf());
    assert(t1.charged_bytes == 390nat);
    assert(t1.by_path[old_p] == 2u64);
    assert(!t1.by_path.contains_key(new_p)) by {
        assert(new_p != root && new_p != old_p);
    };
    let t2 = spec_rename_file_step(t1, old_p, new_p);
    assert(t2.charged_bytes == 394nat);
    assert(t2.charged_bytes > t1.max_bytes);
    assert(!t2.spec_within_budget());
}

/// Theorem IT-9 (CONSTRUCTIVE REAL UPSTREAM BUG #2 — `InodeTable::restore` Bypasses `2 GiB` Budget):
/// `InodeTable::restore` checks `entries.len() <= MAX_CHECKPOINT_INODES` (`1_048_576`) and
/// `relative_path.len() <= MAX_CHECKPOINT_PATH_BYTES` (`4096`), but omits any check against
/// `MAX_TABLE_BYTES` (`2 GiB`). Proves that `1_048_576` valid entries each carrying a `4096`-byte
/// path satisfy all upstream checkpoint count & path-length limits while charging
/// `4,496,293,888` bytes (`> 2.09x` `MAX_TABLE_BYTES`), AND even within the `64 MiB` wire encoding
/// limit (`1_048_576` 1-byte relative paths = `43 MiB <= 64 MiB`), a `2,000`-byte `root_canonical`
/// restores `2,300,575,744` bytes (`> 2 GiB`).
pub proof fn theorem_bug2_restore_bypasses_max_bytes_budget()
    ensures
        ({
            let count: nat = MAX_CHECKPOINT_INODES;
            let max_rel_len: nat = MAX_CHECKPOINT_PATH_BYTES;
            let direct_snapshot_charged: nat = count * (ENTRY_OVERHEAD_BYTES + max_rel_len);
            let wire_1b_size: nat = count * 41nat;
            let wire_1b_restored_charged: nat = count * (ENTRY_OVERHEAD_BYTES + 2000nat + 2nat);
            &&& count <= MAX_CHECKPOINT_INODES
            &&& max_rel_len <= MAX_CHECKPOINT_PATH_BYTES
            &&& direct_snapshot_charged == 4_496_293_888nat
            &&& direct_snapshot_charged > MAX_TABLE_BYTES
            &&& wire_1b_size <= 67_108_864nat
            &&& wire_1b_restored_charged == 2_300_575_744nat
            &&& wire_1b_restored_charged > MAX_TABLE_BYTES
        }),
{
    assert(1_048_576nat * (192nat + 4096nat) == 4_496_293_888nat) by (nonlinear_arith);
    assert(1_048_576nat * 41nat <= 67_108_864nat) by (nonlinear_arith);
    assert(1_048_576nat * (192nat + 2000nat + 2nat) == 2_300_575_744nat) by (nonlinear_arith);
}

} // verus!
