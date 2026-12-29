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

//! Slice 8C (Pilot C-08): Inductive `FsMonitor` Welder-`CORE` Bounded-Buffer &
//! `defer_overflow` Reconciliation Convergence Proof + `ctime` Anti-Forgery + `.env` Guard
//! (`crates/capsem-core/src/fs_monitor.rs`, Citadel guard `test_fs_monitor_has_no_exclusions.py`).
//!
//! ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe` in this file.

use vstd::prelude::*;
use crate::spec::*;
use crate::syscall_tcb::*;
use crate::contained_ops::*;

verus! {

// ============================================================================
// 1. `SnapshotEntry` Equality, `touch -r` Anti-Forgery, & Adaptive Cadence
// ============================================================================

pub fn file_kind_eq(a: FileKind, b: FileKind) -> (eq: bool)
    ensures eq == (a == b),
{
    match (a, b) {
        (FileKind::File, FileKind::File) => true,
        (FileKind::Dir, FileKind::Dir) => true,
        (FileKind::Symlink, FileKind::Symlink) => true,
        (FileKind::Other, FileKind::Other) => true,
        _ => false,
    }
}

pub fn file_action_eq(a: FileAction, b: FileAction) -> (eq: bool)
    ensures eq == (a == b),
{
    match (a, b) {
        (FileAction::Created, FileAction::Created) => true,
        (FileAction::Modified, FileAction::Modified) => true,
        (FileAction::Deleted, FileAction::Deleted) => true,
        (FileAction::Overflow, FileAction::Overflow) => true,
        _ => false,
    }
}

/// Executable `SnapshotEntry` comparison (`fs_monitor.rs:110-118`).
///
/// Seeded mutant `mutant_omit_ctime_check` (M6): omits `changed_secs`/`changed_nanos` (`ctime`),
/// re-opening the `touch -r` mtime forgery blind spot!
pub fn snapshot_entry_eq(a: &SnapshotEntry, b: &SnapshotEntry) -> (eq: bool)
    ensures
        #[cfg(not(mutant_omit_ctime_check))]
        (eq <==> spec_snapshot_eq(*a, *b)),
{
    file_kind_eq(a.kind, b.kind)
        && a.len == b.len
        && a.modified_secs == b.modified_secs
        && a.modified_nanos == b.modified_nanos
        && {
            #[cfg(not(mutant_omit_ctime_check))]
            { a.changed_secs == b.changed_secs && a.changed_nanos == b.changed_nanos }
            #[cfg(mutant_omit_ctime_check)]
            { true }
        }
        && a.ino == b.ino
}

pub fn entry_size(e: &SnapshotEntry) -> (sz: Option<u64>)
    ensures sz == spec_entry_size(*e),
{
    match e.kind {
        FileKind::File | FileKind::Other => Some(e.len),
        FileKind::Dir | FileKind::Symlink => None,
    }
}

/// Theorem 8C-1 (`touch -r` Mtime-Forgery & Atomic-Swap Detection, `fs_monitor.rs:105-109`):
/// Even if an attacker rewrites a file in place to the exact same byte length (`len`) and
/// restores `mtime` via `utimes`/`touch -r`, any advance in kernel `ctime` (`changed`) OR
/// inode replacement (`ino`) is strictly detected as `FileAction::Modified`.
pub fn detect_mtime_forgery_witness(
    before: &SnapshotEntry,
    after: &SnapshotEntry,
    path: u64,
) -> (ev: Option<QueuedEvent>)
    requires
        before.kind == after.kind,
        before.len == after.len,
        before.modified_secs == after.modified_secs,
        before.modified_nanos == after.modified_nanos,
        (before.changed_secs != after.changed_secs
            || before.changed_nanos != after.changed_nanos
            || before.ino != after.ino),
    ensures
        ev == Some(QueuedEvent {
            path,
            action: FileAction::Modified,
            kind: after.kind,
            size: spec_entry_size(*after),
        }),
        ev == spec_expected_event(Some(*before), Some(*after), path),
{
    if !snapshot_entry_eq(before, after) {
        Some(QueuedEvent {
            path,
            action: FileAction::Modified,
            kind: after.kind,
            size: entry_size(after),
        })
    } else {
        None
    }
}

/// Mirrors `poll_interval_for_scan` (`fs_monitor.rs:62-67`): 10x scan duty cycle clamped to `[500, 10_000]` ms.
pub fn poll_interval_for_scan_ms(scan_ms: u64) -> (interval_ms: u64)
    ensures
        POLL_INTERVAL_MIN_MS <= interval_ms <= POLL_INTERVAL_MAX_MS,
        (scan_ms <= POLL_INTERVAL_MAX_MS / POLL_SCAN_DUTY_CYCLE
            && scan_ms * POLL_SCAN_DUTY_CYCLE >= POLL_INTERVAL_MIN_MS)
            ==> interval_ms == scan_ms * POLL_SCAN_DUTY_CYCLE,
{
    let scaled = if scan_ms <= u64::MAX / POLL_SCAN_DUTY_CYCLE {
        scan_ms * POLL_SCAN_DUTY_CYCLE
    } else {
        u64::MAX
    };
    if scaled < POLL_INTERVAL_MIN_MS {
        POLL_INTERVAL_MIN_MS
    } else if scaled > POLL_INTERVAL_MAX_MS {
        POLL_INTERVAL_MAX_MS
    } else {
        scaled
    }
}

/// Mirrors `FsMonitor::broker_env_file_credentials` (`fs_monitor.rs:492-510`):
/// Proves that `.env` credential brokering NEVER reads Deleted events, Symlinks, Directories,
/// FIFOs, or files larger than `MAX_ENV_BYTES` (`1 MiB`), and opens strictly via `ContainedDir`!
pub fn broker_env_open_guarded(
    workspace: &ContainedDir,
    event: &QueuedEvent,
    parent_rel: &Vec<RawName>,
    leaf_name: RawName,
    is_env_name: bool,
    file_byte_len: u64,
    fs_trace: Ghost<Seq<FsState>>,
) -> (res: Option<ContainedFile>)
    requires
        fs_trace@.len() == parent_rel@.len() + 1,
        fs_well_formed(fs_trace@[0]),
        dir_contained(fs_trace@[0], *workspace),
        forall|t: int| 0 <= t < parent_rel@.len() ==>
            adversarial_step(#[trigger] fs_trace@[t], fs_trace@[t + 1]),
    ensures
        match res {
            Some(file) =>
                event.action != FileAction::Deleted
                && event.kind == FileKind::File
                && is_env_name
                && file_byte_len <= MAX_ENV_BYTES
                && file_contained_regular(fs_trace@[parent_rel@.len() as int], file),
            None => true,
        },
{
    if file_action_eq(event.action, FileAction::Deleted)
        || !file_kind_eq(event.kind, FileKind::File)
        || !is_env_name
    {
        return None;
    }
    let parent_dir = match walk_under_adversary(workspace, parent_rel, fs_trace) {
        Ok(d) => d,
        Err(_) => return None,
    };
    let last_fs: Ghost<FsState> = Ghost(fs_trace@[parent_rel@.len() as int]);
    proof {
        lemma_trace_preserves_well_formed(fs_trace@, parent_rel@.len() as int);
    }
    let file = match open_direct_regular_file(last_fs, &parent_dir, leaf_name, false, false) {
        Ok(f) => f,
        Err(_) => return None,
    };
    if file_byte_len > MAX_ENV_BYTES {
        return None;
    }
    Some(file)
}

// ============================================================================
// 2. `reconciliation_events` & `defer_overflow` (`fs_monitor.rs:178-261`)
// ============================================================================

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct IndexedEvent {
    pub universe_idx: usize,
    pub event: QueuedEvent,
}

/// Computes `reconciliation_events` (`fs_monitor.rs:178-212`) over sorted path `universe`,
/// recording ZERO path exclusions (semantic counterpart to Citadel `test_fs_monitor_has_no_exclusions.py`).
pub fn reconciliation_events_indexed(
    universe: &Vec<u64>,
    previous: &Vec<Option<SnapshotEntry>>,
    current: &Vec<Option<SnapshotEntry>>,
) -> (out: (Vec<QueuedEvent>, Ghost<Seq<usize>>))
    requires
        strictly_sorted(universe@),
        previous@.len() == universe@.len(),
        current@.len() == universe@.len(),
    ensures
        out.0@ == spec_reconciliation_prefix(universe@, previous@, current@, universe@.len() as int),
        out.0@.len() == spec_diff_count(previous@, current@, universe@.len() as int),
        out.1@.len() == out.0@.len(),
        forall|k: int| 0 <= k < out.1@.len() ==> (
            (#[trigger] out.1@[k]) < universe@.len()
            && out.0@[k].path == universe@[out.1@[k] as int]
            && Some(out.0@[k]) == spec_expected_event(
                previous@[out.1@[k] as int],
                current@[out.1@[k] as int],
                universe@[out.1@[k] as int],
            )
        ),
        forall|a: int, b: int| 0 <= a < b < out.1@.len() ==> out.1@[a] < out.1@[b],
        forall|idx: int| 0 <= idx < universe@.len() ==> (
            spec_expected_event(previous@[idx], current@[idx], universe@[idx]).is_some()
            <==> exists|k: int| 0 <= k < out.1@.len() && out.1@[k] == idx
        ),
{
    let mut events: Vec<QueuedEvent> = Vec::new();
    let ghost mut idxs: Seq<usize> = Seq::empty();
    let n = universe.len();
    let mut i: usize = 0;

    while i < n
        invariant
            i <= n,
            n == universe@.len(),
            strictly_sorted(universe@),
            previous@.len() == n,
            current@.len() == n,
            events@ == spec_reconciliation_prefix(universe@, previous@, current@, i as int),
            events@.len() == spec_diff_count(previous@, current@, i as int),
            idxs.len() == events@.len(),
            forall|k: int| 0 <= k < idxs.len() ==> (
                (#[trigger] idxs[k]) < i
                && events@[k].path == universe@[idxs[k] as int]
                && Some(events@[k]) == spec_expected_event(
                    previous@[idxs[k] as int],
                    current@[idxs[k] as int],
                    universe@[idxs[k] as int],
                )
            ),
            forall|a: int, b: int| 0 <= a < b < idxs.len() ==> idxs[a] < idxs[b],
            forall|idx: int| 0 <= idx < i ==> (
                spec_expected_event(previous@[idx], current@[idx], universe@[idx]).is_some()
                <==> exists|k: int| 0 <= k < idxs.len() && idxs[k] == idx
            ),
        decreases n - i,
    {
        let p = universe[i];
        let maybe_ev: Option<QueuedEvent> = match (&previous[i], &current[i]) {
            (None, Some(e)) => Some(QueuedEvent {
                path: p,
                action: FileAction::Created,
                kind: e.kind,
                size: entry_size(e),
            }),
            (Some(e), None) => Some(QueuedEvent {
                path: p,
                action: FileAction::Deleted,
                kind: e.kind,
                size: None,
            }),
            (Some(before), Some(after)) => {
                if !snapshot_entry_eq(before, after) {
                    Some(QueuedEvent {
                        path: p,
                        action: FileAction::Modified,
                        kind: after.kind,
                        size: entry_size(after),
                    })
                } else {
                    None
                }
            }
            (None, None) => None,
        };

        let ghost old_idxs = idxs;
        match maybe_ev {
            Some(ev) => {
                events.push(ev);
                proof {
                    idxs = old_idxs.push(i);
                    assert forall|idx: int| 0 <= idx < i + 1 implies (
                        spec_expected_event(previous@[idx], current@[idx], universe@[idx]).is_some()
                        <==> exists|k: int| 0 <= k < idxs.len() && idxs[k] == idx
                    ) by {
                        if idx == i as int {
                            assert(idxs[(idxs.len() - 1) as int] == i);
                        } else {
                            if spec_expected_event(previous@[idx], current@[idx], universe@[idx]).is_some() {
                                let k0 = choose|k: int| 0 <= k < old_idxs.len() && old_idxs[k] == idx;
                                assert(idxs[k0] == idx);
                            }
                            if exists|k: int| 0 <= k < idxs.len() && idxs[k] == idx {
                                let k1 = choose|k: int| 0 <= k < idxs.len() && idxs[k] == idx;
                                assert(k1 < old_idxs.len());
                                assert(old_idxs[k1] == idx);
                            }
                        }
                    }
                }
            }
            None => {
                proof {
                    assert forall|idx: int| 0 <= idx < i + 1 implies (
                        spec_expected_event(previous@[idx], current@[idx], universe@[idx]).is_some()
                        <==> exists|k: int| 0 <= k < idxs.len() && idxs[k] == idx
                    ) by {
                        if idx == i as int {
                            if exists|k: int| 0 <= k < idxs.len() && idxs[k] == idx {
                                let k1 = choose|k: int| 0 <= k < idxs.len() && idxs[k] == idx;
                                assert(idxs[k1] < i);
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }

    (events, Ghost(idxs))
}

/// Binary search in sorted `universe` to locate `event.path` for baseline rewind (`fs_monitor.rs:245-249`).
fn find_path_index(universe: &Vec<u64>, target_path: u64) -> (idx: usize)
    requires
        strictly_sorted(universe@),
        exists|k: int| 0 <= k < universe@.len() && universe@[k] == target_path,
    ensures
        idx < universe@.len(),
        universe@[idx as int] == target_path,
{
    let mut lo: usize = 0;
    let mut hi: usize = universe.len();
    proof {
        let wit = choose|k: int| 0 <= k < universe@.len() && universe@[k] == target_path;
        assert(lo <= wit < hi);
    }
    while lo < hi
        invariant
            lo <= hi <= universe@.len(),
            strictly_sorted(universe@),
            exists|k: int| lo <= k < hi && universe@[k] == target_path,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if universe[mid] == target_path {
            return mid;
        } else if universe[mid] < target_path {
            proof {
                let wit = choose|k: int| lo <= k < hi && universe@[k] == target_path;
                assert(wit > mid);
            }
            lo = mid + 1;
        } else {
            proof {
                let wit = choose|k: int| lo <= k < hi && universe@[k] == target_path;
                assert(wit < mid);
            }
            hi = mid;
        }
    }
    proof { assert(false); }
    0
}

/// Lemma: updating/rewinding indices cannot mismatch when indices are strictly sorted.
proof fn lemma_diff_count_after_split(
    universe: Seq<u64>,
    prev: Seq<Option<SnapshotEntry>>,
    disk: Seq<Option<SnapshotEntry>>,
    next_base: Seq<Option<SnapshotEntry>>,
    split_idx: int,
    upto: int,
)
    requires
        0 <= split_idx <= universe.len(),
        0 <= upto <= universe.len(),
        prev.len() == universe.len(),
        disk.len() == universe.len(),
        next_base.len() == universe.len(),
        forall|j: int| 0 <= j < split_idx ==> next_base[j] == disk[j],
        forall|j: int| split_idx <= j < universe.len() ==> next_base[j] == prev[j],
    ensures
        upto <= split_idx ==> (
            spec_diff_count(next_base, disk, upto) == 0
            && spec_reconciliation_prefix(universe, next_base, disk, upto) =~= Seq::empty()
        ),
        upto >= split_idx ==> (
            spec_diff_count(prev, disk, upto)
                == spec_diff_count(prev, disk, split_idx) + spec_diff_count(next_base, disk, upto)
            && spec_reconciliation_prefix(universe, prev, disk, upto)
                =~= spec_reconciliation_prefix(universe, prev, disk, split_idx)
                    + spec_reconciliation_prefix(universe, next_base, disk, upto)
        ),
    decreases upto,
{
    if upto > 0 {
        lemma_diff_count_after_split(universe, prev, disk, next_base, split_idx, upto - 1);
        if upto <= split_idx {
            assert(next_base[upto - 1] == disk[upto - 1]);
            if let Some(e) = disk[upto - 1] {
                assert(spec_snapshot_eq(e, e));
            }
            assert(spec_expected_event(next_base[upto - 1], disk[upto - 1], universe[upto - 1]).is_none());
        } else {
            if upto - 1 >= split_idx {
                assert(next_base[upto - 1] == prev[upto - 1]);
            }
        }
    }
}

proof fn lemma_prefix_matches_truncated(
    universe: Seq<u64>,
    prev: Seq<Option<SnapshotEntry>>,
    disk: Seq<Option<SnapshotEntry>>,
    idxs: Seq<usize>,
    k: int,
    upto: int,
)
    requires
        0 <= k < idxs.len(),
        idxs[k] < upto <= universe.len(),
        (k + 1 < idxs.len() ==> upto <= idxs[k + 1]),
        prev.len() == universe.len(),
        disk.len() == universe.len(),
        forall|m: int| 0 <= m < idxs.len() ==> (idxs[m] as int) < universe.len(),
        forall|a: int, b: int| 0 <= a < b < idxs.len() ==> idxs[a] < idxs[b],
        forall|idx: int| 0 <= idx < universe.len() ==> (
            spec_expected_event(prev[idx], disk[idx], universe[idx]).is_some()
            <==> exists|m: int| 0 <= m < idxs.len() && idxs[m] == idx
        ),
        spec_reconciliation_prefix(universe, prev, disk, universe.len() as int).len() == idxs.len(),
        spec_diff_count(prev, disk, universe.len() as int) == idxs.len(),
    ensures
        spec_diff_count(prev, disk, upto) == (k + 1) as nat,
        spec_reconciliation_prefix(universe, prev, disk, upto)
            =~= spec_reconciliation_prefix(universe, prev, disk, universe.len() as int).subrange(0, k + 1),
    decreases universe.len() - upto,
{
    // First prove for `upto` down from `universe.len()` or inductively from `0`!
    lemma_prefix_at_each_step(universe, prev, disk, idxs, upto, k + 1);
}

proof fn lemma_prefix_at_each_step(
    universe: Seq<u64>,
    prev: Seq<Option<SnapshotEntry>>,
    disk: Seq<Option<SnapshotEntry>>,
    idxs: Seq<usize>,
    upto: int,
    count: int,
)
    requires
        0 <= upto <= universe.len(),
        0 <= count <= idxs.len(),
        (count > 0 ==> (idxs[count - 1] as int) < upto),
        (count < idxs.len() ==> upto <= (idxs[count] as int)),
        prev.len() == universe.len(),
        disk.len() == universe.len(),
        spec_reconciliation_prefix(universe, prev, disk, universe.len() as int).len() == idxs.len(),
        spec_diff_count(prev, disk, universe.len() as int) == idxs.len(),
        forall|m: int| 0 <= m < idxs.len() ==> (idxs[m] as int) < universe.len(),
        forall|a: int, b: int| 0 <= a < b < idxs.len() ==> idxs[a] < idxs[b],
        forall|idx: int| 0 <= idx < universe.len() ==> (
            spec_expected_event(prev[idx], disk[idx], universe[idx]).is_some()
            <==> exists|m: int| 0 <= m < idxs.len() && idxs[m] == idx
        ),
    ensures
        spec_diff_count(prev, disk, upto) == count as nat,
        spec_reconciliation_prefix(universe, prev, disk, upto).len() == count,
        spec_reconciliation_prefix(universe, prev, disk, upto)
            =~= spec_reconciliation_prefix(universe, prev, disk, universe.len() as int)
                .subrange(0, count),
    decreases universe.len() - upto,
{
    let full = spec_reconciliation_prefix(universe, prev, disk, universe.len() as int);
    if upto == universe.len() {
        if count < idxs.len() {
            assert((idxs[count] as int) < universe.len());
            assert(false);
        }
        assert(full.subrange(0, count) =~= full);
    } else {
        let next_has_ev = spec_expected_event(prev[upto], disk[upto], universe[upto]).is_some();
        if next_has_ev {
            let m = choose|m: int| 0 <= m < idxs.len() && (idxs[m] as int) == upto;
            if m < count {
                assert((idxs[m] as int) <= (idxs[count - 1] as int));
                assert(false);
            }
            if m > count {
                assert((idxs[count] as int) < (idxs[m] as int));
                assert(false);
            }
            assert(m == count);
            if count + 1 < idxs.len() {
                assert((idxs[count] as int) < (idxs[count + 1] as int));
            }
            lemma_prefix_at_each_step(universe, prev, disk, idxs, upto + 1, count + 1);
            let s1 = spec_reconciliation_prefix(universe, prev, disk, upto + 1);
            let s0 = spec_reconciliation_prefix(universe, prev, disk, upto);
            assert(s1 == s0.push(spec_expected_event(prev[upto], disk[upto], universe[upto]).unwrap()));
            assert(s1.len() == count + 1);
            assert(s0.len() == count);
            assert(s0 =~= s1.subrange(0, count));
            assert(full.subrange(0, count + 1).subrange(0, count) =~= full.subrange(0, count));
        } else {
            if count < idxs.len() && (idxs[count] as int) == upto {
                assert(exists|m: int| 0 <= m < idxs.len() && (idxs[m] as int) == upto);
                assert(false);
            }
            lemma_prefix_at_each_step(universe, prev, disk, idxs, upto + 1, count);
        }
    }
}

proof fn lemma_full_len_matches_idxs(
    universe: Seq<u64>,
    prev: Seq<Option<SnapshotEntry>>,
    disk: Seq<Option<SnapshotEntry>>,
    idxs: Seq<usize>,
    pos: int,
    seen: int,
)
    requires
        0 <= pos <= universe.len(),
        0 <= seen <= idxs.len(),
        (seen > 0 ==> (idxs[seen - 1] as int) < pos),
        (seen < idxs.len() ==> pos <= (idxs[seen] as int)),
        prev.len() == universe.len(),
        disk.len() == universe.len(),
        forall|m: int| 0 <= m < idxs.len() ==> (idxs[m] as int) < universe.len(),
        forall|a: int, b: int| 0 <= a < b < idxs.len() ==> idxs[a] < idxs[b],
        forall|idx: int| 0 <= idx < universe.len() ==> (
            spec_expected_event(prev[idx], disk[idx], universe[idx]).is_some()
            <==> exists|m: int| 0 <= m < idxs.len() && idxs[m] == idx
        ),
        spec_diff_count(prev, disk, pos) == seen as nat,
        spec_reconciliation_prefix(universe, prev, disk, pos).len() == seen,
    ensures
        spec_diff_count(prev, disk, universe.len() as int) == idxs.len(),
        spec_reconciliation_prefix(universe, prev, disk, universe.len() as int).len() == idxs.len(),
        spec_diff_count(prev, disk, universe.len() as int) == idxs.len(),
    decreases universe.len() - pos,
{
    if pos == universe.len() {
        if seen < idxs.len() {
            assert((idxs[seen] as int) < universe.len());
            assert(false);
        }
    } else {
        if spec_expected_event(prev[pos], disk[pos], universe[pos]).is_some() {
            let m = choose|m: int| 0 <= m < idxs.len() && (idxs[m] as int) == pos;
            if m < seen {
                assert((idxs[m] as int) <= (idxs[seen - 1] as int));
                assert(false);
            }
            if m > seen {
                assert((idxs[seen] as int) < (idxs[m] as int));
                assert(false);
            }
            if seen + 1 < idxs.len() {
                assert((idxs[seen] as int) < (idxs[seen + 1] as int));
            }
            lemma_full_len_matches_idxs(universe, prev, disk, idxs, pos + 1, seen + 1);
        } else {
            if seen < idxs.len() && (idxs[seen] as int) == pos {
                assert(exists|m: int| 0 <= m < idxs.len() && (idxs[m] as int) == pos);
                assert(false);
            }
            lemma_full_len_matches_idxs(universe, prev, disk, idxs, pos + 1, seen);
        }
    }
}

/// One full `FsMonitor` scan step (`fs_monitor.rs:392-406`, `reconciliation_events` + `defer_overflow`):
/// Emits at most `max_batch` real events (+ `Some(overflow_event)` when `deferred > 0`),
/// and rewinds every deferred path in `working_current` back to `previous`!
///
/// Seeded mutant `mutant_skip_defer_overflow_rewind` (M5): truncates `batch` at `max_batch`
/// WITHOUT rewinding `working_current` to `previous` (the exact historical bug documented at
/// `fs_monitor.rs:216-220` where 100k `!...` files permanently hid `.git/hooks/pre-commit`!).
pub fn scan_step_with_defer_overflow(
    universe: &Vec<u64>,
    previous: &Vec<Option<SnapshotEntry>>,
    disk_snapshot: &Vec<Option<SnapshotEntry>>,
    max_batch: usize,
) -> (res: (Vec<QueuedEvent>, Option<QueuedEvent>, Vec<Option<SnapshotEntry>>, usize))
    requires
        max_batch >= 1,
        strictly_sorted(universe@),
        previous@.len() == universe@.len(),
        disk_snapshot@.len() == universe@.len(),
    ensures
        res.0@.len() <= max_batch,
        res.2@.len() == universe@.len(),
        res.1.is_some() <==> (res.3 > 0),
        res.1 matches Some(ov) ==> (
            ov.action == FileAction::Overflow && ov.size == Some(res.3 as u64)
        ),
        #[cfg(not(mutant_skip_defer_overflow_rewind))]
        ({
            let full = spec_reconciliation_prefix(universe@, previous@, disk_snapshot@, universe@.len() as int);
            let rem = spec_reconciliation_prefix(universe@, res.2@, disk_snapshot@, universe@.len() as int);
            let old_d = spec_diff_count(previous@, disk_snapshot@, universe@.len() as int);
            let new_d = spec_diff_count(res.2@, disk_snapshot@, universe@.len() as int);
            &&& full =~= res.0@ + rem
            &&& if old_d <= max_batch {
                res.0@.len() == old_d && res.3 == 0 && new_d == 0 && res.2@ =~= disk_snapshot@
            } else {
                res.0@.len() == max_batch
                && res.3 == old_d - max_batch
                && new_d == old_d - max_batch
            }
        }),
{
    let n = universe.len();
    let (mut batch, Ghost(idxs)) = reconciliation_events_indexed(universe, previous, disk_snapshot);

    // Clone `disk_snapshot` into mutable `working_current` (`let mut current = workspace_snapshot(...)`).
    let mut working_current: Vec<Option<SnapshotEntry>> = Vec::new();
    let mut c_idx: usize = 0;
    while c_idx < n
        invariant
            c_idx <= n,
            disk_snapshot@.len() == n,
            working_current@.len() == c_idx,
            forall|j: int| 0 <= j < c_idx ==> working_current@[j] == disk_snapshot@[j],
        decreases n - c_idx,
    {
        working_current.push(disk_snapshot[c_idx]);
        c_idx += 1;
    }
    proof {
        assert(working_current@ =~= disk_snapshot@);
    }

    if batch.len() <= max_batch {
        proof {
            lemma_diff_count_after_split(universe@, previous@, disk_snapshot@, working_current@, n as int, n as int);
        }
        return (batch, None, working_current, 0);
    }

    let raw_len = batch.len();
    let deferred_count = raw_len - max_batch;

    #[cfg(not(mutant_skip_defer_overflow_rewind))]
    {
        // Rewind every deferred event `batch[max_batch .. raw_len]` in `working_current` back to `previous`!
        let ghost split_u_idx: int = (idxs[(max_batch - 1) as int] as int) + 1;
        proof {
            assert forall|j: int| split_u_idx <= j < n
                && spec_expected_event(previous@[j], disk_snapshot@[j], universe@[j]).is_none()
                implies working_current@[j] == previous@[j] by {
                match (previous@[j], disk_snapshot@[j]) {
                    (None, None) => {}
                    (Some(a), Some(b)) => {
                        assert(spec_snapshot_eq(a, b));
                        assert(a == b);
                    }
                    _ => { assert(false); }
                }
            }
        }
        let mut d_idx: usize = max_batch;
        while d_idx < raw_len
            invariant
                1 <= max_batch <= d_idx <= raw_len,
                n == universe@.len(),
                raw_len == batch@.len(),
                raw_len == idxs.len(),
                working_current@.len() == n,
                previous@.len() == n,
                disk_snapshot@.len() == n,
                strictly_sorted(universe@),
                split_u_idx == (idxs[(max_batch - 1) as int] as int) + 1,
                forall|m: int| 0 <= m < idxs.len() ==> (
                    (#[trigger] idxs[m]) < n
                    && batch@[m].path == universe@[idxs[m] as int]
                    && Some(batch@[m]) == spec_expected_event(
                        previous@[idxs[m] as int],
                        disk_snapshot@[idxs[m] as int],
                        universe@[idxs[m] as int],
                    )
                ),
                forall|a: int, b: int| 0 <= a < b < idxs.len() ==> idxs[a] < idxs[b],
                forall|idx: int| 0 <= idx < n ==> (
                    spec_expected_event(previous@[idx], disk_snapshot@[idx], universe@[idx]).is_some()
                    <==> exists|m: int| 0 <= m < idxs.len() && idxs[m] == idx
                ),
                forall|j: int| 0 <= j < split_u_idx ==> working_current@[j] == disk_snapshot@[j],
                forall|j: int| split_u_idx <= j < n
                    && spec_expected_event(previous@[j], disk_snapshot@[j], universe@[j]).is_none()
                    ==> working_current@[j] == previous@[j],
                forall|m: int| max_batch <= m < d_idx ==>
                    working_current@[#[trigger] idxs[m] as int] == previous@[idxs[m] as int],
            decreases raw_len - d_idx,
        {
            let ev_path = batch[d_idx].path;
            proof {
                assert(idxs[d_idx as int] < n);
                assert(universe@[idxs[d_idx as int] as int] == ev_path);
            }
            let u_pos = find_path_index(universe, ev_path);
            proof {
                // `strictly_sorted` guarantees `u_pos == idxs[d_idx] >= split_u_idx`!
                let expected_pos = idxs[d_idx as int];
                if u_pos < expected_pos {
                    assert(universe@[u_pos as int] < universe@[expected_pos as int]);
                    assert(false);
                }
                if u_pos > expected_pos {
                    assert(universe@[expected_pos as int] < universe@[u_pos as int]);
                    assert(false);
                }
                assert(u_pos == expected_pos);
                assert(idxs[(max_batch - 1) as int] < idxs[d_idx as int]);
                assert((u_pos as int) >= split_u_idx);
            }
            working_current.set(u_pos, previous[u_pos]);
            d_idx += 1;
        }

        proof {
            // Every `j` in `split_u_idx .. n` now equals `previous@[j]`!
            // Why? Either `j` had `spec_expected_event.is_some()` (so `j == idxs[m]` for some `m >= max_batch`
            // and the loop rewound `working_current@[j] = previous@[j]`), OR `spec_expected_event.is_none()`!
            // Wait: if `spec_expected_event(previous@[j], disk_snapshot@[j], _)` is `None`, could `previous@[j]`
            // and `disk_snapshot@[j]` differ if we used custom equality? Look at `spec_expected_event`:
            // `(None, None)` -> equal! `(Some(a), Some(b))` with `spec_snapshot_eq(a, b)` -> EVERY field of
            // `SnapshotEntry` is equal, so `a == b`!
            assert forall|j: int| split_u_idx <= j < n implies working_current@[j] == previous@[j] by {
                if spec_expected_event(previous@[j], disk_snapshot@[j], universe@[j]).is_some() {
                    let m = choose|m: int| 0 <= m < idxs.len() && (idxs[m] as int) == j;
                    if m < max_batch {
                        assert((idxs[m] as int) <= (idxs[(max_batch - 1) as int] as int));
                        assert(false);
                    }
                    assert(working_current@[idxs[m] as int] == previous@[idxs[m] as int]);
                } else {
                    match (previous@[j], disk_snapshot@[j]) {
                        (None, None) => {}
                        (Some(a), Some(b)) => {
                            assert(spec_snapshot_eq(a, b));
                            assert(a == b);
                        }
                        _ => { assert(false); }
                    }
                }
            }
            lemma_diff_count_after_split(
                universe@, previous@, disk_snapshot@, working_current@, split_u_idx, n as int,
            );
            lemma_prefix_matches_truncated(
                universe@, previous@, disk_snapshot@, idxs, (max_batch - 1) as int, split_u_idx,
            );
        }
    }

    batch.truncate(max_batch);
    let marker = QueuedEvent {
        path: 0,
        action: FileAction::Overflow,
        kind: FileKind::Other,
        size: Some(deferred_count as u64),
    };
    (batch, Some(marker), working_current, deferred_count)
}

// ============================================================================
// 3. Welder `CORE` Multi-Scan Convergence Theorem (`reconcile_quiescent_core`)
// ============================================================================

/// Theorem 8C-2 (Full Inductive Welder-`CORE` Bounded-Buffer Reconciliation Convergence):
/// Under workspace quiescence (`disk_snapshot` stationary across scans), starting from any
/// `initial_baseline` and any `max_batch >= 1` (production `MAX_QUEUE_SIZE = 100_000`):
/// 1. **Bounded Termination (`Liveness`)**: Converges to `final_baseline@ == disk_snapshot@`
///    (`0` remaining diffs) in **at most `ceil(|Delta_0| / max_batch)` scans** (`0` scans when
///    `Delta_0 == 0`, `2` scans for a `100,001`-file `!...` flood + `.git/hooks/pre-commit`);
/// 2. **Per-Scan Memory Bound**: Every scan emits `<= max_batch` real events (+ `1` `Overflow` marker);
/// 3. **Exact Lossless Stream Equivalence (`Safety + Anti-Flood Completeness`)**: Concatenating the
///    emitted real events across all scans equals the **exact ordered `spec_reconciliation_prefix`**
///    of an unbounded single scan — proving zero lost creations, modifications, or deletions!
pub fn reconcile_quiescent_core(
    universe: &Vec<u64>,
    initial_baseline: &Vec<Option<SnapshotEntry>>,
    disk_snapshot: &Vec<Option<SnapshotEntry>>,
    max_batch: usize,
) -> (res: (Vec<QueuedEvent>, Vec<Option<SnapshotEntry>>, usize))
    requires
        max_batch >= 1,
        strictly_sorted(universe@),
        initial_baseline@.len() == universe@.len(),
        disk_snapshot@.len() == universe@.len(),
    ensures
        // 1. Exact baseline convergence (`Delta(final_baseline, disk_snapshot) == 0`):
        res.1@ =~= disk_snapshot@,
        spec_diff_count(res.1@, disk_snapshot@, universe@.len() as int) == 0,
        // 2. Exact ordered lossless equivalence to unbounded single-scan reconciliation:
        res.0@ =~= spec_reconciliation_prefix(
            universe@,
            initial_baseline@,
            disk_snapshot@,
            universe@.len() as int,
        ),
        // 3. Tight `ceil(|Delta_0| / max_batch)` scan bound:
        ({
            let d0 = spec_diff_count(initial_baseline@, disk_snapshot@, universe@.len() as int);
            if d0 == 0 {
                res.2 == 0
            } else {
                res.2 as int == ((d0 as int) + (max_batch as int) - 1) / (max_batch as int)
            }
        }),
{
    let n = universe.len();
    let mut baseline: Vec<Option<SnapshotEntry>> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            initial_baseline@.len() == n,
            baseline@.len() == k,
            forall|j: int| 0 <= j < k ==> baseline@[j] == initial_baseline@[j],
        decreases n - k,
    {
        baseline.push(initial_baseline[k]);
        k += 1;
    }
    proof {
        assert(baseline@ =~= initial_baseline@);
    }

    let mut all_emitted: Vec<QueuedEvent> = Vec::new();
    let mut scans: usize = 0;
    let ghost full_target = spec_reconciliation_prefix(universe@, initial_baseline@, disk_snapshot@, n as int);
    let ghost d0: nat = spec_diff_count(initial_baseline@, disk_snapshot@, n as int);

    loop
        invariant
            max_batch >= 1,
            n == universe@.len(),
            initial_baseline@.len() == n,
            strictly_sorted(universe@),
            baseline@.len() == n,
            disk_snapshot@.len() == n,
            scans <= n,
            full_target == spec_reconciliation_prefix(universe@, initial_baseline@, disk_snapshot@, n as int),
            d0 == spec_diff_count(initial_baseline@, disk_snapshot@, n as int),
            full_target =~= all_emitted@ + spec_reconciliation_prefix(universe@, baseline@, disk_snapshot@, n as int),
            d0 == (scans as nat) * (max_batch as nat) + spec_diff_count(baseline@, disk_snapshot@, n as int),
            scans == 0 ==> (all_emitted@.len() == 0 && baseline@ =~= initial_baseline@),
            scans > 0 ==> spec_diff_count(baseline@, disk_snapshot@, n as int) > 0,
        decreases spec_diff_count(baseline@, disk_snapshot@, n as int),
    {
        let ghost rem_before = spec_diff_count(baseline@, disk_snapshot@, n as int);
        let (batch, _ov, next_baseline, deferred) =
            scan_step_with_defer_overflow(universe, &baseline, disk_snapshot, max_batch);

        if batch.len() == 0 {
            proof {
                assert(rem_before == 0);
                assert(scans == 0);
                assert(d0 == 0);
                assert(next_baseline@ =~= disk_snapshot@);
                lemma_diff_count_after_split(
                    universe@, initial_baseline@, disk_snapshot@, next_baseline@, n as int, n as int,
                );
                assert(all_emitted@ =~= full_target);
            }
            return (all_emitted, next_baseline, 0);
        }

        let ghost old_scans: nat = scans as nat;
        let ghost mb_nat: nat = max_batch as nat;
        proof {
            lemma_diff_count_le_len(baseline@, disk_snapshot@, n as int);
            lemma_diff_count_le_len(initial_baseline@, disk_snapshot@, n as int);
            assert(rem_before >= 1);
            assert(old_scans * mb_nat + rem_before == d0);
            assert(old_scans * mb_nat >= old_scans) by (nonlinear_arith)
                requires mb_nat >= 1;
            assert((scans as nat) < (n as nat));
        }

        // Append `batch` to `all_emitted`.
        let mut b_idx: usize = 0;
        let ghost emitted_before = all_emitted@;
        while b_idx < batch.len()
            invariant
                b_idx <= batch.len(),
                all_emitted@ =~= emitted_before + batch@.subrange(0, b_idx as int),
            decreases batch.len() - b_idx,
        {
            all_emitted.push(batch[b_idx]);
            b_idx += 1;
        }
        proof {
            assert(batch@.subrange(0, batch@.len() as int) =~= batch@);
            assert(all_emitted@ =~= emitted_before + batch@);
        }

        scans += 1;
        baseline = next_baseline;

        if deferred == 0 {
            proof {
                assert(rem_before <= mb_nat);
                assert(spec_diff_count(baseline@, disk_snapshot@, n as int) == 0);
                lemma_diff_count_after_split(
                    universe@, initial_baseline@, disk_snapshot@, baseline@, n as int, n as int,
                );
                assert(spec_reconciliation_prefix(universe@, baseline@, disk_snapshot@, n as int) =~= Seq::empty());
                assert(all_emitted@ =~= full_target);
                let new_scans: nat = scans as nat;
                assert(new_scans == old_scans + 1);
                assert((new_scans - 1) * mb_nat == old_scans * mb_nat);
                assert(new_scans * mb_nat == old_scans * mb_nat + mb_nat) by (nonlinear_arith)
                    requires new_scans == old_scans + 1;
                lemma_ceil_div_characterization(d0, mb_nat, new_scans);
            }
            return (all_emitted, baseline, scans);
        }

        proof {
            let new_scans: nat = scans as nat;
            let new_rem: nat = spec_diff_count(baseline@, disk_snapshot@, n as int);
            assert(rem_before > mb_nat);
            assert(new_rem == rem_before - mb_nat);
            assert(new_rem > 0);
            assert(new_scans == old_scans + 1);
            assert(new_scans * mb_nat == old_scans * mb_nat + mb_nat) by (nonlinear_arith)
                requires new_scans == old_scans + 1;
            assert(d0 == new_scans * mb_nat + new_rem);
        }
    }
}

proof fn lemma_diff_count_le_len(
    a: Seq<Option<SnapshotEntry>>,
    b: Seq<Option<SnapshotEntry>>,
    upto: int,
)
    requires
        0 <= upto <= a.len(),
        b.len() == a.len(),
    ensures
        spec_diff_count(a, b, upto) <= upto as nat,
    decreases upto,
{
    if upto > 0 {
        lemma_diff_count_le_len(a, b, upto - 1);
    }
}

proof fn lemma_ceil_div_characterization(d0: nat, m: nat, s: nat)
    requires
        m >= 1,
        s >= 1,
        (s - 1) * m < d0,
        d0 <= s * m,
    ensures
        (s as int) == ((d0 as int) + (m as int) - 1) / (m as int),
{
    let di: int = d0 as int;
    let mi: int = m as int;
    let si: int = s as int;
    assert(si * mi <= di + mi - 1 && di + mi - 1 < (si + 1) * mi) by (nonlinear_arith)
        requires (si - 1) * mi < di, di <= si * mi, mi >= 1, si >= 1;
    assert((di + mi - 1) / mi == si) by (nonlinear_arith)
        requires si * mi <= di + mi - 1, di + mi - 1 < (si + 1) * mi, mi >= 1;
}

/// Theorem 8C-3 (Non-Quiescent Deferred-Delete-Then-Recreate Semantics, `fs_monitor.rs:227-233`):
/// Formalizes Capsem's exact documented resolution trade-off: if path `p_hook` is deleted during a
/// `max_batch` overflow window (so `defer_overflow` rewinds `p_hook` to `Some(v1)`), and before the
/// next scan `p_hook` is recreated with new inode/content `v2 != v1`, Scan 2 emits `FileAction::Modified`
/// rather than silently dropping the replacement!
pub proof fn theorem_deferred_delete_then_recreate_surfaces_as_modified(
    v1: SnapshotEntry,
    v2: SnapshotEntry,
    p_flood: u64,
    p_hook: u64,
)
    requires
        p_flood < p_hook,
        !spec_snapshot_eq(v1, v2),
    ensures
        ({
            let u = seq![p_flood, p_hook];
            let base0 = seq![None, Some(v1)];
            let disk1 = seq![Some(v1), None]; // flood created, hook deleted -> 2 events > max_batch=1
            // After Scan 1 (`max_batch = 1`), `p_flood` is committed (`Some(v1)`) and `p_hook` rewound (`Some(v1)`):
            let base1 = seq![Some(v1), Some(v1)];
            // Before Scan 2, attacker recreates `p_hook` with backdoored `v2`:
            let disk2 = seq![Some(v1), Some(v2)];
            spec_reconciliation_prefix(u, base1, disk2, 2) =~= seq![QueuedEvent {
                path: p_hook,
                action: FileAction::Modified,
                kind: v2.kind,
                size: spec_entry_size(v2),
            }]
        }),
{
    let u = seq![p_flood, p_hook];
    let base1 = seq![Some(v1), Some(v1)];
    let disk2 = seq![Some(v1), Some(v2)];
    assert(spec_snapshot_eq(v1, v1));
    assert(spec_reconciliation_prefix(u, base1, disk2, 0) =~= Seq::empty());
    assert(spec_reconciliation_prefix(u, base1, disk2, 1) =~= Seq::empty());
}

} // verus!
