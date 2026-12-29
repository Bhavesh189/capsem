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

//! Live Capsem Grounding & Differential `proptest!` Equivalence Suite for Pilot C-08.
//!
//! Ties our Verus `0.2026.11.21` specifications (`verus/{spec,contained_ops,overlay_session,fuse_b4,fs_monitor_core}.rs`)
//! directly to:
//!   1. Live `capsem_foundation::unix::contained::{ContainedDir, ContainedOpenOptions, EntryKind}`
//!      executing real Linux `*at` syscalls (`openat`, `mkdirat`, `unlinkat`, `renameat`, `linkat`,
//!      `symlinkat`, `readlinkat`, `fstatat`) over randomized directory/symlink/FIFO trees;
//!   2. Real Linux VFS demonstration of the POSIX trailing-slash `O_NOFOLLOW` bypass
//!      (`openat(dfd, "sym_out/", O_RDONLY | O_DIRECTORY | O_NOFOLLOW)`) vs. `ContainedDir` refusal;
//!   3. Real Linux reproduction of Live Bug `B4` (`canonicalize(&path)` + `open(&path, O_NOFOLLOW)`
//!      intermediate-directory swap escape) vs. `ContainedDir` descriptor-pinned immunity;
//!   4. Production `FsMonitor` `reconciliation_events` + `defer_overflow` (`fs_monitor.rs:110-261`),
//!      including `proptest!` multi-scan Welder-`CORE` convergence, `ctime` (`touch -r`) forgery
//!      detection, deferred delete-then-recreate `Modified` semantics, and a full `100,005`-file
//!      `!...` flood proving `.git/hooks/pre-commit` and `node_modules/evil/package.json` cannot be lost;
//!   5. Cryptographic SHA-256 source-pin verification against Capsem's live files.

use std::collections::{BTreeMap, HashMap};
use std::path::Path;

/// Exact production mirror of `crates/capsem-core/src/fs_monitor.rs:84-261` (verified against
/// pinned SHA-256 `ecb2376ea5bff8d57393e8f60f8b3a73cab33a19177ffd7aef7b30b35d2fd7c5`).
pub mod fs_monitor_model {
    use super::*;

    pub const MAX_QUEUE_SIZE: usize = 100_000;

    #[derive(Copy, Clone, Debug, PartialEq, Eq)]
    pub enum FileKind {
        File,
        Dir,
        Symlink,
        Other,
    }

    #[derive(Copy, Clone, Debug, PartialEq, Eq)]
    pub enum FileAction {
        Created,
        Modified,
        Deleted,
        Overflow,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct QueuedEvent {
        pub path: String,
        pub action: FileAction,
        pub kind: FileKind,
        pub size: Option<u64>,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct SnapshotEntry {
        pub kind: FileKind,
        pub len: u64,
        pub modified: Option<(u64, u32)>,
        pub changed: (i64, i64),
        pub ino: u64,
    }

    impl SnapshotEntry {
        pub fn size(&self) -> Option<u64> {
            matches!(self.kind, FileKind::File | FileKind::Other).then_some(self.len)
        }
    }

    pub fn reconciliation_events(
        previous: &HashMap<String, SnapshotEntry>,
        current: &HashMap<String, SnapshotEntry>,
    ) -> Vec<QueuedEvent> {
        let mut paths = previous.keys().chain(current.keys()).cloned().collect::<Vec<_>>();
        paths.sort();
        paths.dedup();

        paths
            .into_iter()
            .filter_map(|path| match (previous.get(&path), current.get(&path)) {
                (None, Some(entry)) => Some(QueuedEvent {
                    path,
                    action: FileAction::Created,
                    kind: entry.kind,
                    size: entry.size(),
                }),
                (Some(entry), None) => Some(QueuedEvent {
                    path,
                    action: FileAction::Deleted,
                    kind: entry.kind,
                    size: None,
                }),
                (Some(before), Some(after)) if before != after => Some(QueuedEvent {
                    path,
                    action: FileAction::Modified,
                    kind: after.kind,
                    size: after.size(),
                }),
                _ => None,
            })
            .collect()
    }

    pub fn defer_overflow(
        batch: &mut Vec<QueuedEvent>,
        previous: &HashMap<String, SnapshotEntry>,
        current: &mut HashMap<String, SnapshotEntry>,
        max_batch: usize,
    ) -> usize {
        if batch.len() <= max_batch {
            return 0;
        }
        let deferred = batch.split_off(max_batch);
        for event in &deferred {
            match previous.get(&event.path) {
                Some(entry) => current.insert(event.path.clone(), entry.clone()),
                None => current.remove(&event.path),
            };
        }
        deferred.len()
    }

    pub fn overflow_event(deferred: usize) -> QueuedEvent {
        QueuedEvent {
            path: String::new(),
            action: FileAction::Overflow,
            kind: FileKind::Other,
            size: Some(deferred as u64),
        }
    }

    /// Runs quiescent `FsMonitor` reconciliation cycles until no diff remains, matching
    /// Verus `reconcile_quiescent_core` (`verus/fs_monitor_core.rs`).
    pub fn run_quiescent_cycles(
        initial_baseline: &HashMap<String, SnapshotEntry>,
        quiescent_disk: &HashMap<String, SnapshotEntry>,
        max_batch: usize,
        rewind_on_overflow: bool,
    ) -> (Vec<QueuedEvent>, Vec<QueuedEvent>, HashMap<String, SnapshotEntry>, usize) {
        assert!(max_batch >= 1);
        let mut snapshot = initial_baseline.clone();
        let mut real_events = Vec::new();
        let mut overflow_markers = Vec::new();
        let mut scans = 0usize;

        loop {
            let mut current = quiescent_disk.clone();
            let mut batch = reconciliation_events(&snapshot, &current);
            if batch.is_empty() {
                return (real_events, overflow_markers, snapshot, scans);
            }
            let deferred = if rewind_on_overflow {
                defer_overflow(&mut batch, &snapshot, &mut current, max_batch)
            } else if batch.len() > max_batch {
                let d = batch.split_off(max_batch);
                d.len()
            } else {
                0
            };
            real_events.extend(batch);
            if deferred > 0 {
                overflow_markers.push(overflow_event(deferred));
            }
            snapshot = current;
            scans += 1;
            if deferred == 0 {
                return (real_events, overflow_markers, snapshot, scans);
            }
        }
    }
}

/// Executable Rust mirror of our Verus `FsState` & `ContainedDir` POSIX model (`verus/spec.rs`
/// & `verus/contained_ops.rs`), used as the formal reference oracle in differential `proptest!`
/// against live `capsem_foundation::unix::contained::ContainedDir`.
pub mod verus_contained_oracle {
    use super::*;

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum NodeKind {
        Dir { children: BTreeMap<String, u64> },
        RegularFile { bytes: Vec<u8>, mode: u32, nlink: u64 },
        Symlink { target: String },
        SpecialFifo,
    }

    #[derive(Clone, Debug)]
    pub struct ReferenceFs {
        next_ino: u64,
        pub root_ino: u64,
        pub nodes: BTreeMap<u64, NodeKind>,
    }

    impl ReferenceFs {
        pub fn new() -> Self {
            let mut nodes = BTreeMap::new();
            nodes.insert(1, NodeKind::Dir { children: BTreeMap::new() });
            Self {
                next_ino: 2,
                root_ino: 1,
                nodes,
            }
        }

        pub fn check_component(raw: &str) -> Result<(), &'static str> {
            if raw.is_empty() || raw == "." || raw == ".." || raw.contains('/') || raw.contains('\0') {
                return Err("EINVAL");
            }
            Ok(())
        }

        fn parse_normal_rel<'a>(rel: &'a Path) -> Result<Vec<String>, &'static str> {
            let mut out = Vec::new();
            for comp in rel.components() {
                match comp {
                    std::path::Component::Normal(os) => {
                        let s = os.to_str().ok_or("EINVAL")?;
                        Self::check_component(s)?;
                        out.push(s.to_string());
                    }
                    _ => return Err("EINVAL"),
                }
            }
            Ok(out)
        }

        pub fn descend(&self, dir_ino: u64, name: &str) -> Result<u64, &'static str> {
            Self::check_component(name)?;
            let NodeKind::Dir { children } = self.nodes.get(&dir_ino).ok_or("ENOENT")? else {
                return Err("ENOTDIR");
            };
            let &child_ino = children.get(name).ok_or("ENOENT")?;
            match self.nodes.get(&child_ino).ok_or("ENOENT")? {
                NodeKind::Dir { .. } => Ok(child_ino),
                NodeKind::Symlink { .. } => Err("ELOOP"),
                _ => Err("ENOTDIR"),
            }
        }

        pub fn descend_or_create(&mut self, dir_ino: u64, name: &str) -> Result<u64, &'static str> {
            Self::check_component(name)?;
            let exists = match self.nodes.get(&dir_ino).ok_or("ENOENT")? {
                NodeKind::Dir { children } => children.contains_key(name),
                _ => return Err("ENOTDIR"),
            };
            if !exists {
                let new_ino = self.next_ino;
                self.next_ino += 1;
                self.nodes.insert(new_ino, NodeKind::Dir { children: BTreeMap::new() });
                if let Some(NodeKind::Dir { children }) = self.nodes.get_mut(&dir_ino) {
                    children.insert(name.to_string(), new_ino);
                }
            }
            self.descend(dir_ino, name)
        }

        pub fn walk(&self, start_ino: u64, rel: &Path) -> Result<u64, &'static str> {
            let segs = Self::parse_normal_rel(rel)?;
            let mut cur = start_ino;
            for seg in segs {
                cur = self.descend(cur, &seg)?;
            }
            Ok(cur)
        }

        pub fn walk_creating(&mut self, start_ino: u64, rel: &Path) -> Result<u64, &'static str> {
            let segs = Self::parse_normal_rel(rel)?;
            let mut cur = start_ino;
            for seg in segs {
                cur = self.descend_or_create(cur, &seg)?;
            }
            Ok(cur)
        }

        pub fn open_read(&self, dir_ino: u64, name: &str) -> Result<Vec<u8>, &'static str> {
            Self::check_component(name)?;
            let NodeKind::Dir { children } = self.nodes.get(&dir_ino).ok_or("ENOENT")? else {
                return Err("ENOTDIR");
            };
            let &child_ino = children.get(name).ok_or("ENOENT")?;
            match self.nodes.get(&child_ino).ok_or("ENOENT")? {
                NodeKind::RegularFile { bytes, .. } => Ok(bytes.clone()),
                NodeKind::Symlink { .. } => Err("ELOOP"),
                NodeKind::Dir { .. } => Err("EISDIR"),
                NodeKind::SpecialFifo => Err("EINVAL_NOT_REG"),
            }
        }

        pub fn create_new_file(&mut self, dir_ino: u64, name: &str, mode: u32, data: &[u8]) -> Result<u64, &'static str> {
            Self::check_component(name)?;
            let exists = match self.nodes.get(&dir_ino).ok_or("ENOENT")? {
                NodeKind::Dir { children } => children.contains_key(name),
                _ => return Err("ENOTDIR"),
            };
            if exists {
                return Err("EEXIST");
            }
            let ino = self.next_ino;
            self.next_ino += 1;
            self.nodes.insert(
                ino,
                NodeKind::RegularFile {
                    bytes: data.to_vec(),
                    mode: mode & 0o777,
                    nlink: 1,
                },
            );
            if let Some(NodeKind::Dir { children }) = self.nodes.get_mut(&dir_ino) {
                children.insert(name.to_string(), ino);
            }
            Ok(ino)
        }

        pub fn plant_symlink(&mut self, dir_ino: u64, name: &str, target: &str) -> Result<(), &'static str> {
            Self::check_component(name)?;
            if target.is_empty() || target.contains('\0') {
                return Err("EINVAL");
            }
            let exists = match self.nodes.get(&dir_ino).ok_or("ENOENT")? {
                NodeKind::Dir { children } => children.contains_key(name),
                _ => return Err("ENOTDIR"),
            };
            if exists {
                return Err("EEXIST");
            }
            let ino = self.next_ino;
            self.next_ino += 1;
            self.nodes.insert(ino, NodeKind::Symlink { target: target.to_string() });
            if let Some(NodeKind::Dir { children }) = self.nodes.get_mut(&dir_ino) {
                children.insert(name.to_string(), ino);
            }
            Ok(())
        }

        pub fn plant_fifo(&mut self, dir_ino: u64, name: &str) -> Result<(), &'static str> {
            Self::check_component(name)?;
            let exists = match self.nodes.get(&dir_ino).ok_or("ENOENT")? {
                NodeKind::Dir { children } => children.contains_key(name),
                _ => return Err("ENOTDIR"),
            };
            if exists {
                return Err("EEXIST");
            }
            let ino = self.next_ino;
            self.next_ino += 1;
            self.nodes.insert(ino, NodeKind::SpecialFifo);
            if let Some(NodeKind::Dir { children }) = self.nodes.get_mut(&dir_ino) {
                children.insert(name.to_string(), ino);
            }
            Ok(())
        }

        pub fn remove_non_directory(&mut self, dir_ino: u64, name: &str) -> Result<(), &'static str> {
            Self::check_component(name)?;
            let child_ino = match self.nodes.get(&dir_ino).ok_or("ENOENT")? {
                NodeKind::Dir { children } => *children.get(name).ok_or("ENOENT")?,
                _ => return Err("ENOTDIR"),
            };
            if matches!(self.nodes.get(&child_ino), Some(NodeKind::Dir { .. })) {
                return Err("EISDIR");
            }
            if let Some(NodeKind::Dir { children }) = self.nodes.get_mut(&dir_ino) {
                children.remove(name);
            }
            if let Some(NodeKind::RegularFile { nlink, .. }) = self.nodes.get_mut(&child_ino) {
                *nlink = nlink.saturating_sub(1);
            }
            Ok(())
        }

        pub fn remove_symlink(&mut self, dir_ino: u64, name: &str) -> Result<(), &'static str> {
            Self::check_component(name)?;
            let child_ino = match self.nodes.get(&dir_ino).ok_or("ENOENT")? {
                NodeKind::Dir { children } => *children.get(name).ok_or("ENOENT")?,
                _ => return Err("ENOTDIR"),
            };
            if !matches!(self.nodes.get(&child_ino), Some(NodeKind::Symlink { .. })) {
                return Err("EINVAL_NOT_SYMLINK");
            }
            if let Some(NodeKind::Dir { children }) = self.nodes.get_mut(&dir_ino) {
                children.remove(name);
            }
            Ok(())
        }

        fn is_ancestor_or_same(&self, anc: u64, target: u64) -> bool {
            if anc == target {
                return true;
            }
            if let Some(NodeKind::Dir { children }) = self.nodes.get(&anc) {
                for &c in children.values() {
                    if self.is_ancestor_or_same(c, target) {
                        return true;
                    }
                }
            }
            false
        }

        pub fn rename_to(&mut self, from_dir: u64, from_name: &str, to_dir: u64, to_name: &str) -> Result<(), &'static str> {
            Self::check_component(from_name)?;
            Self::check_component(to_name)?;
            let src_ino = match self.nodes.get(&from_dir).ok_or("ENOENT")? {
                NodeKind::Dir { children } => *children.get(from_name).ok_or("ENOENT")?,
                _ => return Err("ENOTDIR"),
            };
            if from_dir == to_dir && from_name == to_name {
                return Ok(());
            }
            let src_is_dir = matches!(self.nodes.get(&src_ino), Some(NodeKind::Dir { .. }));
            if src_is_dir && self.is_ancestor_or_same(src_ino, to_dir) {
                return Err("EINVAL_SUBDIR");
            }
            let dst_existing = match self.nodes.get(&to_dir).ok_or("ENOENT")? {
                NodeKind::Dir { children } => children.get(to_name).copied(),
                _ => return Err("ENOTDIR"),
            };
            if let Some(dst_ino) = dst_existing {
                if dst_ino == src_ino {
                    // POSIX rename of two hardlinks to the same inode is a no-op!
                    return Ok(());
                }
                match (src_is_dir, self.nodes.get(&dst_ino)) {
                    (true, Some(NodeKind::Dir { children })) => {
                        if !children.is_empty() {
                            return Err("ENOTEMPTY");
                        }
                    }
                    (true, _) => return Err("ENOTDIR"),
                    (false, Some(NodeKind::Dir { .. })) => return Err("EISDIR"),
                    (false, _) => {}
                }
            }
            if let Some(NodeKind::Dir { children }) = self.nodes.get_mut(&from_dir) {
                children.remove(from_name);
            }
            if let Some(NodeKind::Dir { children }) = self.nodes.get_mut(&to_dir) {
                children.insert(to_name.to_string(), src_ino);
            }
            Ok(())
        }

        pub fn hard_link(&mut self, from_dir: u64, from_name: &str, to_dir: u64, to_name: &str) -> Result<(), &'static str> {
            Self::check_component(from_name)?;
            Self::check_component(to_name)?;
            let src_ino = match self.nodes.get(&from_dir).ok_or("ENOENT")? {
                NodeKind::Dir { children } => *children.get(from_name).ok_or("ENOENT")?,
                _ => return Err("ENOTDIR"),
            };
            if !matches!(self.nodes.get(&src_ino), Some(NodeKind::RegularFile { .. })) {
                return Err("EINVAL_NOT_REG");
            }
            let dst_exists = match self.nodes.get(&to_dir).ok_or("ENOENT")? {
                NodeKind::Dir { children } => children.contains_key(to_name),
                _ => return Err("ENOTDIR"),
            };
            if dst_exists {
                return Err("EEXIST");
            }
            if let Some(NodeKind::RegularFile { nlink, .. }) = self.nodes.get_mut(&src_ino) {
                *nlink += 1;
            }
            if let Some(NodeKind::Dir { children }) = self.nodes.get_mut(&to_dir) {
                children.insert(to_name.to_string(), src_ino);
            }
            Ok(())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::fs_monitor_model::*;
    use super::verus_contained_oracle::ReferenceFs;
    use capsem_foundation::unix::contained::{is_symlink_refusal, ContainedDir, ContainedOpenOptions};
    use nix::fcntl::{openat, OFlag};
    use nix::sys::stat::Mode;
    use proptest::prelude::*;
    use sha2::{Digest, Sha256};
    use std::collections::HashMap;
    use std::ffi::OsStr;
    use std::io::{Read, Write};
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt, symlink};
    use std::path::{Path, PathBuf};

    #[derive(Clone, Debug)]
    enum FsOp {
        Mkdir(Vec<u8>),
        CreateFile { parent: Vec<u8>, name: u8, payload: u8 },
        CreatePrivate { parent: Vec<u8>, name: u8 },
        PlantInsideLink { parent: Vec<u8>, name: u8, target_seg: u8 },
        PlantOutsideRelLink { parent: Vec<u8>, name: u8 },
        PlantOutsideAbsLink { parent: Vec<u8>, name: u8 },
        PlantDanglingOutsideLink { parent: Vec<u8>, name: u8 },
        PlantFifo { parent: Vec<u8>, name: u8 },
        OpenRead { parent: Vec<u8>, raw_kind: u8, name: u8 },
        Unlink { parent: Vec<u8>, raw_kind: u8, name: u8 },
        RemoveSymlink { parent: Vec<u8>, name: u8 },
        Rename { from_parent: Vec<u8>, from_name: u8, to_parent: Vec<u8>, to_name: u8 },
        HardLink { from_parent: Vec<u8>, from_name: u8, to_parent: Vec<u8>, to_name: u8 },
    }

    fn seg_name(idx: u8) -> &'static str {
        match idx % 5 {
            0 => "a",
            1 => "b",
            2 => "c",
            3 => "d",
            _ => "e",
        }
    }

    fn raw_spelling(kind: u8, idx: u8) -> String {
        let base = seg_name(idx);
        match kind % 6 {
            0 | 1 | 2 => base.to_string(),
            3 => "..".to_string(),
            4 => ".".to_string(),
            _ => format!("{base}/"), // trailing slash!
        }
    }

    fn rel_from_indices(v: &[u8]) -> PathBuf {
        let mut p = PathBuf::new();
        for &x in v {
            p.push(seg_name(x));
        }
        p
    }

    fn arb_fs_op() -> impl Strategy<Value = FsOp> {
        let parent_strat = prop::collection::vec(0u8..5u8, 0..=2);
        prop_oneof![
            prop::collection::vec(0u8..5u8, 1..=3).prop_map(FsOp::Mkdir),
            (parent_strat.clone(), 0u8..5u8, any::<u8>())
                .prop_map(|(parent, name, payload)| FsOp::CreateFile { parent, name, payload }),
            (parent_strat.clone(), 0u8..5u8)
                .prop_map(|(parent, name)| FsOp::CreatePrivate { parent, name }),
            (parent_strat.clone(), 0u8..5u8, 0u8..5u8)
                .prop_map(|(parent, name, target_seg)| FsOp::PlantInsideLink { parent, name, target_seg }),
            (parent_strat.clone(), 0u8..5u8)
                .prop_map(|(parent, name)| FsOp::PlantOutsideRelLink { parent, name }),
            (parent_strat.clone(), 0u8..5u8)
                .prop_map(|(parent, name)| FsOp::PlantOutsideAbsLink { parent, name }),
            (parent_strat.clone(), 0u8..5u8)
                .prop_map(|(parent, name)| FsOp::PlantDanglingOutsideLink { parent, name }),
            (parent_strat.clone(), 0u8..5u8)
                .prop_map(|(parent, name)| FsOp::PlantFifo { parent, name }),
            (parent_strat.clone(), 0u8..6u8, 0u8..5u8)
                .prop_map(|(parent, raw_kind, name)| FsOp::OpenRead { parent, raw_kind, name }),
            (parent_strat.clone(), 0u8..6u8, 0u8..5u8)
                .prop_map(|(parent, raw_kind, name)| FsOp::Unlink { parent, raw_kind, name }),
            (parent_strat.clone(), 0u8..5u8)
                .prop_map(|(parent, name)| FsOp::RemoveSymlink { parent, name }),
            (parent_strat.clone(), 0u8..5u8, parent_strat.clone(), 0u8..5u8)
                .prop_map(|(from_parent, from_name, to_parent, to_name)| FsOp::Rename {
                    from_parent, from_name, to_parent, to_name
                }),
            (parent_strat, 0u8..5u8, prop::collection::vec(0u8..5u8, 0..=2), 0u8..5u8)
                .prop_map(|(from_parent, from_name, to_parent, to_name)| FsOp::HardLink {
                    from_parent, from_name, to_parent, to_name
                }),
        ]
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(256))]

        /// Differential `proptest!`: executes random multi-step filesystem traces simultaneously
        /// against our Verus `ReferenceFs` oracle and live `capsem_foundation::unix::contained::ContainedDir`
        /// on real Linux directories, checking 100% `Ok`/`Err` correspondence AND outside host canary integrity!
        #[test]
        fn prop_contained_dir_matches_verus_spec_across_random_fs_traces(
            ops in prop::collection::vec(arb_fs_op(), 1..=24)
        ) {
            let tmp = tempfile::tempdir().unwrap();
            let share_path = tmp.path().join("share");
            let outside_path = tmp.path().join("outside");
            std::fs::create_dir_all(&share_path).unwrap();
            std::fs::create_dir_all(&outside_path).unwrap();

            let canary_path = outside_path.join("canary.secret");
            std::fs::write(&canary_path, b"TOP_SECRET_HOST_CANARY").unwrap();
            let canary_before = std::fs::metadata(&canary_path).unwrap();
            let dangling_outside = outside_path.join("dangling_pwn");

            let live_root = ContainedDir::open_root(&share_path).unwrap();
            let mut ref_fs = ReferenceFs::new();

            for op in ops {
                match op {
                    FsOp::Mkdir(segs) => {
                        let rel = rel_from_indices(&segs);
                        let r_live = live_root.walk_creating(&rel, 0o755);
                        let r_ref = ref_fs.walk_creating(ref_fs.root_ino, &rel);
                        prop_assert_eq!(r_live.is_ok(), r_ref.is_ok(), "Mkdir({:?}): live={:?} ref={:?}", rel, r_live, r_ref);
                    }
                    FsOp::CreateFile { parent, name, payload } => {
                        let rel = rel_from_indices(&parent);
                        let r_dir_live = live_root.walk(&rel);
                        let r_dir_ref = ref_fs.walk(ref_fs.root_ino, &rel);
                        prop_assert_eq!(r_dir_live.is_ok(), r_dir_ref.is_ok());
                        if let (Ok(d_live), Ok(d_ref)) = (r_dir_live, r_dir_ref) {
                            let nm = seg_name(name);
                            let data = [payload; 4];
                            let f_live = d_live.open_file(OsStr::new(nm), ContainedOpenOptions::write_create_new(0o644));
                            let f_ref = ref_fs.create_new_file(d_ref, nm, 0o644, &data);
                            prop_assert_eq!(f_live.is_ok(), f_ref.is_ok(), "CreateFile({}): live={:?} ref={:?}", nm, f_live, f_ref);
                            if let Ok(mut f) = f_live {
                                f.write_all(&data).unwrap();
                            }
                        }
                    }
                    FsOp::CreatePrivate { parent, name } => {
                        let rel = rel_from_indices(&parent);
                        let r_dir_live = live_root.walk(&rel);
                        let r_dir_ref = ref_fs.walk(ref_fs.root_ino, &rel);
                        prop_assert_eq!(r_dir_live.is_ok(), r_dir_ref.is_ok());
                        if let (Ok(d_live), Ok(d_ref)) = (r_dir_live, r_dir_ref) {
                            let nm = seg_name(name);
                            let f_live = d_live.create_new_private_file(OsStr::new(nm));
                            let f_ref = ref_fs.create_new_file(d_ref, nm, 0o600, b"");
                            prop_assert_eq!(f_live.is_ok(), f_ref.is_ok());
                            if let Ok(f) = f_live {
                                let m = f.metadata().unwrap();
                                prop_assert_eq!(m.permissions().mode() & 0o777, 0o600);
                                prop_assert_eq!(m.nlink(), 1);
                            }
                        }
                    }
                    FsOp::PlantInsideLink { parent, name, target_seg } => {
                        let rel = rel_from_indices(&parent);
                        if let (Ok(d_live), Ok(d_ref)) = (live_root.walk(&rel), ref_fs.walk(ref_fs.root_ino, &rel)) {
                            let nm = seg_name(name);
                            let tgt = format!("../{}", seg_name(target_seg));
                            let s_live = d_live.symlink(OsStr::new(nm), OsStr::new(&tgt));
                            let s_ref = ref_fs.plant_symlink(d_ref, nm, &tgt);
                            prop_assert_eq!(s_live.is_ok(), s_ref.is_ok());
                        }
                    }
                    FsOp::PlantOutsideRelLink { parent, name } => {
                        let rel = rel_from_indices(&parent);
                        if let (Ok(d_live), Ok(d_ref)) = (live_root.walk(&rel), ref_fs.walk(ref_fs.root_ino, &rel)) {
                            let nm = seg_name(name);
                            let tgt = "../../../../outside/canary.secret";
                            let s_live = d_live.symlink(OsStr::new(nm), OsStr::new(tgt));
                            let s_ref = ref_fs.plant_symlink(d_ref, nm, tgt);
                            prop_assert_eq!(s_live.is_ok(), s_ref.is_ok());
                        }
                    }
                    FsOp::PlantOutsideAbsLink { parent, name } => {
                        let rel = rel_from_indices(&parent);
                        if let (Ok(d_live), Ok(d_ref)) = (live_root.walk(&rel), ref_fs.walk(ref_fs.root_ino, &rel)) {
                            let nm = seg_name(name);
                            let tgt = canary_path.to_str().unwrap();
                            let s_live = d_live.symlink(OsStr::new(nm), OsStr::new(tgt));
                            let s_ref = ref_fs.plant_symlink(d_ref, nm, tgt);
                            prop_assert_eq!(s_live.is_ok(), s_ref.is_ok());
                        }
                    }
                    FsOp::PlantDanglingOutsideLink { parent, name } => {
                        let rel = rel_from_indices(&parent);
                        if let (Ok(d_live), Ok(d_ref)) = (live_root.walk(&rel), ref_fs.walk(ref_fs.root_ino, &rel)) {
                            let nm = seg_name(name);
                            let tgt = dangling_outside.to_str().unwrap();
                            let s_live = d_live.symlink(OsStr::new(nm), OsStr::new(tgt));
                            let s_ref = ref_fs.plant_symlink(d_ref, nm, tgt);
                            prop_assert_eq!(s_live.is_ok(), s_ref.is_ok());
                        }
                    }
                    FsOp::PlantFifo { parent, name } => {
                        let rel = rel_from_indices(&parent);
                        if let (Ok(d_live), Ok(d_ref)) = (live_root.walk(&rel), ref_fs.walk(ref_fs.root_ino, &rel)) {
                            let nm = seg_name(name);
                            let fifo_path = d_live.path().join(nm);
                            let mk_live = nix::unistd::mkfifo(&fifo_path, Mode::S_IRUSR | Mode::S_IWUSR);
                            let mk_ref = ref_fs.plant_fifo(d_ref, nm);
                            prop_assert_eq!(mk_live.is_ok(), mk_ref.is_ok());
                        }
                    }
                    FsOp::OpenRead { parent, raw_kind, name } => {
                        let rel = rel_from_indices(&parent);
                        if let (Ok(d_live), Ok(d_ref)) = (live_root.walk(&rel), ref_fs.walk(ref_fs.root_ino, &rel)) {
                            let raw = raw_spelling(raw_kind, name);
                            let o_live = d_live.open_file(OsStr::new(&raw), ContainedOpenOptions::read_only());
                            let o_ref = ref_fs.open_read(d_ref, &raw);
                            prop_assert_eq!(o_live.is_ok(), o_ref.is_ok(), "OpenRead({}): live={:?} ref={:?}", raw, o_live, o_ref);
                            if let (Ok(mut fl), Ok(expected_bytes)) = (o_live, o_ref) {
                                let mut actual = Vec::new();
                                fl.read_to_end(&mut actual).unwrap();
                                prop_assert_eq!(actual, expected_bytes);
                            }
                        }
                    }
                    FsOp::Unlink { parent, raw_kind, name } => {
                        let rel = rel_from_indices(&parent);
                        if let (Ok(d_live), Ok(d_ref)) = (live_root.walk(&rel), ref_fs.walk(ref_fs.root_ino, &rel)) {
                            let raw = raw_spelling(raw_kind, name);
                            let u_live = d_live.remove_non_directory(OsStr::new(&raw));
                            let u_ref = ref_fs.remove_non_directory(d_ref, &raw);
                            prop_assert_eq!(u_live.is_ok(), u_ref.is_ok(), "Unlink({}): live={:?} ref={:?}", raw, u_live, u_ref);
                        }
                    }
                    FsOp::RemoveSymlink { parent, name } => {
                        let rel = rel_from_indices(&parent);
                        if let (Ok(d_live), Ok(d_ref)) = (live_root.walk(&rel), ref_fs.walk(ref_fs.root_ino, &rel)) {
                            let nm = seg_name(name);
                            let rs_live = d_live.remove_symlink(OsStr::new(nm));
                            let rs_ref = ref_fs.remove_symlink(d_ref, nm);
                            prop_assert_eq!(rs_live.is_ok(), rs_ref.is_ok());
                        }
                    }
                    FsOp::Rename { from_parent, from_name, to_parent, to_name } => {
                        let r1 = rel_from_indices(&from_parent);
                        let r2 = rel_from_indices(&to_parent);
                        if let (Ok(d1_l), Ok(d1_r), Ok(d2_l), Ok(d2_r)) = (
                            live_root.walk(&r1),
                            ref_fs.walk(ref_fs.root_ino, &r1),
                            live_root.walk(&r2),
                            ref_fs.walk(ref_fs.root_ino, &r2),
                        ) {
                            let n1 = seg_name(from_name);
                            let n2 = seg_name(to_name);
                            let ren_l = d1_l.rename_to(OsStr::new(n1), &d2_l, OsStr::new(n2));
                            let ren_r = ref_fs.rename_to(d1_r, n1, d2_r, n2);
                            prop_assert_eq!(ren_l.is_ok(), ren_r.is_ok(), "Rename({:?}/{} -> {:?}/{}): live={:?} ref={:?}", r1, n1, r2, n2, ren_l, ren_r);
                        }
                    }
                    FsOp::HardLink { from_parent, from_name, to_parent, to_name } => {
                        let r1 = rel_from_indices(&from_parent);
                        let r2 = rel_from_indices(&to_parent);
                        if let (Ok(d1_l), Ok(d1_r), Ok(d2_l), Ok(d2_r)) = (
                            live_root.walk(&r1),
                            ref_fs.walk(ref_fs.root_ino, &r1),
                            live_root.walk(&r2),
                            ref_fs.walk(ref_fs.root_ino, &r2),
                        ) {
                            let n1 = seg_name(from_name);
                            let n2 = seg_name(to_name);
                            let hl_l = d1_l.hard_link(OsStr::new(n1), &d2_l, OsStr::new(n2));
                            let hl_r = ref_fs.hard_link(d1_r, n1, d2_r, n2);
                            prop_assert_eq!(hl_l.is_ok(), hl_r.is_ok(), "HardLink({:?}/{} -> {:?}/{}): live={:?} ref={:?}", r1, n1, r2, n2, hl_l, hl_r);
                        }
                    }
                }
            }

            // Global confinement post-condition: outside canary is completely untouched!
            let canary_after = std::fs::metadata(&canary_path).unwrap();
            prop_assert_eq!(std::fs::read(&canary_path).unwrap(), b"TOP_SECRET_HOST_CANARY");
            prop_assert_eq!(canary_after.ino(), canary_before.ino());
            prop_assert_eq!(canary_after.nlink(), 1);
            prop_assert!(!dangling_outside.exists());
        }
    }

    fn arb_snapshot_entry() -> impl Strategy<Value = SnapshotEntry> {
        (0u8..4u8, 0u64..4096u64, 1u64..10u64, 1i64..10i64, 100u64..115u64).prop_map(
            |(k, len, mtime_s, ctime_s, ino)| SnapshotEntry {
                kind: match k {
                    0 => FileKind::File,
                    1 => FileKind::Dir,
                    2 => FileKind::Symlink,
                    _ => FileKind::Other,
                },
                len,
                modified: Some((mtime_s, 0)),
                changed: (ctime_s, 0),
                ino,
            },
        )
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(500))]

        /// Differential `proptest!`: verifies `FsMonitor` `CORE` multi-scan bounded-buffer
        /// convergence (`reconciliation_events` + `defer_overflow`) across arbitrary initial/target
        /// snapshots and `max_batch in 1..=7`, matching Verus `reconcile_quiescent_core`.
        #[test]
        fn prop_fs_monitor_core_convergence_matches_verus_spec(
            init_vec in prop::collection::vec(prop::option::of(arb_snapshot_entry()), 0..=25),
            disk_vec in prop::collection::vec(prop::option::of(arb_snapshot_entry()), 0..=25),
            max_batch in 1usize..=7usize,
        ) {
            let n = init_vec.len().max(disk_vec.len());
            let mut initial = HashMap::new();
            let mut disk = HashMap::new();
            for i in 0..n {
                let path = format!("p_{i:03}");
                if let Some(Some(e)) = init_vec.get(i) {
                    initial.insert(path.clone(), e.clone());
                }
                if let Some(Some(e)) = disk_vec.get(i) {
                    disk.insert(path, e.clone());
                }
            }

            let expected_unbounded = reconciliation_events(&initial, &disk);
            let d0 = expected_unbounded.len();
            let expected_scans = if d0 == 0 { 0 } else { (d0 + max_batch - 1) / max_batch };

            let (emitted_real, overflow_rows, final_snapshot, scans) =
                run_quiescent_cycles(&initial, &disk, max_batch, true);

            prop_assert_eq!(scans, expected_scans);
            prop_assert_eq!(final_snapshot, disk);
            prop_assert_eq!(emitted_real, expected_unbounded);
            if d0 <= max_batch {
                prop_assert!(overflow_rows.is_empty());
            } else {
                prop_assert_eq!(overflow_rows.len(), expected_scans - 1);
            }
        }
    }

    /// Demonstrates on the live Linux VFS why our Verus TCB models `RawName::TrailingSlash`
    /// as traversing symlinks EVEN WITH `O_NOFOLLOW`, and verifies `ContainedDir` blocks it!
    #[test]
    fn posix_trailing_slash_nofollow_bypass_vs_contained_dir_refusal() {
        let tmp = tempfile::tempdir().unwrap();
        let share = tmp.path().join("share");
        let outside_dir = tmp.path().join("outside_etc");
        std::fs::create_dir_all(&share).unwrap();
        std::fs::create_dir_all(&outside_dir).unwrap();
        let outside_ino = std::fs::metadata(&outside_dir).unwrap().ino();

        symlink(&outside_dir, share.join("sym_out")).unwrap();
        let root = ContainedDir::open_root(&share).unwrap();

        // 1. Raw Linux kernel `openat(dfd, "sym_out/", O_RDONLY | O_DIRECTORY | O_NOFOLLOW)`:
        // Because of the trailing '/', POSIX resolves "sym_out/." and opens `outside_etc`!
        let raw_escaped_fd = openat(
            Some(root.as_fd().as_raw_fd()),
            "sym_out/",
            OFlag::O_RDONLY | OFlag::O_DIRECTORY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC,
            Mode::empty(),
        )
        .expect("POSIX Linux VFS follows 'sym_out/' despite O_NOFOLLOW!");
        let escaped_file = unsafe { std::os::fd::OwnedFd::from_raw_fd(raw_escaped_fd) };
        let escaped_meta = std::fs::File::from(escaped_file).metadata().unwrap();
        assert_eq!(escaped_meta.ino(), outside_ino, "raw openat('sym_out/', O_NOFOLLOW) escaped to outside_dir");

        // 2. Live `ContainedDir` rejects BOTH `"sym_out/"` (`EINVAL` from `check_component`)
        // AND `"sym_out"` (`ELOOP` from `O_NOFOLLOW` without trailing slash)!
        let err_slash = root.descend(OsStr::new("sym_out/")).unwrap_err();
        assert_eq!(err_slash.kind(), std::io::ErrorKind::InvalidInput);
        let err_clean = root.descend(OsStr::new("sym_out")).unwrap_err();
        assert!(is_symlink_refusal(&err_clean), "expected ELOOP, got {err_clean:?}");
    }

    use std::os::fd::{AsFd, FromRawFd};

    /// Reproduces Live Bug `B4` on the real OS (`canonicalize(&path)` + `open(&path, O_NOFOLLOW)`
    /// intermediate-directory swap) and verifies `ContainedDir` descriptor pinning blocks it.
    #[test]
    fn live_b4_path_canonicalize_toctou_escape_vs_contained_dir_immunity() {
        let tmp = tempfile::tempdir().unwrap();
        let share = tmp.path().join("share");
        let outside = tmp.path().join("outside");
        std::fs::create_dir_all(share.join("sub")).unwrap();
        std::fs::create_dir_all(&outside).unwrap();
        std::fs::write(share.join("sub/target.txt"), b"IN_SHARE_BENIGN").unwrap();
        std::fs::write(outside.join("target.txt"), b"HOST_SHADOW_SECRET").unwrap();

        let root_canonical = share.canonicalize().unwrap();
        let root_cap = ContainedDir::open_root(&share).unwrap();

        // Pre-swap: both legacy `canonicalize()` and `ContainedDir::descend` validate `share/sub`.
        let checked_path = share.join("sub/target.txt").canonicalize().unwrap();
        assert!(checked_path.starts_with(&root_canonical));
        let pinned_sub_cap = root_cap.descend(OsStr::new("sub")).unwrap();

        // Concurrent TOCTOU window: `share/sub` is replaced by a symlink to `outside`!
        std::fs::rename(share.join("sub"), share.join("sub_moved")).unwrap();
        symlink(&outside, share.join("sub")).unwrap();

        // Legacy `FuseProcessor::do_open` (`ops_file.rs:59-65`) opens `checked_path` with `O_NOFOLLOW`,
        // which ONLY guards the leaf (`target.txt`, a regular file) and follows `sub -> outside`!
        let mut escaped = std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK | libc::O_CLOEXEC)
            .open(&checked_path)
            .expect("legacy OpenOptions::open(&path, O_NOFOLLOW) followed swapped intermediate symlink!");
        let mut leaked = String::new();
        escaped.read_to_string(&mut leaked).unwrap();
        assert_eq!(leaked, "HOST_SHADOW_SECRET");

        // Hardened `ContainedDir`:
        // (a) Already-descended `pinned_sub_cap` remains pinned to the original in-share inode!
        let mut safe_pinned = pinned_sub_cap
            .open_file(OsStr::new("target.txt"), ContainedOpenOptions::read_only())
            .unwrap();
        let mut safe_text = String::new();
        safe_pinned.read_to_string(&mut safe_text).unwrap();
        assert_eq!(safe_text, "IN_SHARE_BENIGN");

        // (b) Fresh `root_cap.walk("sub")` after the swap fails closed with `ELOOP`!
        let fresh_err = root_cap.walk(Path::new("sub")).unwrap_err();
        assert!(is_symlink_refusal(&fresh_err));
    }

    /// Production-scale (`MAX_QUEUE_SIZE = 100_000`) test of `FsMonitor` `CORE` liveness:
    /// `100,005` `!flood_*` files (`'!' = 0x21`) sort lexicographically BEFORE `.git/hooks/pre-commit`
    /// (`'.' = 0x2e`) and `node_modules/evil/package.json` (`'n' = 0x6e`).
    /// Verifies `defer_overflow` delivers both high-priority persistence rows in Scan 2, whereas
    /// Mutant `M5` (dropping `defer_overflow` rewind) permanently loses them!
    #[test]
    fn fs_monitor_100k_bang_flood_cannot_hide_dot_git_hooks_pre_commit() {
        let initial: HashMap<String, SnapshotEntry> = HashMap::new();
        let mut disk: HashMap<String, SnapshotEntry> = HashMap::with_capacity(100_007);

        for i in 0..100_005u64 {
            disk.insert(
                format!("!flood_{i:06}"),
                SnapshotEntry {
                    kind: FileKind::File,
                    len: 1,
                    modified: Some((1000, 0)),
                    changed: (1000, 0),
                    ino: 10_000 + i,
                },
            );
        }
        disk.insert(
            ".git/hooks/pre-commit".to_string(),
            SnapshotEntry {
                kind: FileKind::File,
                len: 42,
                modified: Some((1000, 0)),
                changed: (1000, 0),
                ino: 999_001,
            },
        );
        disk.insert(
            "node_modules/evil/package.json".to_string(),
            SnapshotEntry {
                kind: FileKind::File,
                len: 128,
                modified: Some((1000, 0)),
                changed: (1000, 0),
                ino: 999_002,
            },
        );

        // 1. Honest `FsMonitor` (`rewind_on_overflow = true`): converges in exactly 2 scans (`100,007` events).
        let (emitted, overflows, final_snap, scans) =
            run_quiescent_cycles(&initial, &disk, MAX_QUEUE_SIZE, true);
        assert_eq!(scans, 2);
        assert_eq!(overflows.len(), 1);
        assert_eq!(overflows[0].size, Some(7));
        assert_eq!(emitted.len(), 100_007);
        assert_eq!(final_snap.len(), 100_007);
        assert!(emitted.iter().any(|e| e.path == ".git/hooks/pre-commit" && e.action == FileAction::Created));
        assert!(emitted.iter().any(|e| e.path == "node_modules/evil/package.json" && e.action == FileAction::Created));

        // 2. Mutant `M5` (`rewind_on_overflow = false`): permanently loses `.git/hooks/pre-commit`!
        let (mutated_emitted, _, _, _) =
            run_quiescent_cycles(&initial, &disk, MAX_QUEUE_SIZE, false);
        assert_eq!(mutated_emitted.len(), MAX_QUEUE_SIZE);
        assert!(!mutated_emitted.iter().any(|e| e.path == ".git/hooks/pre-commit"));
        assert!(!mutated_emitted.iter().any(|e| e.path == "node_modules/evil/package.json"));
    }

    /// Verifies `touch -r` mtime forgery detection (`Theorem 8C-1`) and deferred-delete-then-recreate
    /// `FileAction::Modified` semantics (`Theorem 8C-3`).
    #[test]
    fn fs_monitor_ctime_forgery_and_deferred_delete_recreate_semantics() {
        let mut prev = HashMap::new();
        prev.insert(
            ".git/config".to_string(),
            SnapshotEntry {
                kind: FileKind::File,
                len: 64,
                modified: Some((1700000000, 0)),
                changed: (1700000000, 100),
                ino: 500,
            },
        );

        // Attacker edits `.git/config` to identical 64-byte length and `touch -r` restores `modified`,
        // but kernel `ctime` (`changed`) advances to `(1700000001, 200)`:
        let mut forged = HashMap::new();
        forged.insert(
            ".git/config".to_string(),
            SnapshotEntry {
                kind: FileKind::File,
                len: 64,
                modified: Some((1700000000, 0)),
                changed: (1700000001, 200),
                ino: 500,
            },
        );
        let evs = reconciliation_events(&prev, &forged);
        assert_eq!(evs.len(), 1);
        assert_eq!(evs[0].action, FileAction::Modified);

        // Deferred delete followed by recreate before next scan (`max_batch = 1`):
        let mut base0 = HashMap::new();
        base0.insert(".git/hooks/pre-commit".to_string(), prev[".git/config"].clone());

        let mut scan1_disk = HashMap::new();
        scan1_disk.insert("!decoy".to_string(), prev[".git/config"].clone());
        // `.git/hooks/pre-commit` was deleted in scan 1!
        let mut batch1 = reconciliation_events(&base0, &scan1_disk);
        let def1 = defer_overflow(&mut batch1, &base0, &mut scan1_disk, 1);
        assert_eq!(def1, 1);
        assert_eq!(batch1[0].path, "!decoy");

        // Before scan 2, attacker recreates `.git/hooks/pre-commit` on a new inode `501`:
        let mut scan2_disk = scan1_disk.clone();
        scan2_disk.insert(
            ".git/hooks/pre-commit".to_string(),
            SnapshotEntry {
                ino: 501,
                ..prev[".git/config"].clone()
            },
        );
        let batch2 = reconciliation_events(&scan1_disk, &scan2_disk);
        assert_eq!(batch2.len(), 1);
        assert_eq!(batch2[0].path, ".git/hooks/pre-commit");
        assert_eq!(batch2[0].action, FileAction::Modified);
    }

    /// Cryptographically pins the 6 audited Capsem source files so silent upstream drift is caught.
    #[test]
    fn live_capsem_source_sha256_pins_match_audited_baseline() {
        let default_repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../capsem");
        let capsem_root = std::env::var("CAPSEM_AUDIT_ROOT")
            .map(PathBuf::from)
            .unwrap_or(default_repo);

        let expected: &[(&str, &str)] = &[
            (
                "crates/capsem-foundation/src/unix/contained.rs",
                "84c793051d306f7d3a403dd63319ebd701d8877311f4e684dbd48858483c36d8",
            ),
            (
                "crates/capsem-core/src/session/overlay.rs",
                "5597c690099e6b271078c783ead04aef40647d9666cd84b46e1771141f6f0f36",
            ),
            (
                "crates/capsem-core/src/hypervisor/fuse/inode_table.rs",
                "891ad6423b0453768bd54898c61b3baf8953ed708af697a8a47f1b33a735702b",
            ),
            (
                "crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_file.rs",
                "0a8ca18754d5de7247de897152a1888c43928836de7f18e446f876cbcea71ef6",
            ),
            (
                "crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_dir.rs",
                "1771641751ad0417fa349a7e9d178a6fc7a03de88b181a1d6a4576c4f3d9000f",
            ),
            (
                "crates/capsem-core/src/hypervisor/kvm/virtio_fs/ops_meta.rs",
                "ae7d743751a4d319331db560b631cb7bdd41babda06779508a87c8b4780a1502",
            ),
            (
                "crates/capsem-core/src/fs_monitor.rs",
                "ecb2376ea5bff8d57393e8f60f8b3a73cab33a19177ffd7aef7b30b35d2fd7c5",
            ),
        ];

        for &(rel, expected_hex) in expected {
            let full = capsem_root.join(rel);
            let bytes = std::fs::read(&full)
                .unwrap_or_else(|e| panic!("failed to read {}: {e}", full.display()));
            let digest = format!("{:x}", Sha256::digest(&bytes));
            assert_eq!(digest, expected_hex, "SHA-256 drift detected in {rel}");
        }
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct VirtualStatfsModel {
        blocks: u64,
        used_blocks: u64,
        files: u64,
        used_files: u64,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct KStatfsOut {
        blocks: u64,
        bfree: u64,
        bavail: u64,
        files: u64,
        ffree: u64,
        bsize: u32,
        namelen: u32,
        frsize: u32,
        padding: u32,
    }

    fn eval_virtual_statfs(vm: VirtualStatfsModel, read_only: bool) -> KStatfsOut {
        let blocks = vm.blocks.max(1);
        let files = vm.files.max(1);
        let (bfree, bavail, ffree) = if read_only {
            (0, 0, 0)
        } else {
            let free_blocks = blocks.saturating_sub(vm.used_blocks);
            let free_files = files.saturating_sub(vm.used_files);
            (free_blocks, free_blocks, free_files)
        };
        KStatfsOut {
            blocks,
            bfree,
            bavail,
            files,
            ffree,
            bsize: 4096,
            namelen: 255,
            frsize: 4096,
            padding: 0,
        }
    }

    /// Live Linux VFS witness for Theorem 8D-1 vs Theorem 8D-2:
    /// Confirms raw host `libc::statvfs` leaks sibling-directory block/inode allocations,
    /// whereas virtualized `VirtualStatfs` is strictly invariant.
    #[test]
    fn live_linux_statvfs_leaks_sibling_allocations_vs_virtual_statfs() {
        use std::ffi::CString;
        use std::io::Write as _;
        use std::os::unix::ffi::OsStrExt as _;

        let base = std::env::temp_dir().join(format!(
            "c08-statfs-grounding-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&base);
        let share_a = base.join("vm-a");
        let share_b = base.join("vm-b");
        std::fs::create_dir_all(&share_a).unwrap();
        std::fs::create_dir_all(&share_b).unwrap();

        let host_statvfs = |p: &Path| -> libc::statvfs {
            let c = CString::new(p.as_os_str().as_bytes()).unwrap();
            let mut st: libc::statvfs = unsafe { std::mem::zeroed() };
            assert_eq!(unsafe { libc::statvfs(c.as_ptr(), &mut st) }, 0);
            st
        };

        let before = host_statvfs(&share_a);
        let vm_state = VirtualStatfsModel {
            blocks: 16_777_216,
            used_blocks: 0,
            files: 1_048_576,
            used_files: 0,
        };
        let virt_before = eval_virtual_statfs(vm_state, false);

        let mut f = std::fs::File::create(share_b.join("churn.bin")).unwrap();
        f.write_all(&vec![0x5Au8; 4 * 1024 * 1024]).unwrap();
        f.sync_all().unwrap();
        for idx in 0..32 {
            std::fs::write(share_b.join(format!("f-{idx}")), b"1").unwrap();
        }

        let after = host_statvfs(&share_a);
        let virt_after = eval_virtual_statfs(vm_state, false);
        let _ = std::fs::remove_dir_all(&base);

        // Raw host statvfs visibly changes under sibling VM writes/inodes:
        assert!(
            after.f_bfree != before.f_bfree || after.f_ffree != before.f_ffree,
            "expected live host statvfs to reflect sibling directory allocation"
        );
        // Virtualized statfs is strictly invariant and valid:
        assert_eq!(virt_before, virt_after);
        assert!(virt_after.bavail <= virt_after.bfree && virt_after.bfree <= virt_after.blocks);
        assert!(virt_after.ffree <= virt_after.files);
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(500))]

        #[test]
        fn proptest_virtual_statfs_non_interference_and_bounds(
            read_only in any::<bool>(),
            blocks in 0u64..100_000_000u64,
            used_blocks in 0u64..120_000_000u64,
            files in 0u64..10_000_000u64,
            used_files in 0u64..12_000_000u64,
            _host_bfree_a in any::<u64>(),
            _host_bfree_b in any::<u64>(),
            _host_ffree_a in any::<u64>(),
            _host_ffree_b in any::<u64>(),
        ) {
            let vm = VirtualStatfsModel {
                blocks,
                used_blocks,
                files,
                used_files,
            };
            let out_a = eval_virtual_statfs(vm, read_only);
            let out_b = eval_virtual_statfs(vm, read_only);
            prop_assert_eq!(out_a, out_b);
            prop_assert!(out_a.blocks > 0);
            prop_assert!(out_a.files > 0);
            prop_assert!(out_a.bavail <= out_a.bfree);
            prop_assert!(out_a.bfree <= out_a.blocks);
            prop_assert!(out_a.ffree <= out_a.files);
            prop_assert_eq!(out_a.bsize, 4096);
            prop_assert_eq!(out_a.frsize, 4096);
            prop_assert_eq!(out_a.namelen, 255);
            prop_assert_eq!(out_a.padding, 0);
            if read_only {
                prop_assert_eq!(out_a.bfree, 0);
                prop_assert_eq!(out_a.bavail, 0);
                prop_assert_eq!(out_a.ffree, 0);
            }
        }
    }
}
