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

//! Target 3: Capability-typed `ContainedDir` confinement in `virtio_fs` (Live Gap `B4`).
//!
//! Models and tests both:
//! 1. The legacy path-based `canonicalize(&path)` + `open(&path, O_NOFOLLOW)` sequence in
//!    `FuseProcessor::do_open`, exhibiting the exact 2-actor intermediate-directory swap
//!    TOCTOU trace where `O_NOFOLLOW` on the leaf fails to catch a swapped parent `sub/`;
//! 2. The capability-typed `ContainedRoot` + stack-bounded intra-workspace symlink resolver
//!    (`openat(..., O_DIRECTORY | O_NOFOLLOW)` + `readlinkat`), where every hop holds a
//!    verified directory capability and `FuseOpenTarget` has a private constructor.

use std::collections::BTreeMap;
use std::path::{Component, Path};

pub const MAX_SYMLINK_HOPS: usize = 40;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FsError {
    NotFound,
    NotDir,
    SymlinkLoop,
    PermissionDenied,
    InvalidInput,
}

/// Deterministic POSIX inode graph supporting mid-operation adversarial mutations
/// between syscalls to test `B4` TOCTOU vs. descriptor-relative `openat` atomicity.
#[derive(Debug, Clone)]
pub enum NodeKind {
    Dir(BTreeMap<String, u64>),
    RegularFile { content: Vec<u8> },
    Symlink { target: String },
    Fifo,
}

#[derive(Debug, Clone)]
pub struct InodeGraph {
    next_ino: u64,
    nodes: BTreeMap<u64, NodeKind>,
}

/// Unforgeable open directory descriptor (models `OwnedFd` opened with `O_DIRECTORY | O_NOFOLLOW`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DirFd {
    ino: u64,
}

/// Unforgeable regular-file open capability (private inner inode; cannot be forged from a `PathBuf`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FuseOpenTarget {
    ino: u64,
}

impl FuseOpenTarget {
    pub const fn ino(self) -> u64 {
        self.ino
    }
}

/// Root-anchored capability wrapper (models `capsem_foundation::unix::contained::ContainedDir`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ContainedRoot {
    root_fd: DirFd,
}

impl InodeGraph {
    pub fn new_with_share_and_outside() -> (Self, u64, u64) {
        let mut g = Self {
            next_ino: 1,
            nodes: BTreeMap::new(),
        };
        let root_ino = g.alloc(NodeKind::Dir(BTreeMap::new()));
        let share_ino = g.alloc(NodeKind::Dir(BTreeMap::new()));
        let outside_ino = g.alloc(NodeKind::Dir(BTreeMap::new()));
        g.link(root_ino, "share", share_ino);
        g.link(root_ino, "outside", outside_ino);
        (g, share_ino, outside_ino)
    }

    pub fn alloc(&mut self, kind: NodeKind) -> u64 {
        let ino = self.next_ino;
        self.next_ino += 1;
        self.nodes.insert(ino, kind);
        ino
    }

    pub fn link(&mut self, dir_ino: u64, name: &str, child_ino: u64) {
        if let Some(NodeKind::Dir(children)) = self.nodes.get_mut(&dir_ino) {
            children.insert(name.to_string(), child_ino);
        }
    }

    pub fn unlink(&mut self, dir_ino: u64, name: &str) {
        if let Some(NodeKind::Dir(children)) = self.nodes.get_mut(&dir_ino) {
            children.remove(name);
        }
    }

    /// Legacy path-based resolution (models `std::fs::canonicalize` from `/`).
    pub fn kernel_canonicalize(&self, abs_path: &str) -> Result<(String, u64), FsError> {
        let mut stack: Vec<(String, u64)> = vec![(String::new(), 1)];
        let mut pending: Vec<String> = abs_path
            .split('/')
            .filter(|s| !s.is_empty())
            .rev()
            .map(str::to_string)
            .collect();
        let mut hops = 0usize;

        while let Some(seg) = pending.pop() {
            if seg == "." {
                continue;
            }
            if seg == ".." {
                if stack.len() > 1 {
                    stack.pop();
                }
                continue;
            }
            let cur_ino = stack.last().unwrap().1;
            let NodeKind::Dir(children) = self.nodes.get(&cur_ino).ok_or(FsError::NotDir)? else {
                return Err(FsError::NotDir);
            };
            let &next_ino = children.get(&seg).ok_or(FsError::NotFound)?;
            match self.nodes.get(&next_ino).ok_or(FsError::NotFound)? {
                NodeKind::Symlink { target } => {
                    hops += 1;
                    if hops > MAX_SYMLINK_HOPS {
                        return Err(FsError::SymlinkLoop);
                    }
                    if target.starts_with('/') {
                        stack.truncate(1);
                    }
                    for part in target.split('/').filter(|s| !s.is_empty()).rev() {
                        pending.push(part.to_string());
                    }
                }
                _ => stack.push((seg, next_ino)),
            }
        }
        let canonical = if stack.len() == 1 {
            "/".to_string()
        } else {
            format!(
                "/{}",
                stack[1..]
                    .iter()
                    .map(|(n, _)| n.as_str())
                    .collect::<Vec<_>>()
                    .join("/")
            )
        };
        Ok((canonical, stack.last().unwrap().1))
    }

    /// Legacy `open(&path, O_NOFOLLOW)`: follows intermediate symlinks, refuses final symlink!
    pub fn kernel_open_path_nofollow(&self, abs_path: &str) -> Result<u64, FsError> {
        let parts: Vec<&str> = abs_path.split('/').filter(|s| !s.is_empty()).collect();
        let Some((&leaf, parents)) = parts.split_last() else {
            return Err(FsError::InvalidInput);
        };
        let parent_path = format!("/{}", parents.join("/"));
        let (_, parent_ino) = self.kernel_canonicalize(&parent_path)?;
        let NodeKind::Dir(children) = self.nodes.get(&parent_ino).ok_or(FsError::NotDir)? else {
            return Err(FsError::NotDir);
        };
        let &target_ino = children.get(leaf).ok_or(FsError::NotFound)?;
        match self.nodes.get(&target_ino).ok_or(FsError::NotFound)? {
            NodeKind::Symlink { .. } => Err(FsError::SymlinkLoop),
            NodeKind::RegularFile { .. } => Ok(target_ino),
            _ => Err(FsError::PermissionDenied),
        }
    }

    pub fn open_contained_root(&self, share_ino: u64) -> Result<ContainedRoot, FsError> {
        match self.nodes.get(&share_ino) {
            Some(NodeKind::Dir(_)) => Ok(ContainedRoot {
                root_fd: DirFd { ino: share_ino },
            }),
            _ => Err(FsError::NotDir),
        }
    }

    pub fn openat_dir_nofollow(&self, parent: DirFd, name: &str) -> Result<DirFd, FsError> {
        check_plain_name(name)?;
        let NodeKind::Dir(children) = self.nodes.get(&parent.ino).ok_or(FsError::NotDir)? else {
            return Err(FsError::NotDir);
        };
        let &ino = children.get(name).ok_or(FsError::NotFound)?;
        match self.nodes.get(&ino).ok_or(FsError::NotFound)? {
            NodeKind::Dir(_) => Ok(DirFd { ino }),
            NodeKind::Symlink { .. } => Err(FsError::SymlinkLoop),
            _ => Err(FsError::NotDir),
        }
    }

    pub fn readlinkat(&self, parent: DirFd, name: &str) -> Result<Option<String>, FsError> {
        check_plain_name(name)?;
        let NodeKind::Dir(children) = self.nodes.get(&parent.ino).ok_or(FsError::NotDir)? else {
            return Err(FsError::NotDir);
        };
        let &ino = children.get(name).ok_or(FsError::NotFound)?;
        match self.nodes.get(&ino).ok_or(FsError::NotFound)? {
            NodeKind::Symlink { target } => Ok(Some(target.clone())),
            _ => Ok(None),
        }
    }

    pub fn openat_regular_nofollow(
        &self,
        parent: DirFd,
        name: &str,
    ) -> Result<FuseOpenTarget, FsError> {
        check_plain_name(name)?;
        let NodeKind::Dir(children) = self.nodes.get(&parent.ino).ok_or(FsError::NotDir)? else {
            return Err(FsError::NotDir);
        };
        let &ino = children.get(name).ok_or(FsError::NotFound)?;
        match self.nodes.get(&ino).ok_or(FsError::NotFound)? {
            NodeKind::RegularFile { .. } => Ok(FuseOpenTarget { ino }),
            NodeKind::Symlink { .. } => Err(FsError::SymlinkLoop),
            _ => Err(FsError::PermissionDenied),
        }
    }
}

fn check_plain_name(name: &str) -> Result<(), FsError> {
    if name.is_empty() || name == "." || name == ".." || name.contains('/') || name.contains('\0') {
        return Err(FsError::InvalidInput);
    }
    Ok(())
}

impl ContainedRoot {
    /// Descriptor-anchored intra-workspace resolution + regular-file open (`O_NOFOLLOW` at every hop).
    ///
    /// Replaces `InodeTable::contained_target(&path)` + `OpenOptions::open(&path)`:
    /// - Never calls `canonicalize()` or passes a host pathname to `open(2)`.
    /// - Maintains an explicit stack of open `DirFd` capabilities rooted at `self.root_fd`.
    /// - Relative intra-workspace symlinks (`a/b`, `../sibling/file`) are resolved in user space
    ///   against the held `DirFd` stack (bounded by `MAX_SYMLINK_HOPS = 40`).
    /// - Attempting `..` above `self.root_fd` or any `/...` absolute symlink target fails closed
    ///   with `PermissionDenied` (`EACCES`).
    pub fn open_regular_resolved(
        &self,
        fs: &InodeGraph,
        rel: &Path,
        mut between_hops: impl FnMut(&mut InodeGraph, usize),
        fs_mut: &mut InodeGraph,
    ) -> Result<FuseOpenTarget, FsError> {
        let _ = fs;
        let mut dir_stack: Vec<DirFd> = vec![self.root_fd];
        let mut pending: Vec<String> = Vec::new();
        for comp in rel.components().rev() {
            match comp {
                Component::Normal(os) => {
                    pending.push(os.to_str().ok_or(FsError::InvalidInput)?.to_string())
                }
                _ => return Err(FsError::InvalidInput),
            }
        }
        if pending.is_empty() {
            return Err(FsError::PermissionDenied);
        }

        let mut hops = 0usize;
        let mut step_idx = 0usize;
        while let Some(seg) = pending.pop() {
            between_hops(fs_mut, step_idx);
            step_idx += 1;

            if seg == "." {
                continue;
            }
            if seg == ".." {
                if dir_stack.len() <= 1 {
                    return Err(FsError::PermissionDenied);
                }
                dir_stack.pop();
                continue;
            }

            let cur_fd = *dir_stack.last().unwrap();
            if let Some(target) = fs_mut.readlinkat(cur_fd, &seg)? {
                hops += 1;
                if hops > MAX_SYMLINK_HOPS {
                    return Err(FsError::SymlinkLoop);
                }
                let target_path = Path::new(&target);
                let mut target_segs = Vec::new();
                for comp in target_path.components() {
                    match comp {
                        Component::RootDir => return Err(FsError::PermissionDenied),
                        Component::CurDir => {}
                        Component::ParentDir => target_segs.push("..".to_string()),
                        Component::Normal(s) => {
                            target_segs.push(s.to_str().ok_or(FsError::InvalidInput)?.to_string())
                        }
                        Component::Prefix(_) => return Err(FsError::PermissionDenied),
                    }
                }
                for part in target_segs.into_iter().rev() {
                    pending.push(part);
                }
                continue;
            }

            if pending.is_empty() {
                return fs_mut.openat_regular_nofollow(cur_fd, &seg);
            }
            let child_fd = fs_mut.openat_dir_nofollow(cur_fd, &seg)?;
            dir_stack.push(child_fd);
        }
        Err(FsError::PermissionDenied)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn legacy_path_canonicalize_then_open_suffers_b4_intermediate_swap_toctou() {
        let (mut fs, share_ino, outside_ino) = InodeGraph::new_with_share_and_outside();
        let sub_ino = fs.alloc(NodeKind::Dir(BTreeMap::new()));
        let benign_ino = fs.alloc(NodeKind::RegularFile {
            content: b"benign".to_vec(),
        });
        let secret_ino = fs.alloc(NodeKind::RegularFile {
            content: b"HOST_SSH_KEY".to_vec(),
        });
        fs.link(share_ino, "sub", sub_ino);
        fs.link(sub_ino, "key", benign_ino);
        fs.link(outside_ino, "key", secret_ino);

        // Step 1 (check): legacy `contained_target` canonicalizes `/share/sub/key` -> inside `/share`!
        let (canonical, _) = fs.kernel_canonicalize("/share/sub/key").unwrap();
        assert!(canonical.starts_with("/share/"));

        // Step 2 (concurrent race before `open(&canonical, O_NOFOLLOW)`):
        // intermediate directory `sub` is swapped for a symlink to `/outside`.
        fs.unlink(share_ino, "sub");
        let symlink_ino = fs.alloc(NodeKind::Symlink {
            target: "/outside".into(),
        });
        fs.link(share_ino, "sub", symlink_ino);

        // Step 3 (use): `open("/share/sub/key", O_NOFOLLOW)` only applies `O_NOFOLLOW` to `key`,
        // following the intermediate symlink `sub -> /outside` and opening `secret_ino`!
        let opened_ino = fs.kernel_open_path_nofollow(&canonical).unwrap();
        assert_eq!(
            opened_ino, secret_ino,
            "legacy path-based open escapes share on intermediate directory swap (B4)"
        );
    }

    #[test]
    fn capability_contained_root_blocks_b4_swap_at_every_interleaving_point() {
        for swap_at_step in 0..=3 {
            let (mut fs, share_ino, outside_ino) = InodeGraph::new_with_share_and_outside();
            let sub_ino = fs.alloc(NodeKind::Dir(BTreeMap::new()));
            let benign_ino = fs.alloc(NodeKind::RegularFile {
                content: b"benign".to_vec(),
            });
            let secret_ino = fs.alloc(NodeKind::RegularFile {
                content: b"HOST_SSH_KEY".to_vec(),
            });
            fs.link(share_ino, "sub", sub_ino);
            fs.link(sub_ino, "key", benign_ino);
            fs.link(outside_ino, "key", secret_ino);

            let root = fs.open_contained_root(share_ino).unwrap();
            let fs_snapshot = fs.clone();
            let res = root.open_regular_resolved(
                &fs_snapshot,
                Path::new("sub/key"),
                |g, step| {
                    if step == swap_at_step {
                        g.unlink(share_ino, "sub");
                        let sym = g.alloc(NodeKind::Symlink {
                            target: "/outside".into(),
                        });
                        g.link(share_ino, "sub", sym);
                    }
                },
                &mut fs,
            );
            match res {
                // Swap happened before descending `sub`: `readlinkat` sees `/outside` -> `PermissionDenied`.
                Err(FsError::PermissionDenied) => {}
                // Swap happened *after* `sub` was already opened as `DirFd(sub_ino)`:
                // `openat(sub_fd, "key")` opens `benign_ino` inside the unlinked in-share dir, NEVER `secret_ino`!
                Ok(target) => assert_eq!(target.ino(), benign_ino),
                other => panic!("unexpected result at step {swap_at_step}: {other:?}"),
            }
        }
    }

    #[test]
    fn capability_contained_root_supports_intra_workspace_symlinks_and_rejects_escapes() {
        let (mut fs, share_ino, outside_ino) = InodeGraph::new_with_share_and_outside();
        let a_ino = fs.alloc(NodeKind::Dir(BTreeMap::new()));
        let b_ino = fs.alloc(NodeKind::Dir(BTreeMap::new()));
        let real_ino = fs.alloc(NodeKind::RegularFile {
            content: b"in-share".to_vec(),
        });
        let secret_ino = fs.alloc(NodeKind::RegularFile {
            content: b"outside-secret".to_vec(),
        });
        let rel_link = fs.alloc(NodeKind::Symlink {
            target: "../b/real.txt".into(),
        });
        let escape_rel = fs.alloc(NodeKind::Symlink {
            target: "../../outside/secret.txt".into(),
        });
        let escape_abs = fs.alloc(NodeKind::Symlink {
            target: "/outside/secret.txt".into(),
        });
        let self_loop = fs.alloc(NodeKind::Symlink {
            target: "loop".into(),
        });

        fs.link(share_ino, "a", a_ino);
        fs.link(share_ino, "b", b_ino);
        fs.link(b_ino, "real.txt", real_ino);
        fs.link(a_ino, "ok_link", rel_link);
        fs.link(a_ino, "escape_rel", escape_rel);
        fs.link(a_ino, "escape_abs", escape_abs);
        fs.link(share_ino, "loop", self_loop);
        fs.link(outside_ino, "secret.txt", secret_ino);

        let root = fs.open_contained_root(share_ino).unwrap();
        let snap = fs.clone();

        // Intra-workspace `../b/real.txt` resolves safely to `real_ino`.
        let ok = root
            .open_regular_resolved(&snap, Path::new("a/ok_link"), |_, _| {}, &mut fs)
            .unwrap();
        assert_eq!(ok.ino(), real_ino);

        // Relative `../../outside/secret.txt` pops above `root_fd` -> `PermissionDenied`.
        assert_eq!(
            root.open_regular_resolved(&snap, Path::new("a/escape_rel"), |_, _| {}, &mut fs),
            Err(FsError::PermissionDenied)
        );

        // Absolute `/outside/secret.txt` -> `PermissionDenied`.
        assert_eq!(
            root.open_regular_resolved(&snap, Path::new("a/escape_abs"), |_, _| {}, &mut fs),
            Err(FsError::PermissionDenied)
        );

        // Symlink loop -> `SymlinkLoop` (`ELOOP`).
        assert_eq!(
            root.open_regular_resolved(&snap, Path::new("loop"), |_, _| {}, &mut fs),
            Err(FsError::SymlinkLoop)
        );
    }
}
