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

//! Full Pilot C-08: VirtioFS Confinement Triad in Verus `0.2026.11.21`.
//!
//! Modules:
//! - `spec`: Human-audited mathematical POSIX & `FsMonitor` models + top-level `Spec_*` contracts
//!   (`0` `external_body`, `0` `assume`, `0` `admit`, `0` `unsafe`).
//! - `syscall_tcb`: Audited `<= 80`-LoC POSIX `*at` syscall boundary (sole file with `external_body`).
//! - `contained_ops`: Slice 8A — Multi-component `ContainedDir` capability safety across `open`,
//!   `create`, `mkdir`, `rename`, `unlink`, `hard_link`, and 40-hop `resolve_in_root`.
//! - `overlay_session`: Slice 8A+ — Session `system/rootfs.img` vs. `guest/` separation (`overlay.rs`).
//! - `fuse_b4`: Slice 8B — `FuseProcessor` + `InodeTable` concurrency model, constructive Live Bug `B4`
//!   TOCTOU escapes (`do_open`, `do_unlink`, `do_create`), and `03-virtiofs-contained-dir.patch` proof.
//! - `fs_monitor_core`: Slice 8C — Inductive `FsMonitor` Welder-`CORE` bounded-buffer & `defer_overflow`
//!   reconciliation convergence proof + `ctime` forgery detection + `.env` credential brokering guard.
//! - `statfs_noninterference`: Slice 8D — VirtioFS `FUSE_STATFS` cross-VM non-interference
//!   (`Spec_VirtioFsStatfsNonInterference`), legacy host-`statvfs` leak counterexample, and capacity bounds.

#![allow(unused_imports)]

pub mod spec;
pub mod syscall_tcb;
pub mod contained_ops;
pub mod overlay_session;
pub mod fuse_b4;
pub mod fs_monitor_core;
pub mod statfs_noninterference;

use vstd::prelude::*;

verus! {

pub fn main() {}

} // verus!
