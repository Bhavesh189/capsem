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

//! Track 1: Rust Type-System-First Hardening & Prover Frontier Probe.
//!
//! Self-contained, zero-dependency executable companion to the live `google/capsem`
//! patches under `patches/`:
//! 1. [`ask_action`]: Sum-type `SecurityEnforcementAction::Ask { ask_id }` making
//!    stale-`ask_id` escalation (Mutant M3) unrepresentable at compile time.
//! 2. [`priority`]: Sealed `CorpPriority` (`-1000..=-10`), `UserPriority` (`10..=1000`),
//!    and `DefaultPriority` (`1001`) newtypes eliminating priority-band confusion.
//! 3. [`contained_fuse`]: Capability-typed `ContainedRoot` + stack-bounded intra-workspace
//!    symlink resolver closing the `virtio_fs` intermediate-directory TOCTOU (`B4`).
//! 4. [`prover_frontier`]: Executable counterexamples demonstrating the exact boundary
//!    where safe Rust types compile cleanly yet fail semantically (`B1`, `B2`, `B3`, `C-09`).

pub mod ask_action;
pub mod contained_fuse;
pub mod priority;
pub mod prover_frontier;
