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

//! Capsem v0.8.0 VirtioFS `SpaceGate` & Memory-Budget Verification Suite
//! (Zero-TCB Verus `0.2026.11.21`: 0 `external_body`, 0 `assume`, 0 `admit`, 0 `unsafe`).
//!
//! Modules:
//!   - `spec.rs`: Pure declarative specifications of `DiskReserve`, `SpaceGate`,
//!     and VirtioFS `statfs` withholding / non-interference invariants.
//!   - `space_gate.rs`: Verified `DiskReserve` clamping & overflow-freedom,
//!     `SpaceGate` state-machine bounds, saturation, inductive write-flood recheck
//!     bound, exact `statfs` withholding vs. `ENOSPC` alignment, constructive
//!     cross-VM covert-channel counterexamples, and `#419` reconciliation.
//!   - `dir_listing.rs`: Verified 64 MiB `DirListing` packed-buffer invariants,
//!     `iter_from` total bounds safety, `FileHandleTable` charge/release/restore
//!     conservation, zero leak/underflow, and atomic `ENOMEM` non-mutation.
//!   - `inode_table.rs`: Verified 2 GiB `InodeTable` path-index bijection across
//!     `new`/`lookup`/`forget`/`invalidate`/`rename_path`/`restore`, `ENOMEM`
//!     atomicity, and constructive proofs of upstream `rename_path` & `restore`
//!     budget-bypass bugs (`be6a9bb91`).

pub mod spec;
pub mod space_gate;
pub mod dir_listing;
pub mod inode_table;

fn main() {}
