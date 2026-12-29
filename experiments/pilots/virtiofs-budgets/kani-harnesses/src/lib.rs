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

//! Executable & Kani CBMC verification harnesses for Capsem `v0.8.0`
//! VirtioFS `SpaceGate` (`e0016e43d`) and memory budgets (`be6a9bb91`).
//!
//! Zero `unsafe` code; zero `kani::assume` calls.

#![forbid(unsafe_code)]

pub mod dir_listing;
pub mod inode_table;
pub mod space_gate;
