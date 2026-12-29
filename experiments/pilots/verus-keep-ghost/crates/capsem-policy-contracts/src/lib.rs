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

//! Zero-dependency Verus contracts on Capsem's `rule_decision` and `condition` kernels.
//!
//! # Reader Primer (for Rust reviewers who do not use Verus)
//!
//! - `verus_keep_ghost` is a `cfg` flag that standard `rustc` and `cargo` **never** set.
//!   On normal builds, every `#[cfg(verus_keep_ghost)]` import and
//!   `#[cfg_attr(verus_keep_ghost, ...)]` attribute disappears completely, so this crate
//!   has **zero** `vstd` / `verus_builtin` dependencies in `Cargo.toml`.
//! - When verified with Verus (`verus --crate-type=lib` or `cargo verus focus` with
//!   extern-injected `vstd`), every function carrying `verus_spec(...)` is mechanically
//!   proved by Z3 **except** functions explicitly marked `verus_verify(external_body)`.
//! - Every `external_body` function is listed in `../../allowlist.toml`, enforced by
//!   `../../scripts/audit_allowlist.py` via `verus --no-verify --no-cheating`, and
//!   property-tested against its contract in `../../rust-grounding/tests/contract_grounding.rs`.
//! - Contract notation inside `verus_spec(...)`:
//!   - `x@`: mathematical view of a slice/string as a sequence (`Seq`).
//!   - `old(self)` / `final(self)`: pre-state and post-state of `&mut self`.
//!   - `==>`, `<==>`, `&&&`: logical implication, biconditional, and aligned conjunction.
//!   - `dual_spec`: compiles one Rust function as both executable runtime code and an
//!     open Verus specification predicate (no duplicated logic).

// Only for `verus_keep_ghost` (and optional `mutant_*` test cfgs), which plain rustc
// never defines.
#![allow(unexpected_cfgs)]

pub mod condition_kernel;
pub mod rule_decision;
