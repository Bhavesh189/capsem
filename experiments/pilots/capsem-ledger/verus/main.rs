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

//! Capsem Session Ledger (`capsem-ledger` & `capsem_proto::ledger_control`)
//! Verus `0.2026.11.21` Verification Suite (Zero-TCB: 0 `external_body`, 0 `assume`, 0 `unsafe`).
//!
//! Modules:
//!   - `spec.rs`: Pure declarative specifications of `capsem-ledger` constants
//!     (`CLIENT_LIMIT = 64`, `LEDGER_CONTROL_FRAME_SIZE = 32`, `LEDGER_CONTROL_MAX_FDS = 1`),
//!     generation/role/event types, and path/hex predicates.
//!   - `path_and_generation.rs`: Verified `session_directory_range` path guards,
//!     `parse_generation` 32-char lowercase-hex parser with injectivity proof,
//!     and `validate_identity` preinstall UID/home guard.
//!   - `control_codec.rs`: Panic-free, bijective 32-byte `ledger_control`
//!     request/event encoder & decoder with fail-closed header/grant proofs.
//!   - `client_admission.rs`: Coordinator `CLIENT_LIMIT = 64` capacity,
//!     monotonic `seen_ids` non-replay, generation/fd isolation, and
//!     `LedgerServer` role capability isolation proofs.

pub mod spec;
pub mod path_and_generation;
pub mod control_codec;
pub mod client_admission;

fn main() {}
