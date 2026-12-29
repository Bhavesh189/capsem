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

//! Capsem L2 Switch (`capsem-network::switch` & `capsem-router::switch`)
//! Verus `0.2026.11.21` Verification Suite (Zero-TCB: 0 `external_body`, 0 `assume`, 0 `unsafe`).
//!
//! Modules:
//!   - `spec.rs`: Pure declarative specifications of Ethernet II frame fields,
//!     port-security predicates, routing semantics, `mac_of`, `Storm` rate cap,
//!     `Ports` generation/limit state machine, and `Published` coherence axioms.
//!   - `switch_model.rs`: Unbounded executable Verus model of `capsem-network::switch::Table`
//!     (`route`, `plug`, `unplug`, `others`) + `capsem_proto::privatelink::mac_of`, proving
//!     panic-freedom, exact functional equivalence, full port security, unicast/flood isolation,
//!     and constructive boundary edge-case witnesses (`0x9100`, `0x86dd`, multicast `own.mac`).
//!   - `router_control.rs`: Executable + proof models of `capsem-router::switch`'s control plane:
//!     `Storm::allow` (1024/s cap, `saturating_add` anti-wraparound, fixed-window 2x boundary witness),
//!     `Ports` (`port_id` bijection, monotonic generation refusal, `plugged <= ports` no-underflow,
//!     and constructive `limit + 1` replacement overshoot bound), and `Published` (`RwLock` +
//!     `AtomicU64(Relaxed)` C++11/Rust happens-before soundness vs. lock-free counterexample).

pub mod spec;
pub mod switch_model;
pub mod router_control;

fn main() {}
