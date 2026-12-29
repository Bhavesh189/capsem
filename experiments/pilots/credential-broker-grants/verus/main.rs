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

//! Full Pilot C-04: Verus `0.2026.11.21` Verification Suite
//!
//! Covers:
//!   - Slice 4A (`grant_authority.rs` + `security_admission.rs`): Stateful `GrantAuthority`
//!     `(session, ownership, runtime)` identity-triple isolation, monotonic OAuth `generation`
//!     consent freshness, scope subset monotonicity, expiry/capacity bounds, two-phase async
//!     `with_token` in-flight revocation/policy re-validation, `rebind` single-use handle rotation,
//!     and `CredentialGrantAdmission` dual-snapshot (`current && applied`) + full-capability equality.
//!   - Slice 4B (`broker_injection.rs`): Unbounded `host_is_or_under` label-boundary non-spoofing,
//!     `credential_provider_for_request` (`Ollama`/`Unknown` exclusion), cross-provider token capture
//!     guard, and `substitute_brokered_upstream_credentials` provider-bound header/query non-exfiltration.
//!   - Slice 4C (`query_redaction_b3.rs`): Constructive witnesses for all 4 Live Bug `B3` bypass
//!     vectors (`B3a` lowercase `%2f`, `B3b` `+`-as-space, `B3c` over-encoded `%73`, `B3d` trailing
//!     incomplete `%1`) at `MIN_REDACTED_CREDENTIAL_LEN = 12`, plus unbounded soundness and
//!     token-alignment completeness proofs for the repaired span-aware redactor.

pub mod spec;
pub mod crypto_tcb;
pub mod grant_authority;
pub mod security_admission;
pub mod broker_injection;
pub mod query_redaction_b3;

fn main() {}
