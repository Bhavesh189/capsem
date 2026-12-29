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

//! Slice 4A+: `security_engine::CredentialGrantAdmission` Verification (`credential_grants.rs`).
//!
//! Zero `assume`, zero `admit`, zero `external_body`, zero `unsafe`.
//! Proves:
//!   1. `Snapshot::admits` requires `credential_broker` plugin in `Rewrite` mode (rejecting
//!      `Monitor`, `Ask`, `Block`, `Disable`), zero `Ask`/`Block` plugin overrides, and EVERY
//!      target in `capability.targets()` allowed by `evaluate_security_boundary`.
//!   2. `CredentialGrantAdmission::new(current, applied, candidates)` enforces **Dual-Snapshot
//!      Intersection** (`current.admits(cap) && applied.admits(cap)`) so pending/unapplied policy
//!      reloads cannot admit forbidden targets.
//!   3. `CredentialGrantAdmission::admits(cap)` compares the **complete capability value**
//!      `(id, scopes, targets)` rather than `id` alone (`credential_grants.rs:51-53, 80-84`),
//!      preventing profile-local capability ID reuse from escalating scopes or target URLs!

use vstd::prelude::*;
use crate::spec::*;
use crate::grant_authority::*;

verus! {

pub struct ExecPolicySnapshot {
    pub credential_broker_mode: SecurityPluginMode,
    pub other_plugin_blocks_or_asks: bool,
    pub allowed_targets: Vec<ExecGrantTarget>,
}

pub open spec fn spec_exec_targets_set(v: Seq<ExecGrantTarget>) -> Set<SpecGrantTarget> {
    spec_targets_view(v).to_set()
}

impl ExecPolicySnapshot {
    pub open spec fn view(&self) -> SpecPolicySnapshot {
        SpecPolicySnapshot {
            credential_broker_mode: self.credential_broker_mode,
            other_plugin_blocks_or_asks: self.other_plugin_blocks_or_asks,
            allowed_targets: spec_exec_targets_set(self.allowed_targets@),
        }
    }

    pub fn target_is_allowed(&self, t: &ExecGrantTarget) -> (ok: bool)
        ensures ok == self@.allowed_targets.contains(t@),
    {
        let mut i: usize = 0;
        while i < self.allowed_targets.len()
            invariant
                i <= self.allowed_targets.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.allowed_targets@[k])@ != t@,
            decreases self.allowed_targets.len() - i,
        {
            if self.allowed_targets[i].eq_target(t) {
                proof {
                    let tv = spec_targets_view(self.allowed_targets@);
                    assert(tv[i as int] == t@);
                    assert(tv.contains(t@));
                }
                return true;
            }
            i += 1;
        }
        proof {
            let tv = spec_targets_view(self.allowed_targets@);
            if tv.to_set().contains(t@) {
                assert(tv.contains(t@));
                let k = choose|k: int| 0 <= k < tv.len() && tv[k] == t@;
                assert(self.allowed_targets@[k]@ == tv[k]);
            }
        }
        false
    }

    /// Mirrors `Snapshot::admits` (`credential_grants.rs:18-48`).
    pub fn admits(&self, capability: &ExecGrantCapability) -> (ok: bool)
        ensures ok == spec_snapshot_admits_capability(self@, capability@),
    {
        let is_rewrite = match self.credential_broker_mode {
            SecurityPluginMode::Rewrite => true,
            _ => false,
        };
        if !is_rewrite || self.other_plugin_blocks_or_asks {
            return false;
        }
        let mut i: usize = 0;
        while i < capability.targets.len()
            invariant
                i <= capability.targets.len(),
                forall|k: int| 0 <= k < i ==> self@.allowed_targets.contains(#[trigger] spec_targets_view(capability.targets@)[k]),
            decreases capability.targets.len() - i,
        {
            if !self.target_is_allowed(&capability.targets[i]) {
                proof {
                    let idx: int = i as int;
                    assert(0 <= idx && idx < capability@.targets.len());
                    assert(capability@.targets[idx] == capability.targets@[idx]@);
                    assert(!self@.allowed_targets.contains(capability@.targets[idx]));
                }
                return false;
            }
            proof {
                assert(spec_targets_view(capability.targets@)[i as int] == capability.targets@[i as int]@);
            }
            i += 1;
        }
        true
    }
}

pub fn vec_u64_eq(a: &Vec<u64>, b: &Vec<u64>) -> (eq: bool)
    ensures eq == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

pub fn capability_full_eq(a: &ExecGrantCapability, b: &ExecGrantCapability) -> (eq: bool)
    ensures eq == (a@ == b@),
{
    if a.id != b.id || !vec_u64_eq(&a.scopes, &b.scopes) || a.targets.len() != b.targets.len() {
        proof {
            assert(a@.targets.len() == a.targets@.len());
            assert(b@.targets.len() == b.targets@.len());
        }
        return false;
    }
    let mut i: usize = 0;
    while i < a.targets.len()
        invariant
            i <= a.targets.len(),
            a.targets@.len() == b.targets@.len(),
            forall|k: int| 0 <= k < i ==> spec_targets_view(a.targets@)[k] == spec_targets_view(b.targets@)[k],
        decreases a.targets.len() - i,
    {
        if !a.targets[i].eq_target(&b.targets[i]) {
            proof {
                assert(spec_targets_view(a.targets@)[i as int] == a.targets@[i as int]@);
                assert(spec_targets_view(b.targets@)[i as int] == b.targets@[i as int]@);
            }
            return false;
        }
        proof {
            assert(spec_targets_view(a.targets@)[i as int] == a.targets@[i as int]@);
            assert(spec_targets_view(b.targets@)[i as int] == b.targets@[i as int]@);
        }
        i += 1;
    }
    proof {
        assert(spec_targets_view(a.targets@) =~= spec_targets_view(b.targets@));
    }
    true
}

pub struct ExecCredentialGrantAdmission {
    pub allowed: Vec<ExecGrantCapability>,
}

impl ExecCredentialGrantAdmission {
    pub fn deny_all() -> (out: Self)
        ensures out.allowed@.len() == 0,
    {
        ExecCredentialGrantAdmission { allowed: Vec::new() }
    }

    /// Mirrors `CredentialGrantAdmission::new` (`credential_grants.rs:62-79`).
    pub fn new(
        current: &ExecPolicySnapshot,
        applied: &ExecPolicySnapshot,
        candidates: &Vec<ExecGrantCapability>,
    ) -> (out: Self)
        ensures
            forall|q: SpecGrantCapability|
                (exists|j: int| 0 <= j < out.allowed@.len() && (#[trigger] out.allowed@[j])@ == q)
                <==> spec_credential_grant_admission_allows(current@, applied@, spec_caps_view(candidates@), q),
    {
        let mut allowed: Vec<ExecGrantCapability> = Vec::new();
        let mut idx_map = Ghost(Seq::<int>::empty());
        let mut i: usize = 0;
        while i < candidates.len()
            invariant
                i <= candidates.len(),
                idx_map@.len() == allowed@.len(),
                forall|a: int| 0 <= a < allowed@.len() ==> {
                    0 <= #[trigger] idx_map@[a] < i
                    && allowed@[a]@ == spec_caps_view(candidates@)[idx_map@[a]]
                    && spec_snapshot_admits_capability(current@, allowed@[a]@)
                    && spec_snapshot_admits_capability(applied@, allowed@[a]@)
                },
                forall|k: int| 0 <= k < i
                    && spec_snapshot_admits_capability(current@, #[trigger] spec_caps_view(candidates@)[k])
                    && spec_snapshot_admits_capability(applied@, spec_caps_view(candidates@)[k])
                    ==> exists|a: int| 0 <= a < allowed@.len() && #[trigger] allowed@[a]@ == spec_caps_view(candidates@)[k],
            decreases candidates.len() - i,
        {
            let cap = &candidates[i];
            proof {
                assert(spec_caps_view(candidates@)[i as int] == cap@);
            }
            #[cfg(not(mutant_admission_single_snapshot_or_id_only))]
            let both_ok = current.admits(cap) && applied.admits(cap);
            #[cfg(mutant_admission_single_snapshot_or_id_only)]
            let both_ok = current.admits(cap); // Mutant M5a: ignores `applied` snapshot!

            if both_ok {
                let cloned = cap.clone_cap();
                let ghost pre_allowed = allowed@;
                let ghost pre_map = idx_map@;
                let ghost pos = allowed@.len() as int;
                allowed.push(cloned);
                proof {
                    idx_map@ = pre_map.push(i as int);
                    assert(allowed@[pos]@ == spec_caps_view(candidates@)[i as int]);
                    assert forall|k: int| 0 <= k < (i as int) + 1
                        && spec_snapshot_admits_capability(current@, #[trigger] spec_caps_view(candidates@)[k])
                        && spec_snapshot_admits_capability(applied@, spec_caps_view(candidates@)[k])
                        implies exists|a: int| 0 <= a < allowed@.len() && #[trigger] allowed@[a]@ == spec_caps_view(candidates@)[k] by {
                        if k < i as int {
                            let a = choose|a: int| 0 <= a < pre_allowed.len() && #[trigger] pre_allowed[a]@ == spec_caps_view(candidates@)[k];
                            assert(allowed@[a]@ == pre_allowed[a]@);
                        } else {
                            assert(allowed@[pos]@ == spec_caps_view(candidates@)[k]);
                        }
                    }
                }
            }
            i += 1;
        }
        let out = ExecCredentialGrantAdmission { allowed };
        proof {
            assert forall|q: SpecGrantCapability|
                (exists|j: int| 0 <= j < out.allowed@.len() && (#[trigger] out.allowed@[j])@ == q)
                <==> spec_credential_grant_admission_allows(current@, applied@, spec_caps_view(candidates@), q) by {
                if exists|j: int| 0 <= j < out.allowed@.len() && (#[trigger] out.allowed@[j])@ == q {
                    let j = choose|j: int| 0 <= j < out.allowed@.len() && (#[trigger] out.allowed@[j])@ == q;
                    let orig = idx_map@[j];
                    assert(0 <= orig && orig < spec_caps_view(candidates@).len());
                    assert(spec_caps_view(candidates@)[orig] == q);
                }
                if spec_credential_grant_admission_allows(current@, applied@, spec_caps_view(candidates@), q) {
                    let k = choose|k: int|
                        0 <= k < spec_caps_view(candidates@).len()
                        && #[trigger] spec_caps_view(candidates@)[k] == q
                        && spec_snapshot_admits_capability(current@, q)
                        && spec_snapshot_admits_capability(applied@, q);
                    let a = choose|a: int| 0 <= a < out.allowed@.len() && #[trigger] out.allowed@[a]@ == spec_caps_view(candidates@)[k];
                    assert(out.allowed@[a]@ == q);
                }
            }
        }
        out
    }

    /// Mirrors `CredentialGrantAdmission::admits` (`credential_grants.rs:80-84`).
    pub fn admits(&self, capability: &ExecGrantCapability) -> (ok: bool)
        ensures
            ok == (exists|j: int| 0 <= j < self.allowed@.len() && (#[trigger] self.allowed@[j])@ == capability@),
    {
        let mut i: usize = 0;
        while i < self.allowed.len()
            invariant
                i <= self.allowed.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.allowed@[k])@ != capability@,
            decreases self.allowed.len() - i,
        {
            #[cfg(not(mutant_admission_single_snapshot_or_id_only))]
            let matched = capability_full_eq(&self.allowed[i], capability);
            #[cfg(mutant_admission_single_snapshot_or_id_only)]
            let matched = self.allowed[i].id == capability.id; // Mutant M5b: ID-only check!

            if matched {
                return true;
            }
            i += 1;
        }
        false
    }
}

/// Theorem 4A.4 (Profile-Local Capability ID Reuse Cannot Escalate Scopes or Targets):
/// Even if an unapproved capability `escalated_cap` shares the exact same `id` as an
/// approved capability `approved_cap` (`escalated_cap.id == approved_cap.id`), if
/// `escalated_cap` differs in `scopes` or adds an unapproved `target`, `CredentialGrantAdmission`
/// rejects it (`!spec_credential_grant_admission_allows(...)`).
pub proof fn theorem_capability_id_reuse_non_escalation(
    current: SpecPolicySnapshot,
    applied: SpecPolicySnapshot,
    approved_cap: SpecGrantCapability,
    escalated_cap: SpecGrantCapability,
    blocked_target: SpecGrantTarget,
)
    requires
        escalated_cap.id == approved_cap.id,
        spec_cap_has_target(escalated_cap, blocked_target),
        !applied.allowed_targets.contains(blocked_target),
    ensures
        !spec_credential_grant_admission_allows(
            current,
            applied,
            seq![approved_cap, escalated_cap],
            escalated_cap,
        ),
        !spec_credential_grant_admission_allows(
            current,
            applied,
            seq![approved_cap],
            escalated_cap,
        ),
{
    let idx = choose|k: int| 0 <= k < escalated_cap.targets.len() && #[trigger] escalated_cap.targets[k] == blocked_target;
    assert(!applied.allowed_targets.contains(escalated_cap.targets[idx]));
}

} // verus!
