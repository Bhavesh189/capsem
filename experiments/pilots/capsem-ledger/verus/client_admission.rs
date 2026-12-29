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

//! Executable + verified model of `capsem-ledger` coordinator admission &
//! `LedgerServer` role capability authorization (`main.rs` + `ledger.rs` +
//! `ledger_server.rs`):
//!   1. `CLIENT_LIMIT = 64` capacity bound: `active_ids.len() <= client_limit`.
//!   2. Monotonic non-replay: `seen_ids` grows monotonically across client exits;
//!      any previously adopted `client_id` is rejected as `DuplicateClient`.
//!   3. Generation isolation & descriptor arity (`fds_len == 1` for `Attach`,
//!      `fds_len == 0` for `Shutdown`).
//!   4. Role capability matrix & terminal `SecurityAskEvent` coordinator gate.
//!
//! Zero TCB: ZERO `assume`, ZERO `admit`, ZERO `external_body`, ZERO `unsafe`.

use vstd::prelude::*;
use crate::spec::*;

verus! {

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum AttachOutcome {
    Adopted(u64),
    Rejected(RejectionReason),
    ProtocolError,
}

pub struct ControlState {
    pub generation: Generation,
    pub client_limit: usize,
    pub active_ids: Vec<u64>,
    pub seen_ids: Vec<u64>,
    pub stopped: bool,
}

pub open spec fn spec_no_dup(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j ==> s[i] != s[j]
}

impl ControlState {
    pub open spec fn inv(self) -> bool {
        &&& !self.generation.spec_is_zero()
        &&& spec_no_dup(self.active_ids@)
        &&& spec_no_dup(self.seen_ids@)
        &&& forall|i: int| 0 <= i < self.active_ids@.len() ==> self.seen_ids@.contains(self.active_ids@[i])
        &&& self.active_ids@.len() <= self.client_limit
    }

    pub fn new(generation: Generation, client_limit: usize) -> (s: Self)
        requires !generation.spec_is_zero()
        ensures
            s.inv(),
            s.generation == generation,
            s.client_limit == client_limit,
            s.active_ids@.len() == 0,
            s.seen_ids@.len() == 0,
            !s.stopped,
    {
        ControlState {
            generation,
            client_limit,
            active_ids: Vec::new(),
            seen_ids: Vec::new(),
            stopped: false,
        }
    }
}

fn gen_eq(a: Generation, b: Generation) -> (eq: bool)
    ensures eq <==> (a == b)
{
    a.0 == b.0 && a.1 == b.1 && a.2 == b.2 && a.3 == b.3
        && a.4 == b.4 && a.5 == b.5 && a.6 == b.6 && a.7 == b.7
        && a.8 == b.8 && a.9 == b.9 && a.10 == b.10 && a.11 == b.11
        && a.12 == b.12 && a.13 == b.13 && a.14 == b.14 && a.15 == b.15
}

fn vec_contains(v: &Vec<u64>, target: u64) -> (found: bool)
    ensures found <==> v@.contains(target)
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v.len(),
            forall|k: int| 0 <= k < i ==> v@[k] != target,
        decreases v.len() - i
    {
        if v[i] == target {
            assert(v@[i as int] == target);
            return true;
        }
        i = i + 1;
    }
    false
}

fn vec_remove_one(v: &mut Vec<u64>, target: u64)
    requires spec_no_dup(old(v)@)
    ensures
        spec_no_dup(final(v)@),
        !final(v)@.contains(target),
        forall|x: u64| x != target ==> (final(v)@.contains(x) <==> old(v)@.contains(x)),
        old(v)@.contains(target) ==> final(v)@.len() == old(v)@.len() - 1,
        !old(v)@.contains(target) ==> final(v)@.len() == old(v)@.len(),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v.len(),
            spec_no_dup(v@),
            v@ == old(v)@,
            forall|k: int| 0 <= k < i ==> v@[k] != target,
        decreases v.len() - i
    {
        if v[i] == target {
            let _ = v.remove(i);
            assert forall|x: u64| x != target implies (v@.contains(x) <==> old(v)@.contains(x)) by {
                if old(v)@.contains(x) {
                    let j = choose|j: int| 0 <= j < old(v)@.len() && old(v)@[j] == x;
                    if j < i as int {
                        assert(v@[j] == x);
                    } else {
                        assert(j > i as int);
                        assert(v@[j - 1] == old(v)@[j]);
                    }
                }
                if v@.contains(x) {
                    let j = choose|j: int| 0 <= j < v@.len() && v@[j] == x;
                    if j < i as int {
                        assert(old(v)@[j] == x);
                    } else {
                        assert(old(v)@[j + 1] == x);
                    }
                }
            };
            assert(!v@.contains(target)) by {
                if v@.contains(target) {
                    let j = choose|j: int| 0 <= j < v@.len() && v@[j] == target;
                    if j < i as int {
                        assert(old(v)@[j] == target);
                    } else {
                        assert(old(v)@[j + 1] == target && j + 1 != i as int);
                    }
                }
            };
            return;
        }
        i = i + 1;
    }
}

impl ControlState {
    /// Verified model of `LedgerControlRequest::Attach` in `run_control`.
    pub fn handle_attach(
        &mut self,
        req_gen: Generation,
        fds_len: usize,
        grant: ChannelGrant,
    ) -> (out: AttachOutcome)
        requires
            old(self).inv(),
            !old(self).stopped,
            grant.valid(),
            grant.generation == req_gen,
        ensures
            final(self).inv(),
            final(self).generation == old(self).generation,
            final(self).client_limit == old(self).client_limit,
            final(self).stopped == old(self).stopped,
            forall|x: u64| old(self).seen_ids@.contains(x) ==> final(self).seen_ids@.contains(x),
            (req_gen != old(self).generation || fds_len != LEDGER_CONTROL_MAX_FDS) ==> {
                &&& out == AttachOutcome::ProtocolError
                &&& final(self).active_ids@ == old(self).active_ids@
                &&& final(self).seen_ids@ == old(self).seen_ids@
            },
            (req_gen == old(self).generation && fds_len == LEDGER_CONTROL_MAX_FDS
                && old(self).seen_ids@.contains(grant.client_id)) ==> {
                &&& out == AttachOutcome::Rejected(RejectionReason::DuplicateClient)
                &&& final(self).active_ids@ == old(self).active_ids@
                &&& final(self).seen_ids@ == old(self).seen_ids@
            },
            (req_gen == old(self).generation && fds_len == LEDGER_CONTROL_MAX_FDS
                && !old(self).seen_ids@.contains(grant.client_id)
                && old(self).active_ids@.len() >= old(self).client_limit) ==> {
                &&& out == AttachOutcome::Rejected(RejectionReason::Capacity)
                &&& final(self).active_ids@ == old(self).active_ids@
                &&& final(self).seen_ids@ == old(self).seen_ids@
            },
            (req_gen == old(self).generation && fds_len == LEDGER_CONTROL_MAX_FDS
                && !old(self).seen_ids@.contains(grant.client_id)
                && old(self).active_ids@.len() < old(self).client_limit) ==> {
                &&& out == AttachOutcome::Adopted(grant.client_id)
                &&& final(self).active_ids@.len() == old(self).active_ids@.len() + 1
                &&& final(self).active_ids@.contains(grant.client_id)
                &&& final(self).seen_ids@.contains(grant.client_id)
            },
    {
        if !gen_eq(req_gen, self.generation) {
            return AttachOutcome::ProtocolError;
        }
        if fds_len != LEDGER_CONTROL_MAX_FDS {
            return AttachOutcome::ProtocolError;
        }
        let client_id = grant.client_id;

        #[cfg(not(mutant_allow_duplicate_client))]
        let is_dup = vec_contains(&self.seen_ids, client_id);
        #[cfg(mutant_allow_duplicate_client)]
        let is_dup = false;

        if is_dup {
            return AttachOutcome::Rejected(RejectionReason::DuplicateClient);
        }

        #[cfg(not(mutant_allow_over_capacity))]
        let at_cap = self.active_ids.len() >= self.client_limit;
        #[cfg(mutant_allow_over_capacity)]
        let at_cap = self.active_ids.len() > self.client_limit;

        if at_cap {
            return AttachOutcome::Rejected(RejectionReason::Capacity);
        }

        self.active_ids.push(client_id);
        self.seen_ids.push(client_id);
        assert forall|i: int| 0 <= i < self.active_ids@.len() implies self.seen_ids@.contains(self.active_ids@[i]) by {
            let x = self.active_ids@[i];
            if i < old(self).active_ids@.len() {
                assert(x == old(self).active_ids@[i]);
                assert(old(self).seen_ids@.contains(x));
                let j = choose|j: int| 0 <= j < old(self).seen_ids@.len() && old(self).seen_ids@[j] == x;
                assert(self.seen_ids@[j] == x);
            } else {
                assert(x == client_id);
                assert(self.seen_ids@[old(self).seen_ids@.len() as int] == client_id);
            }
        };
        assert forall|x: u64| old(self).seen_ids@.contains(x) implies self.seen_ids@.contains(x) by {
            let j = choose|j: int| 0 <= j < old(self).seen_ids@.len() && old(self).seen_ids@[j] == x;
            assert(self.seen_ids@[j] == x);
        };
        assert(self.active_ids@.contains(client_id)) by {
            assert(self.active_ids@[old(self).active_ids@.len() as int] == client_id);
        };
        assert(self.seen_ids@.contains(client_id)) by {
            assert(self.seen_ids@[old(self).seen_ids@.len() as int] == client_id);
        };
        AttachOutcome::Adopted(client_id)
    }

    /// Verified model of `client_finished` in `run_control`: removes `client_id`
    /// from `active_ids` while preserving `seen_ids` so replay stays blocked.
    pub fn handle_client_finished(&mut self, client_id: u64, is_shutdown_requested: bool)
        requires old(self).inv()
        ensures
            final(self).inv(),
            final(self).generation == old(self).generation,
            final(self).client_limit == old(self).client_limit,
            final(self).seen_ids@ == old(self).seen_ids@,
            !final(self).active_ids@.contains(client_id),
            old(self).active_ids@.contains(client_id) ==> final(self).active_ids@.len() == old(self).active_ids@.len() - 1,
            !old(self).active_ids@.contains(client_id) ==> final(self).active_ids@.len() == old(self).active_ids@.len(),
            final(self).stopped == (old(self).stopped || is_shutdown_requested),
    {
        vec_remove_one(&mut self.active_ids, client_id);
        if is_shutdown_requested {
            self.stopped = true;
        }
        assert forall|i: int| 0 <= i < self.active_ids@.len() implies self.seen_ids@.contains(self.active_ids@[i]) by {
            let x = self.active_ids@[i];
            assert(self.active_ids@.contains(x));
            assert(x != client_id);
            assert(old(self).active_ids@.contains(x));
            let j = choose|j: int| 0 <= j < old(self).active_ids@.len() && old(self).active_ids@[j] == x;
            assert(old(self).seen_ids@.contains(old(self).active_ids@[j]));
        };
    }

    /// Verified model of `LedgerControlRequest::Shutdown` in `run_control`.
    pub fn handle_shutdown(&mut self, req_gen: Generation, fds_len: usize) -> (ok: bool)
        requires old(self).inv()
        ensures
            final(self).inv(),
            final(self).generation == old(self).generation,
            final(self).seen_ids@ == old(self).seen_ids@,
            ok <==> (req_gen == old(self).generation && fds_len == 0),
            ok ==> (final(self).stopped && final(self).active_ids@.len() == 0),
            !ok ==> (final(self).stopped == old(self).stopped && final(self).active_ids@ == old(self).active_ids@),
    {
        if !gen_eq(req_gen, self.generation) || fds_len != 0 {
            return false;
        }
        self.active_ids.clear();
        self.stopped = true;
        true
    }
}

/// Verified model of `LedgerClientRole::permits` and the coordinator-only
/// `contains_ask_resolution` check in `LedgerServer::serve_client`.
pub fn authorize_command(role: ClientRole, cap: Capability, is_terminal_ask_resolution: bool) -> (allowed: bool)
    ensures
        allowed <==> (spec_role_permits(role, cap)
            && (!is_terminal_ask_resolution || role == ClientRole::Coordinator)),
{
    let role_ok = match role {
        ClientRole::VmOwner | ClientRole::Proxy | ClientRole::Coordinator => {
            matches!(cap, Capability::Admit | Capability::Flush)
        }
        ClientRole::Reader => matches!(cap, Capability::Read | Capability::Export),
        ClientRole::Maintainer => matches!(
            cap,
            Capability::Read | Capability::Retain | Capability::Export | Capability::Snapshot
        ),
        ClientRole::Supervisor => matches!(cap, Capability::Shutdown),
    };
    if !role_ok {
        return false;
    }
    if is_terminal_ask_resolution && !matches!(role, ClientRole::Coordinator) {
        return false;
    }
    true
}

/// Non-escalation theorem: Readers, Maintainers, and Supervisors can never
/// Admit or Flush; VmOwner/Proxy/Coordinator can never Shutdown, Read, Retain,
/// Export, or Snapshot; VmOwner/Proxy cannot attest terminal ask resolutions.
pub proof fn theorem_role_capability_isolation(role: ClientRole, cap: Capability)
    ensures
        (role == ClientRole::Reader || role == ClientRole::Maintainer || role == ClientRole::Supervisor)
            ==> !spec_role_permits(role, Capability::Admit) && !spec_role_permits(role, Capability::Flush),
        (role == ClientRole::VmOwner || role == ClientRole::Proxy || role == ClientRole::Coordinator)
            ==> !spec_role_permits(role, Capability::Shutdown)
                && !spec_role_permits(role, Capability::Read)
                && !spec_role_permits(role, Capability::Retain)
                && !spec_role_permits(role, Capability::Export)
                && !spec_role_permits(role, Capability::Snapshot),
{
}

/// Replay prevention theorem: once a client_id has been adopted, even after it
/// disconnects (`handle_client_finished`), any subsequent attach with that
/// `client_id` is deterministically rejected with `DuplicateClient`.
pub fn theorem_disconnect_does_not_allow_replay(
    gen: Generation,
    grant: ChannelGrant,
)
    requires
        !gen.spec_is_zero(),
        grant.valid(),
        grant.generation == gen,
{
    let mut state = ControlState::new(gen, CLIENT_LIMIT);
    let first = state.handle_attach(gen, LEDGER_CONTROL_MAX_FDS, grant);
    assert(first == AttachOutcome::Adopted(grant.client_id));
    state.handle_client_finished(grant.client_id, false);
    assert(state.active_ids@.len() == 0);
    assert(state.seen_ids@.contains(grant.client_id));
    let replay = state.handle_attach(gen, LEDGER_CONTROL_MAX_FDS, grant);
    assert(replay == AttachOutcome::Rejected(RejectionReason::DuplicateClient));
}

} // verus!
