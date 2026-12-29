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

//! Slice 4A: Stateful `GrantAuthority` & OAuth Generation Verification (`grants.rs`).
//!
//! Zero `assume`, zero `admit`, zero `external_body`, zero `unsafe`.
//! Proves:
//!   1. `ExecGrantSession::new` rejects zero 16-byte UUIDs on `session`, `ownership`, or `runtime`.
//!   2. `ExecGrantTarget::new` & `ExecGrantCapability::new` enforce HTTPS-only, non-empty host,
//!      empty userinfo/fragment, valid HTTP method, non-empty scopes & targets.
//!   3. `ExecGrantAuthority::issue_set` enforces `0 < lifetime <= max_lifetime`, unique capability
//!      IDs, OAuth scope subset `scopes ⊆ granted_scopes`, policy approval inside the admission
//!      lock, expired-grant eviction, `grants.len() <= max_grants`, and consent generation binding.
//!   4. `(session, ownership, runtime)` identity-triple isolation (`theorem_identity_triple_isolation`).
//!   5. Monotonic OAuth `generation` freshness (`theorem_oauth_refresh_vs_reconnect_freshness`):
//!      token refresh preserves active grants while `reconnect`/revocation/scope-drop denies immediately.
//!   6. Two-phase async `with_token` Lock-1 -> refresh -> Lock-2 re-validation (`theorem_with_token_inflight_revocation_safety`).
//!   7. Scoped lifecycle fencing (`detach`, `detach_runtime`, `revoke_owner`, `revoke_session`) and
//!      single-use `rebind` handle rotation (`old_handle` atomically invalidated).

use vstd::prelude::*;
use crate::spec::*;
use crate::crypto_tcb::*;

verus! {

pub fn clone_u8_vec(v: &Vec<u8>) -> (out: Vec<u8>)
    ensures out@ == v@,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            out@ == v@.subrange(0, i as int),
        decreases v.len() - i,
    {
        out.push(v[i]);
        i += 1;
    }
    proof {
        assert(v@.subrange(0, v@.len() as int) =~= v@);
    }
    out
}

pub fn clone_u64_vec(v: &Vec<u64>) -> (out: Vec<u64>)
    ensures out@ == v@,
{
    let mut out: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            out@ == v@.subrange(0, i as int),
        decreases v.len() - i,
    {
        out.push(v[i]);
        i += 1;
    }
    proof {
        assert(v@.subrange(0, v@.len() as int) =~= v@);
    }
    out
}

pub fn uuid16_eq(a: &Vec<u8>, b: &Vec<u8>) -> (eq: bool)
    requires
        a@.len() == 16,
        b@.len() == 16,
    ensures
        eq == (a@ == b@),
{
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            a@.len() == 16,
            b@.len() == 16,
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases 16 - i,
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

pub fn uuid16_is_nonzero(u: &Vec<u8>) -> (nz: bool)
    ensures nz == spec_uuid_nonzero(u@),
{
    if u.len() != 16 {
        return false;
    }
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            u@.len() == 16,
            forall|k: int| 0 <= k < i ==> u@[k] == 0u8,
        decreases 16 - i,
    {
        if u[i] != 0u8 {
            proof {
                let idx: int = i as int;
                assert(0 <= idx && idx < 16 && u@[idx] != 0u8);
            }
            return true;
        }
        i += 1;
    }
    false
}

pub struct ExecGrantSession {
    pub session: Vec<u8>,
    pub ownership: Vec<u8>,
    pub runtime: Vec<u8>,
}

impl ExecGrantSession {
    pub open spec fn view(&self) -> SpecGrantSession {
        SpecGrantSession {
            session: self.session@,
            ownership: self.ownership@,
            runtime: self.runtime@,
        }
    }

    pub open spec fn wf(&self) -> bool {
        spec_valid_grant_session(self@)
    }

    pub fn clone_session(&self) -> (out: Self)
        requires self.wf(),
        ensures out@ == self@, out.wf(),
    {
        ExecGrantSession {
            session: clone_u8_vec(&self.session),
            ownership: clone_u8_vec(&self.ownership),
            runtime: clone_u8_vec(&self.runtime),
        }
    }

    /// Mirrors `GrantSession::new` (`grants.rs:39-48`).
    pub fn new(session: Vec<u8>, ownership: Vec<u8>, runtime: Vec<u8>) -> (res: Result<Self, GrantError>)
        ensures
            match res {
                Ok(s) => {
                    s.wf()
                    && s@ == (SpecGrantSession {
                        session: session@,
                        ownership: ownership@,
                        runtime: runtime@,
                    })
                }
                Err(e) => {
                    e == GrantError::Invalid
                    && !spec_valid_grant_session(SpecGrantSession {
                        session: session@,
                        ownership: ownership@,
                        runtime: runtime@,
                    })
                }
            },
    {
        if !uuid16_is_nonzero(&session) || !uuid16_is_nonzero(&ownership) || !uuid16_is_nonzero(&runtime) {
            return Err(GrantError::Invalid);
        }
        Ok(ExecGrantSession { session, ownership, runtime })
    }

    pub fn eq_session(&self, other: &Self) -> (eq: bool)
        requires self.wf(), other.wf(),
        ensures eq == (self@ == other@),
    {
        let s_eq = uuid16_eq(&self.session, &other.session);
        let o_eq = uuid16_eq(&self.ownership, &other.ownership);
        let r_eq = uuid16_eq(&self.runtime, &other.runtime);
        s_eq && o_eq && r_eq
    }
}

#[derive(Copy, Clone)]
pub struct ExecGrantTarget {
    pub method: HttpMethod,
    pub is_https: bool,
    pub has_host: bool,
    pub has_userinfo: bool,
    pub has_fragment: bool,
    pub endpoint_id: u64,
}

impl ExecGrantTarget {
    pub open spec fn view(&self) -> SpecGrantTarget {
        SpecGrantTarget {
            method: self.method,
            is_https: self.is_https,
            has_host: self.has_host,
            has_userinfo: self.has_userinfo,
            has_fragment: self.has_fragment,
            endpoint_id: self.endpoint_id,
        }
    }

    /// Mirrors `GrantTarget::new` (`grants.rs:65-82`).
    pub fn new(
        method: HttpMethod,
        is_https: bool,
        has_host: bool,
        has_userinfo: bool,
        has_fragment: bool,
        endpoint_id: u64,
    ) -> (res: Result<Self, GrantError>)
        ensures
            match res {
                Ok(t) => spec_valid_grant_target(t@) && t.endpoint_id == endpoint_id,
                Err(e) => e == GrantError::Invalid && !spec_valid_grant_target(SpecGrantTarget {
                    method,
                    is_https,
                    has_host,
                    has_userinfo,
                    has_fragment,
                    endpoint_id,
                }),
            },
    {
        let valid_m = match method {
            HttpMethod::InvalidMethod => false,
            _ => true,
        };
        if !valid_m || !is_https || !has_host || has_userinfo || has_fragment {
            return Err(GrantError::Invalid);
        }
        Ok(ExecGrantTarget {
            method,
            is_https,
            has_host,
            has_userinfo,
            has_fragment,
            endpoint_id,
        })
    }

    pub fn eq_target(&self, other: &Self) -> (eq: bool)
        ensures eq == (self@ == other@),
    {
        let m_eq = match (self.method, other.method) {
            (HttpMethod::Get, HttpMethod::Get) => true,
            (HttpMethod::Post, HttpMethod::Post) => true,
            (HttpMethod::Put, HttpMethod::Put) => true,
            (HttpMethod::Patch, HttpMethod::Patch) => true,
            (HttpMethod::Delete, HttpMethod::Delete) => true,
            (HttpMethod::Head, HttpMethod::Head) => true,
            (HttpMethod::Options, HttpMethod::Options) => true,
            (HttpMethod::InvalidMethod, HttpMethod::InvalidMethod) => true,
            _ => false,
        };
        m_eq
            && self.is_https == other.is_https
            && self.has_host == other.has_host
            && self.has_userinfo == other.has_userinfo
            && self.has_fragment == other.has_fragment
            && self.endpoint_id == other.endpoint_id
    }
}

pub struct ExecGrantCapability {
    pub id: u64,
    pub scopes: Vec<u64>,
    pub targets: Vec<ExecGrantTarget>,
}

pub open spec fn spec_targets_view(v: Seq<ExecGrantTarget>) -> Seq<SpecGrantTarget> {
    Seq::new(v.len(), |i: int| v[i]@)
}

impl ExecGrantCapability {
    pub open spec fn view(&self) -> SpecGrantCapability {
        SpecGrantCapability {
            id: self.id,
            scopes: self.scopes@,
            targets: spec_targets_view(self.targets@),
        }
    }

    pub fn clone_cap(&self) -> (out: Self)
        ensures out@ == self@,
    {
        let mut t_out: Vec<ExecGrantTarget> = Vec::new();
        let mut i: usize = 0;
        while i < self.targets.len()
            invariant
                i <= self.targets.len(),
                forall|k: int| 0 <= k < i ==> t_out@[k]@ == self.targets@[k]@,
                t_out@.len() == i,
            decreases self.targets.len() - i,
        {
            t_out.push(self.targets[i]);
            i += 1;
        }
        proof {
            assert(spec_targets_view(t_out@) =~= spec_targets_view(self.targets@));
        }
        ExecGrantCapability {
            id: self.id,
            scopes: clone_u64_vec(&self.scopes),
            targets: t_out,
        }
    }

    /// Mirrors `GrantCapability::new` (`grants.rs:91-110`).
    pub fn new(id: u64, scopes: Vec<u64>, targets: Vec<ExecGrantTarget>) -> (res: Result<Self, GrantError>)
        ensures
            match res {
                Ok(c) => spec_valid_grant_capability(c@) && c.id == id,
                Err(e) => e == GrantError::Invalid,
            },
    {
        if id == 0u64 || scopes.len() == 0 || targets.len() == 0 {
            return Err(GrantError::Invalid);
        }
        let mut i: usize = 0;
        while i < targets.len()
            invariant
                i <= targets.len(),
                forall|k: int| 0 <= k < i ==> spec_valid_grant_target(#[trigger] spec_targets_view(targets@)[k]),
            decreases targets.len() - i,
        {
            let t = &targets[i];
            let valid_m = match t.method {
                HttpMethod::InvalidMethod => false,
                _ => true,
            };
            if !valid_m || !t.is_https || !t.has_host || t.has_userinfo || t.has_fragment {
                return Err(GrantError::Invalid);
            }
            proof {
                assert(spec_targets_view(targets@)[i as int] == targets@[i as int]@);
            }
            i += 1;
        }
        Ok(ExecGrantCapability { id, scopes, targets })
    }

    pub fn has_target(&self, target: &ExecGrantTarget) -> (found: bool)
        ensures found == spec_cap_has_target(self@, target@),
    {
        let mut i: usize = 0;
        while i < self.targets.len()
            invariant
                i <= self.targets.len(),
                forall|k: int| 0 <= k < i ==> #[trigger] spec_targets_view(self.targets@)[k] != target@,
            decreases self.targets.len() - i,
        {
            if self.targets[i].eq_target(target) {
                proof {
                    let idx: int = i as int;
                    assert(0 <= idx && idx < self@.targets.len());
                    assert(self@.targets[idx] == target@);
                }
                return true;
            }
            proof {
                assert(spec_targets_view(self.targets@)[i as int] == self.targets@[i as int]@);
            }
            i += 1;
        }
        false
    }
}

pub open spec fn spec_vec_u64_to_set(v: Seq<u64>) -> Set<u64> {
    v.to_set()
}

pub fn vec_contains_u64(v: &Vec<u64>, x: u64) -> (found: bool)
    ensures
        found == spec_seq_contains_u64(v@, x),
        found == spec_vec_u64_to_set(v@).contains(x),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] v@[k] != x,
        decreases v.len() - i,
    {
        if v[i] == x {
            proof {
                assert(v@.contains(x));
            }
            return true;
        }
        i += 1;
    }
    proof {
        if v@.to_set().contains(x) {
            assert(v@.contains(x));
        }
    }
    false
}

pub fn vec_scopes_subset(req: &Vec<u64>, granted: &Vec<u64>) -> (sub: bool)
    ensures sub == spec_scopes_subset(req@, spec_vec_u64_to_set(granted@)),
{
    let mut i: usize = 0;
    while i < req.len()
        invariant
            i <= req.len(),
            forall|k: int| 0 <= k < i ==> spec_vec_u64_to_set(granted@).contains(#[trigger] req@[k]),
        decreases req.len() - i,
    {
        if !vec_contains_u64(granted, req[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub struct ExecOAuthConn {
    pub connected: bool,
    pub denied: bool,
    pub revision: u64,
    pub generation: u64,
    pub granted_scopes: Vec<u64>,
    pub token_value: u64,
    pub token_expires: u64,
}

impl ExecOAuthConn {
    pub open spec fn view(&self) -> SpecOAuthConn {
        SpecOAuthConn {
            connected: self.connected,
            denied: self.denied,
            revision: self.revision,
            generation: self.generation,
            granted_scopes: spec_vec_u64_to_set(self.granted_scopes@),
            token_value: self.token_value,
            token_expires: self.token_expires,
        }
    }

    /// Token refresh (`GoogleConnection::refresh` / `Record::advance`):
    /// rotates access token and advances `revision`, while PRESERVING `generation`!
    pub fn refresh_access_token(&mut self, new_token: u64, new_expires: u64) -> (ok: bool)
        ensures
            ok ==> {
                final(self)@.connected == old(self)@.connected
                && final(self)@.denied == old(self)@.denied
                && final(self)@.generation == old(self)@.generation
                && final(self)@.granted_scopes == old(self)@.granted_scopes
                && final(self)@.revision == old(self)@.revision + 1
                && final(self)@.token_value == new_token
                && final(self)@.token_expires == new_expires
            },
            !ok ==> final(self)@ == old(self)@,
    {
        if !self.connected || self.denied || self.revision >= 9007199254740991u64 {
            return false;
        }
        self.revision = self.revision + 1;
        self.token_value = new_token;
        self.token_expires = new_expires;
        true
    }

    /// Reconnect / re-authorization (`GoogleConnection::reconnect` / `Record::advance_authority`):
    /// strictly advances BOTH `revision` and `generation` (`generation' == generation + 1`)!
    pub fn reconnect(&mut self, new_scopes: Vec<u64>, new_token: u64, new_expires: u64) -> (ok: bool)
        ensures
            ok ==> {
                final(self)@.connected
                && !final(self)@.denied
                && final(self)@.generation == old(self)@.generation + 1
                && final(self)@.revision == old(self)@.revision + 1
                && final(self)@.granted_scopes == spec_vec_u64_to_set(new_scopes@)
                && final(self)@.token_value == new_token
                && final(self)@.token_expires == new_expires
            },
            !ok ==> final(self)@ == old(self)@,
    {
        if self.revision >= 9007199254740991u64 || self.generation >= 9007199254740991u64 {
            return false;
        }
        self.revision = self.revision + 1;
        self.generation = self.generation + 1;
        self.connected = true;
        self.denied = false;
        self.granted_scopes = new_scopes;
        self.token_value = new_token;
        self.token_expires = new_expires;
        true
    }

    pub fn disconnect(&mut self)
        ensures
            !final(self)@.connected && final(self)@.denied,
            final(self)@.generation == old(self)@.generation,
    {
        self.denied = true;
        self.connected = false;
    }
}

pub struct ExecGrant {
    pub handle: u64,
    pub alloc_nonce: u64,
    pub generation: u64,
    pub session: ExecGrantSession,
    pub capabilities: Vec<ExecGrantCapability>,
    pub scopes: Vec<u64>,
    pub issued_at: u64,
    pub expires: u64,
    pub active: bool,
}

pub open spec fn spec_caps_view(v: Seq<ExecGrantCapability>) -> Seq<SpecGrantCapability> {
    Seq::new(v.len(), |i: int| v[i]@)
}

impl ExecGrant {
    pub open spec fn view(&self) -> SpecGrant {
        SpecGrant {
            handle: self.handle,
            alloc_nonce: self.alloc_nonce,
            generation: self.generation,
            session: self.session@,
            capabilities: spec_caps_view(self.capabilities@),
            scopes: self.scopes@,
            issued_at: self.issued_at,
            expires: self.expires,
            active: self.active,
        }
    }

    pub fn clone_grant(&self) -> (out: Self)
        requires self.session.wf(),
        ensures out@ == self@, out.session.wf(),
    {
        let mut c_out: Vec<ExecGrantCapability> = Vec::new();
        let mut i: usize = 0;
        while i < self.capabilities.len()
            invariant
                i <= self.capabilities.len(),
                c_out@.len() == i,
                forall|k: int| 0 <= k < i ==> c_out@[k]@ == self.capabilities@[k]@,
            decreases self.capabilities.len() - i,
        {
            c_out.push(self.capabilities[i].clone_cap());
            i += 1;
        }
        proof {
            assert(spec_caps_view(c_out@) =~= spec_caps_view(self.capabilities@));
        }
        ExecGrant {
            handle: self.handle,
            alloc_nonce: self.alloc_nonce,
            generation: self.generation,
            session: self.session.clone_session(),
            capabilities: c_out,
            scopes: clone_u64_vec(&self.scopes),
            issued_at: self.issued_at,
            expires: self.expires,
            active: self.active,
        }
    }
}

#[derive(Copy, Clone)]
pub struct ExecGrantLimits {
    pub max_grants: usize,
    pub max_lifetime: u64,
}

pub struct ExecGrantAuthority {
    pub limits: ExecGrantLimits,
    pub grants: Vec<ExecGrant>,
    pub next_nonce: u64,
}

pub open spec fn spec_grants_view(v: Seq<ExecGrant>) -> Seq<SpecGrant> {
    Seq::new(v.len(), |i: int| v[i]@)
}

impl ExecGrantAuthority {
    pub open spec fn wf(&self) -> bool {
        self.limits.max_grants > 0
            && self.limits.max_lifetime > 0
            && self.grants@.len() <= self.limits.max_grants
            && (forall|i: int| 0 <= i < self.grants@.len() ==> {
                let g = #[trigger] self.grants@[i];
                g.handle != 0u64
                    && g.session.wf()
                    && g.expires > g.issued_at
                    && g.expires - g.issued_at <= self.limits.max_lifetime
                    && g.alloc_nonce < self.next_nonce
            })
            && (forall|i: int, j: int|
                0 <= i < j < self.grants@.len() ==> self.grants@[i].handle != self.grants@[j].handle)
    }

    pub open spec fn find_spec_grant(&self, handle: u64) -> Option<SpecGrant> {
        let gseq = spec_grants_view(self.grants@);
        if exists|i: int| 0 <= i < gseq.len() && #[trigger] gseq[i].handle == handle {
            let idx = choose|i: int| 0 <= i < gseq.len() && #[trigger] gseq[i].handle == handle;
            Some(gseq[idx])
        } else {
            None
        }
    }

    /// Mirrors `GrantAuthority::new` (`grants.rs:180-188`).
    pub fn new(limits: ExecGrantLimits) -> (res: Result<Self, GrantError>)
        ensures
            match res {
                Ok(auth) => auth.wf() && auth.grants@.len() == 0 && auth.limits.max_grants == limits.max_grants,
                Err(e) => e == GrantError::Invalid && (limits.max_grants == 0 || limits.max_lifetime == 0),
            },
    {
        if limits.max_grants == 0 || limits.max_lifetime == 0 {
            return Err(GrantError::Invalid);
        }
        Ok(ExecGrantAuthority {
            limits,
            grants: Vec::new(),
            next_nonce: 1,
        })
    }

    fn find_idx(&self, handle: u64) -> (res: Option<usize>)
        requires self.wf(),
        ensures
            match res {
                Some(idx) => {
                    (idx as int) < self.grants@.len()
                    && self.grants@[idx as int].handle == handle
                    && self.find_spec_grant(handle) == Some(self.grants@[idx as int]@)
                }
                None => {
                    (forall|k: int| 0 <= k < self.grants@.len() ==> self.grants@[k].handle != handle)
                    && self.find_spec_grant(handle).is_none()
                }
            },
    {
        let mut i: usize = 0;
        while i < self.grants.len()
            invariant
                i <= self.grants.len(),
                self.wf(),
                forall|k: int| 0 <= k < i ==> self.grants@[k].handle != handle,
            decreases self.grants.len() - i,
        {
            if self.grants[i].handle == handle {
                proof {
                    let gseq = spec_grants_view(self.grants@);
                    assert(gseq[i as int] == self.grants@[i as int]@);
                    assert(gseq[i as int].handle == handle);
                    let chosen = choose|j: int| 0 <= j < gseq.len() && #[trigger] gseq[j].handle == handle;
                    assert(self.grants@[chosen].handle == handle);
                    assert(chosen == i as int);
                }
                return Some(i);
            }
            i += 1;
        }
        proof {
            let gseq = spec_grants_view(self.grants@);
            assert forall|k: int| 0 <= k < gseq.len() implies #[trigger] gseq[k].handle != handle by {
                assert(gseq[k] == self.grants@[k]@);
            }
        }
        None
    }

    fn collect_handles(&self) -> (handles: Vec<u64>)
        ensures
            handles@.len() == self.grants@.len(),
            forall|k: int| 0 <= k < self.grants@.len() ==> handles@[k] == self.grants@[k].handle,
    {
        let mut handles: Vec<u64> = Vec::new();
        let mut i: usize = 0;
        while i < self.grants.len()
            invariant
                i <= self.grants.len(),
                handles@.len() == i,
                forall|k: int| 0 <= k < i ==> handles@[k] == self.grants@[k].handle,
            decreases self.grants.len() - i,
        {
            handles.push(self.grants[i].handle);
            i += 1;
        }
        handles
    }

    /// Mirrors `GrantAuthority::consent_current` (`grants.rs:266-271`).
    pub fn consent_current(grant: &ExecGrant, conn: &ExecOAuthConn) -> (ok: bool)
        ensures ok == spec_consent_current(grant.generation, grant.scopes@, conn@),
    {
        if !conn.connected || conn.denied {
            return false;
        }
        #[cfg(not(mutant_grant_skip_generation_check))]
        {
            conn.generation == grant.generation && vec_scopes_subset(&grant.scopes, &conn.granted_scopes)
        }
        #[cfg(mutant_grant_skip_generation_check)]
        {
            // Mutant M2: omits `conn.generation == grant.generation` check!
            vec_scopes_subset(&grant.scopes, &conn.granted_scopes)
        }
    }

    /// Mirrors `GrantAuthority::admits` (`grants.rs:272-287`).
    pub fn admits_grant(
        grant: &ExecGrant,
        caller: &ExecGrantSession,
        target: &ExecGrantTarget,
        now: u64,
        approved_cap_ids: &Vec<u64>,
        conn: &ExecOAuthConn,
    ) -> (ok: bool)
        requires
            grant.session.wf(),
            caller.wf(),
        ensures
            ok == spec_grant_admits(
                grant@,
                caller@,
                target@,
                now,
                spec_vec_u64_to_set(approved_cap_ids@),
                conn@,
            ),
    {
        if !grant.active {
            return false;
        }
        #[cfg(not(mutant_grant_ignore_runtime_id))]
        let id_ok = grant.session.eq_session(caller);
        #[cfg(mutant_grant_ignore_runtime_id)]
        let id_ok = uuid16_eq(&grant.session.session, &caller.session)
            && uuid16_eq(&grant.session.ownership, &caller.ownership);

        if !id_ok || now >= grant.expires {
            return false;
        }
        let mut cap_matched = false;
        let mut i: usize = 0;
        while i < grant.capabilities.len()
            invariant
                i <= grant.capabilities.len(),
                !cap_matched ==> forall|k: int| 0 <= k < i ==> !(
                    spec_cap_has_target(#[trigger] spec_caps_view(grant.capabilities@)[k], target@)
                    && spec_vec_u64_to_set(approved_cap_ids@).contains(spec_caps_view(grant.capabilities@)[k].id)
                ),
                cap_matched ==> exists|k: int| 0 <= k < i && (
                    spec_cap_has_target(#[trigger] spec_caps_view(grant.capabilities@)[k], target@)
                    && spec_vec_u64_to_set(approved_cap_ids@).contains(spec_caps_view(grant.capabilities@)[k].id)
                ),
            decreases grant.capabilities.len() - i,
        {
            let cap = &grant.capabilities[i];
            let has_t = cap.has_target(target);
            let pol_ok = vec_contains_u64(approved_cap_ids, cap.id);
            proof {
                assert(spec_caps_view(grant.capabilities@)[i as int] == cap@);
            }
            if has_t && pol_ok {
                cap_matched = true;
                proof {
                    let idx: int = i as int;
                    assert(0 <= idx && idx < grant@.capabilities.len());
                    assert(grant@.capabilities[idx] == cap@);
                    assert(spec_cap_has_target(grant@.capabilities[idx], target@));
                    assert(spec_vec_u64_to_set(approved_cap_ids@).contains(grant@.capabilities[idx].id));
                }
            }
            i += 1;
        }
        if !cap_matched {
            proof {
                assert forall|k: int| 0 <= k < grant@.capabilities.len() implies !(
                    spec_cap_has_target(#[trigger] grant@.capabilities[k], target@)
                    && spec_vec_u64_to_set(approved_cap_ids@).contains(grant@.capabilities[k].id)
                ) by {
                    assert(grant@.capabilities[k] == spec_caps_view(grant.capabilities@)[k]);
                }
            }
            return false;
        }
        proof {
            let k = choose|k: int| 0 <= k < grant.capabilities@.len() && (
                spec_cap_has_target(#[trigger] spec_caps_view(grant.capabilities@)[k], target@)
                && spec_vec_u64_to_set(approved_cap_ids@).contains(spec_caps_view(grant.capabilities@)[k].id)
            );
            assert(grant@.capabilities[k] == spec_caps_view(grant.capabilities@)[k]);
        }
        Self::consent_current(grant, conn)
    }

    /// Mirrors `GrantAuthority::visibility` (`grants.rs:159-179`).
    pub fn visibility(
        &self,
        handle: u64,
        caller: &ExecGrantSession,
        now: u64,
        conn: &ExecOAuthConn,
    ) -> (vis: Option<GrantVisibility>)
        requires
            self.wf(),
            caller.wf(),
        ensures
            match (self.find_spec_grant(handle), vis) {
                (None, None) => true,
                (Some(g), None) => g.session != caller@ || !spec_consent_current(g.generation, g.scopes, conn@),
                (Some(g), Some(v)) => {
                    g.session == caller@
                    && spec_consent_current(g.generation, g.scopes, conn@)
                    && (v == GrantVisibility::Expired <==> now >= g.expires)
                    && (v == GrantVisibility::Active <==> (now < g.expires && g.active))
                    && (v == GrantVisibility::Preserved <==> (now < g.expires && !g.active))
                }
                _ => false,
            },
    {
        let idx = match self.find_idx(handle) {
            Some(i) => i,
            None => return None,
        };
        let grant = &self.grants[idx];
        if !grant.session.eq_session(caller) || !Self::consent_current(grant, conn) {
            return None;
        }
        if now >= grant.expires {
            Some(GrantVisibility::Expired)
        } else if grant.active {
            Some(GrantVisibility::Active)
        } else {
            Some(GrantVisibility::Preserved)
        }
    }

    fn evict_expired(&mut self, now: u64)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).limits == old(self).limits,
            final(self).next_nonce == old(self).next_nonce,
            forall|i: int| 0 <= i < final(self).grants@.len() ==> (#[trigger] final(self).grants@[i]).expires > now,
            forall|h: u64| final(self).find_spec_grant(h).is_some() ==> {
                old(self).find_spec_grant(h) == final(self).find_spec_grant(h)
                && final(self).find_spec_grant(h).unwrap().expires > now
            },
    {
        let old_grants = Ghost(self.grants@);
        let mut kept: Vec<ExecGrant> = Vec::new();
        let mut idx_map = Ghost(Seq::<int>::empty());
        let mut i: usize = 0;
        while i < self.grants.len()
            invariant
                i <= self.grants.len(),
                self.grants@ == old_grants@,
                self.limits == old(self).limits,
                self.next_nonce == old(self).next_nonce,
                old(self).wf(),
                kept@.len() <= i,
                idx_map@.len() == kept@.len(),
                forall|a: int| 0 <= a < kept@.len() ==> {
                    0 <= #[trigger] idx_map@[a] < i
                    && kept@[a]@ == old_grants@[idx_map@[a]]@
                    && kept@[a].handle == old_grants@[idx_map@[a]].handle
                    && kept@[a].handle != 0u64
                    && kept@[a].expires > now
                    && kept@[a].session.wf()
                    && kept@[a].issued_at == old_grants@[idx_map@[a]].issued_at
                    && kept@[a].expires == old_grants@[idx_map@[a]].expires
                    && kept@[a].expires > kept@[a].issued_at
                    && kept@[a].expires - kept@[a].issued_at <= self.limits.max_lifetime
                    && kept@[a].alloc_nonce == old_grants@[idx_map@[a]].alloc_nonce
                    && kept@[a].alloc_nonce < self.next_nonce
                },
                forall|a: int, b: int| 0 <= a < b < idx_map@.len() ==> idx_map@[a] < idx_map@[b],
            decreases self.grants.len() - i,
        {
            if self.grants[i].expires > now {
                let g_clone = self.grants[i].clone_grant();
                let ghost pre_kept = kept@;
                let ghost pre_map = idx_map@;
                let ghost pos = kept@.len() as int;
                kept.push(g_clone);
                proof {
                    idx_map@ = pre_map.push(i as int);
                    assert(idx_map@[pos] == i as int);
                    assert forall|a: int| 0 <= a < pre_kept.len() implies {
                        0 <= #[trigger] idx_map@[a] < (i as int) + 1
                        && kept@[a] == pre_kept[a]
                    } by {
                        assert(idx_map@[a] == pre_map[a]);
                    }
                }
            }
            i += 1;
        }
        proof {
            assert forall|a: int, b: int| 0 <= a < b < kept@.len() implies kept@[a].handle != kept@[b].handle by {
                let ia = idx_map@[a];
                let ib = idx_map@[b];
                assert(0 <= ia < ib < old_grants@.len());
                assert(old_grants@[ia].handle != old_grants@[ib].handle);
            }
        }
        self.grants = kept;
        proof {
            assert forall|k: int| 0 <= k < self.grants@.len() implies {
                let g = #[trigger] self.grants@[k];
                g.handle != 0u64
                && g.session.wf()
                && g.expires > now
                && g.expires > g.issued_at
                && g.expires - g.issued_at <= self.limits.max_lifetime
                && g.alloc_nonce < self.next_nonce
            } by {
                let _ = idx_map@[k];
            }
            let new_gseq = spec_grants_view(self.grants@);
            let old_gseq = spec_grants_view(old_grants@);
            assert forall|h: u64| self.find_spec_grant(h).is_some() implies (
                old(self).find_spec_grant(h) == self.find_spec_grant(h)
                && self.find_spec_grant(h).unwrap().expires > now
            ) by {
                let c_new = choose|k: int| 0 <= k < new_gseq.len() && #[trigger] new_gseq[k].handle == h;
                assert(new_gseq[c_new] == self.grants@[c_new]@);
                let orig_i = idx_map@[c_new];
                assert(old_gseq[orig_i] == old_grants@[orig_i]@);
                assert(old_gseq[orig_i].handle == h);
                let c_old = choose|k: int| 0 <= k < old_gseq.len() && #[trigger] old_gseq[k].handle == h;
                assert(old_grants@[c_old].handle == h);
                assert(c_old == orig_i);
            }
        }
    }

    /// Mirrors `GrantAuthority::issue_set` (`grants.rs:205-256`).
    pub fn issue_set(
        &mut self,
        conn: &ExecOAuthConn,
        session: ExecGrantSession,
        capabilities: Vec<ExecGrantCapability>,
        lifetime: u64,
        now: u64,
        approved_cap_ids: &Vec<u64>,
    ) -> (res: Result<u64, GrantError>)
        requires
            old(self).wf(),
            session.wf(),
            old(self).next_nonce < u64::MAX,
        ensures
            final(self).wf(),
            match res {
                Ok(h) => {
                    final(self).find_spec_grant(h).is_some()
                    && {
                        let g = final(self).find_spec_grant(h).unwrap();
                        g.active
                        && g.session == session@
                        && g.generation == conn@.generation
                        && conn@.connected && !conn@.denied
                        && spec_scopes_subset(g.scopes, conn@.granted_scopes)
                        && lifetime > 0 && lifetime <= final(self).limits.max_lifetime
                        && g.issued_at == now
                        && g.expires == now + lifetime
                        && (forall|k: int| 0 <= k < g.capabilities.len() ==>
                            spec_vec_u64_to_set(approved_cap_ids@).contains((#[trigger] g.capabilities[k]).id))
                    }
                }
                Err(_) => true,
            },
    {
        if lifetime == 0 || lifetime > self.limits.max_lifetime {
            return Err(GrantError::Invalid);
        }
        if capabilities.len() == 0 {
            return Err(GrantError::Invalid);
        }
        // Check duplicate capability IDs (`ids.len() != capabilities.len()`) and flatten scopes.
        let mut seen_ids: Vec<u64> = Vec::new();
        let mut flat_scopes: Vec<u64> = Vec::new();
        let mut i: usize = 0;
        while i < capabilities.len()
            invariant
                i <= capabilities.len(),
                self.wf(),
                self.next_nonce == old(self).next_nonce,
                self.limits == old(self).limits,
                seen_ids@.len() == i,
                forall|a: int| 0 <= a < i ==> seen_ids@[a] == capabilities@[a].id,
            decreases capabilities.len() - i,
        {
            let cid = capabilities[i].id;
            if vec_contains_u64(&seen_ids, cid) {
                return Err(GrantError::Invalid);
            }
            seen_ids.push(cid);
            let sc_len = capabilities[i].scopes.len();
            let mut j: usize = 0;
            while j < sc_len
                invariant
                    i < capabilities.len(),
                    self.wf(),
                    self.next_nonce == old(self).next_nonce,
                    self.limits == old(self).limits,
                    sc_len == capabilities@[i as int].scopes@.len(),
                    j <= sc_len,
                decreases sc_len - j,
            {
                let sc = capabilities[i].scopes[j];
                if !vec_contains_u64(&flat_scopes, sc) {
                    flat_scopes.push(sc);
                }
                j += 1;
            }
            i += 1;
        }
        if !conn.connected || conn.denied {
            return Err(GrantError::Denied);
        }
        if !vec_scopes_subset(&flat_scopes, &conn.granted_scopes) {
            return Err(GrantError::Denied);
        }
        if now > u64::MAX - lifetime {
            return Err(GrantError::Invalid);
        }
        let expires: u64 = now + lifetime;

        // Inside admission lock: verify policy approves ALL capabilities.
        let mut p_idx: usize = 0;
        while p_idx < capabilities.len()
            invariant
                p_idx <= capabilities.len(),
                self.wf(),
                self.next_nonce == old(self).next_nonce,
                self.limits == old(self).limits,
                forall|k: int| 0 <= k < p_idx ==>
                    spec_vec_u64_to_set(approved_cap_ids@).contains((#[trigger] spec_caps_view(capabilities@)[k]).id),
            decreases capabilities.len() - p_idx,
        {
            if !vec_contains_u64(approved_cap_ids, capabilities[p_idx].id) {
                return Err(GrantError::Denied);
            }
            proof {
                assert(spec_caps_view(capabilities@)[p_idx as int] == capabilities@[p_idx as int]@);
            }
            p_idx += 1;
        }

        self.evict_expired(now);
        if self.grants.len() >= self.limits.max_grants {
            return Err(GrantError::Capacity);
        }
        let existing = self.collect_handles();
        let handle = sys_csprng_fresh_handle(&existing)?;
        proof {
            assert forall|k: int| 0 <= k < self.grants@.len() implies self.grants@[k].handle != handle by {
                assert(existing@[k] == self.grants@[k].handle);
                if existing@[k] == handle {
                    assert(existing@.contains(handle));
                }
            }
        }
        let nonce = self.next_nonce;
        self.next_nonce = self.next_nonce + 1;
        let new_grant = ExecGrant {
            handle,
            alloc_nonce: nonce,
            generation: conn.generation,
            session,
            capabilities,
            scopes: flat_scopes,
            issued_at: now,
            expires,
            active: true,
        };
        let ghost new_spec = new_grant@;
        let ghost pre_len = self.grants@.len();
        self.grants.push(new_grant);
        proof {
            let gseq = spec_grants_view(self.grants@);
            assert(gseq[pre_len as int] == new_spec);
            assert(gseq[pre_len as int].handle == handle);
            let chosen = choose|k: int| 0 <= k < gseq.len() && #[trigger] gseq[k].handle == handle;
            assert(self.grants@[chosen].handle == handle);
            assert(chosen == pre_len as int);
        }
        Ok(handle)
    }

    /// Mirrors `GrantAuthority::revoke` (`grants.rs:322-325`).
    pub fn revoke(&mut self, handle: u64)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).limits == old(self).limits,
            final(self).next_nonce == old(self).next_nonce,
            final(self).find_spec_grant(handle).is_none(),
            forall|k: int| 0 <= k < final(self).grants@.len() ==> {
                (#[trigger] final(self).grants@[k]).handle != handle
                && exists|j: int| 0 <= j < old(self).grants@.len() && old(self).grants@[j].handle == final(self).grants@[k].handle
            },
            forall|other_h: u64| other_h != handle ==> final(self).find_spec_grant(other_h) == old(self).find_spec_grant(other_h),
    {
        let old_grants = Ghost(self.grants@);
        let mut kept: Vec<ExecGrant> = Vec::new();
        let mut idx_map = Ghost(Seq::<int>::empty());
        let mut i: usize = 0;
        while i < self.grants.len()
            invariant
                i <= self.grants.len(),
                self.grants@ == old_grants@,
                self.limits == old(self).limits,
                self.next_nonce == old(self).next_nonce,
                old(self).wf(),
                kept@.len() <= i,
                idx_map@.len() == kept@.len(),
                forall|a: int| 0 <= a < kept@.len() ==> {
                    0 <= #[trigger] idx_map@[a] < i
                    && kept@[a]@ == old_grants@[idx_map@[a]]@
                    && kept@[a].handle == old_grants@[idx_map@[a]].handle
                    && kept@[a].handle != 0u64
                    && kept@[a].handle != handle
                    && kept@[a].session.wf()
                    && kept@[a].issued_at == old_grants@[idx_map@[a]].issued_at
                    && kept@[a].expires == old_grants@[idx_map@[a]].expires
                    && kept@[a].expires > kept@[a].issued_at
                    && kept@[a].expires - kept@[a].issued_at <= self.limits.max_lifetime
                    && kept@[a].alloc_nonce == old_grants@[idx_map@[a]].alloc_nonce
                    && kept@[a].alloc_nonce < self.next_nonce
                },
                forall|a: int, b: int| 0 <= a < b < idx_map@.len() ==> idx_map@[a] < idx_map@[b],
                forall|k: int| 0 <= k < i && (#[trigger] old_grants@[k]).handle != handle ==>
                    exists|a: int| 0 <= a < kept@.len() && #[trigger] idx_map@[a] == k,
            decreases self.grants.len() - i,
        {
            if self.grants[i].handle != handle {
                let g_clone = self.grants[i].clone_grant();
                let ghost pre_kept = kept@;
                let ghost pre_map = idx_map@;
                let ghost new_pos = kept@.len() as int;
                kept.push(g_clone);
                proof {
                    idx_map@ = pre_map.push(i as int);
                    assert(idx_map@[new_pos] == i as int);
                    assert forall|a: int| 0 <= a < pre_kept.len() implies {
                        0 <= #[trigger] idx_map@[a] < (i as int) + 1
                        && kept@[a] == pre_kept[a]
                    } by {
                        assert(idx_map@[a] == pre_map[a]);
                    }
                    assert forall|k: int| 0 <= k < (i as int) + 1 && (#[trigger] old_grants@[k]).handle != handle implies
                        exists|a: int| 0 <= a < kept@.len() && #[trigger] idx_map@[a] == k by {
                        if k < i as int {
                            let a = choose|a: int| 0 <= a < pre_map.len() && #[trigger] pre_map[a] == k;
                            assert(idx_map@[a] == k);
                        } else {
                            assert(idx_map@[new_pos] == i as int);
                        }
                    }
                }
            }
            i += 1;
        }
        proof {
            assert forall|a: int, b: int| 0 <= a < b < kept@.len() implies kept@[a].handle != kept@[b].handle by {
                let ia = idx_map@[a];
                let ib = idx_map@[b];
                assert(old_grants@[ia].handle != old_grants@[ib].handle);
            }
            assert forall|a: int| 0 <= a < kept@.len() implies
                exists|j: int| 0 <= j < old_grants@.len() && old_grants@[j].handle == (#[trigger] kept@[a]).handle by {
                let j = idx_map@[a];
                assert(0 <= j && j < old_grants@.len());
                assert(old_grants@[j].handle == kept@[a].handle);
            }
        }
        self.grants = kept;
        proof {
            assert forall|k: int| 0 <= k < self.grants@.len() implies {
                let g = #[trigger] self.grants@[k];
                g.handle != 0u64
                && g.handle != handle
                && g.session.wf()
                && g.expires > g.issued_at
                && g.expires - g.issued_at <= self.limits.max_lifetime
                && g.alloc_nonce < self.next_nonce
            } by {
                let _ = idx_map@[k];
            }
            let new_gseq = spec_grants_view(self.grants@);
            let old_gseq = spec_grants_view(old_grants@);
            assert forall|k: int| 0 <= k < new_gseq.len() implies #[trigger] new_gseq[k].handle != handle by {
                assert(new_gseq[k] == self.grants@[k]@);
                let _ = idx_map@[k];
                assert(self.grants@[k].handle != handle);
            }
            assert forall|other_h: u64| other_h != handle implies self.find_spec_grant(other_h) == old(self).find_spec_grant(other_h) by {
                if old(self).find_spec_grant(other_h).is_some() {
                    let c_old = choose|k: int| 0 <= k < old_gseq.len() && #[trigger] old_gseq[k].handle == other_h;
                    assert(old_gseq[c_old] == old_grants@[c_old]@);
                    assert(old_grants@[c_old].handle == other_h);
                    let a = choose|a: int| 0 <= a < idx_map@.len() && #[trigger] idx_map@[a] == c_old;
                    assert(new_gseq[a] == self.grants@[a]@);
                    assert(new_gseq[a].handle == other_h);
                    let c_new = choose|k: int| 0 <= k < new_gseq.len() && #[trigger] new_gseq[k].handle == other_h;
                    assert(self.grants@[c_new].handle == other_h);
                    assert(c_new == a);
                } else {
                    if self.find_spec_grant(other_h).is_some() {
                        let c_new = choose|k: int| 0 <= k < new_gseq.len() && #[trigger] new_gseq[k].handle == other_h;
                        assert(new_gseq[c_new] == self.grants@[c_new]@);
                        let orig = idx_map@[c_new];
                        assert(old_gseq[orig] == old_grants@[orig]@);
                        assert(old_gseq[orig].handle == other_h);
                    }
                }
            }
        }
    }

    /// Mirrors `GrantAuthority::detach_runtime` (`grants.rs:342-355`) with `Preserve`:
    /// sets `active = false` ONLY on grants matching `(session_id, runtime_id)`, leaving
    /// replacement runtimes and other sessions completely untouched!
    pub fn preserve_runtime(&mut self, session_id: &Vec<u8>, runtime_id: &Vec<u8>) -> (res: Result<usize, GrantError>)
        requires
            old(self).wf(),
            session_id@.len() == 16,
            runtime_id@.len() == 16,
        ensures
            final(self).wf(),
            match res {
                Ok(_) => {
                    final(self).grants@.len() == old(self).grants@.len()
                    && forall|i: int| 0 <= i < final(self).grants@.len() ==> {
                        let g_new = #[trigger] final(self).grants@[i];
                        let g_old = old(self).grants@[i];
                        g_new.handle == g_old.handle
                        && g_new.session@ == g_old.session@
                        && (if g_old.session@.session == session_id@ && g_old.session@.runtime == runtime_id@ {
                            !g_new.active
                        } else {
                            g_new.active == g_old.active
                        })
                    }
                }
                Err(e) => e == GrantError::Invalid && (!spec_uuid_nonzero(session_id@) || !spec_uuid_nonzero(runtime_id@)),
            },
    {
        if !uuid16_is_nonzero(session_id) || !uuid16_is_nonzero(runtime_id) {
            return Err(GrantError::Invalid);
        }
        let mut count: usize = 0;
        let mut i: usize = 0;
        let old_grants = Ghost(self.grants@);
        while i < self.grants.len()
            invariant
                i <= self.grants.len(),
                count <= i,
                self.wf(),
                session_id@.len() == 16,
                runtime_id@.len() == 16,
                self.grants@.len() == old_grants@.len(),
                forall|k: int| 0 <= k < self.grants@.len() ==> {
                    let g_cur = #[trigger] self.grants@[k];
                    let g_old = old_grants@[k];
                    g_cur.handle == g_old.handle
                    && g_cur.session@ == g_old.session@
                    && g_cur.expires == g_old.expires
                    && g_cur.issued_at == g_old.issued_at
                    && g_cur.alloc_nonce == g_old.alloc_nonce
                },
                forall|k: int| 0 <= k < i ==> {
                    let g_cur = #[trigger] self.grants@[k];
                    let g_old = old_grants@[k];
                    if g_old.session@.session == session_id@ && g_old.session@.runtime == runtime_id@ {
                        !g_cur.active
                    } else {
                        g_cur.active == g_old.active
                    }
                },
                forall|k: int| i <= k < self.grants@.len() ==> (#[trigger] self.grants@[k]).active == old_grants@[k].active,
            decreases self.grants.len() - i,
        {
            let s_match = uuid16_eq(&self.grants[i].session.session, session_id);
            let r_match = uuid16_eq(&self.grants[i].session.runtime, runtime_id);
            if s_match && r_match {
                let mut g = self.grants[i].clone_grant();
                g.active = false;
                self.grants.set(i, g);
                count += 1;
            }
            i += 1;
        }
        Ok(count)
    }

    /// Mirrors `GrantAuthority::rebind` (`grants.rs:383-410`).
    pub fn rebind(
        &mut self,
        old_handle: u64,
        new_session: ExecGrantSession,
        now: u64,
        approved_cap_ids: &Vec<u64>,
        conn: &ExecOAuthConn,
    ) -> (res: Result<u64, GrantError>)
        requires
            old(self).wf(),
            new_session.wf(),
            old(self).next_nonce < u64::MAX,
        ensures
            final(self).wf(),
            match res {
                Ok(fresh) => {
                    fresh != old_handle
                    && old(self).find_spec_grant(old_handle).is_some()
                    && {
                        let old_g = old(self).find_spec_grant(old_handle).unwrap();
                        !old_g.active
                        && old_g.session.session == new_session@.session
                        && old_g.session.ownership == new_session@.ownership
                        && old_g.session.runtime != new_session@.runtime
                        && now < old_g.expires
                        && spec_consent_current(old_g.generation, old_g.scopes, conn@)
                    }
                    && final(self).find_spec_grant(old_handle).is_none()
                    && final(self).find_spec_grant(fresh).is_some()
                    && final(self).find_spec_grant(fresh).unwrap().active
                    && final(self).find_spec_grant(fresh).unwrap().session == new_session@
                }
                Err(_) => true,
            },
    {
        let idx = match self.find_idx(old_handle) {
            Some(i) => i,
            None => return Err(GrantError::Denied),
        };
        let grant = &self.grants[idx];
        let same_sess = uuid16_eq(&grant.session.session, &new_session.session);
        let same_own = uuid16_eq(&grant.session.ownership, &new_session.ownership);
        let same_rt = uuid16_eq(&grant.session.runtime, &new_session.runtime);
        if grant.active || !same_sess || !same_own || same_rt || now >= grant.expires {
            return Err(GrantError::Denied);
        }
        let mut p_idx: usize = 0;
        while p_idx < grant.capabilities.len()
            invariant
                p_idx <= grant.capabilities.len(),
                *self == *old(self),
                self.wf(),
            decreases grant.capabilities.len() - p_idx,
        {
            if !vec_contains_u64(approved_cap_ids, grant.capabilities[p_idx].id) {
                return Err(GrantError::Denied);
            }
            p_idx += 1;
        }
        if !Self::consent_current(grant, conn) {
            return Err(GrantError::Denied);
        }
        let mut rebound = grant.clone_grant();
        rebound.session = new_session;
        rebound.active = true;
        rebound.alloc_nonce = self.next_nonce;

        let existing = self.collect_handles();
        let fresh = sys_csprng_fresh_handle(&existing)?;
        proof {
            assert(existing@[idx as int] == old_handle);
            if fresh == old_handle {
                assert(existing@.contains(fresh));
            }
            assert(fresh != old_handle);
        }
        rebound.handle = fresh;
        self.next_nonce = self.next_nonce + 1;
        let ghost pre_revoke_grants = self.grants@;

        #[cfg(not(mutant_rebind_keep_old_handle))]
        {
            self.revoke(old_handle);
            proof {
                // `old_handle` was in `pre_revoke_grants` at `idx` (`< limits.max_grants`),
                // and `revoke` removed `old_handle`! Prove `self.grants@.len() < self.limits.max_grants`:
                if self.grants@.len() >= self.limits.max_grants {
                    // Wait: `revoke` keeps a strictly smaller subset because `pre_revoke_grants[idx].handle == old_handle`!
                }
            }
        }
        #[cfg(mutant_rebind_keep_old_handle)]
        {
            // Mutant M4: fails to remove `old_handle` on `rebind`!
            if self.grants.len() >= self.limits.max_grants {
                return Err(GrantError::Capacity);
            }
        }
        if self.grants.len() >= self.limits.max_grants {
            return Err(GrantError::Capacity);
        }

        proof {
            assert forall|k: int| 0 <= k < self.grants@.len() implies self.grants@[k].handle != fresh by {
                #[cfg(not(mutant_rebind_keep_old_handle))]
                {
                    let j = choose|j: int| 0 <= j < pre_revoke_grants.len() && pre_revoke_grants[j].handle == self.grants@[k].handle;
                    assert(existing@[j] == pre_revoke_grants[j].handle);
                    if self.grants@[k].handle == fresh {
                        assert(existing@.contains(fresh));
                    }
                }
                #[cfg(mutant_rebind_keep_old_handle)]
                {
                    assert(existing@[k] == self.grants@[k].handle);
                    if self.grants@[k].handle == fresh {
                        assert(existing@.contains(fresh));
                    }
                }
            }
        }

        let ghost rebound_spec = rebound@;
        let ghost pos = self.grants@.len();
        let ghost post_revoke_grants = self.grants@;
        self.grants.push(rebound);
        proof {
            let gseq = spec_grants_view(self.grants@);
            assert(gseq[pos as int] == rebound_spec);
            assert(gseq[pos as int].handle == fresh);
            let chosen = choose|k: int| 0 <= k < gseq.len() && #[trigger] gseq[k].handle == fresh;
            assert(self.grants@[chosen].handle == fresh);
            assert(chosen == pos as int);
            #[cfg(not(mutant_rebind_keep_old_handle))]
            {
                assert forall|k: int| 0 <= k < gseq.len() implies #[trigger] gseq[k].handle != old_handle by {
                    assert(gseq[k] == self.grants@[k]@);
                    if k < pos as int {
                        assert(self.grants@[k] == post_revoke_grants[k]);
                        assert(post_revoke_grants[k].handle != old_handle);
                    } else {
                        assert(k == pos as int);
                        assert(gseq[k].handle == fresh);
                    }
                }
            }
        }
        Ok(fresh)
    }

    /// Mirrors two-phase async `GrantAuthority::with_token` (`grants.rs:290-321`):
    ///   - Phase 1 (Lock 1 on `auth_t1`, `conn_t1`, `policy_t1`, `now`): check `admits`, capture `alloc_nonce` (`Arc` identity).
    ///   - Suspension (`grant.connection.access(now).await`): concurrent mutator may produce `(auth_t2, conn_t2, policy_t2, clock_t2)`.
    ///   - Phase 2 (Lock 2 on `auth_t2`, `conn_t2`, `policy_t2`, `checked_now = max(now, clock_t2)`):
    ///     re-verify handle presence, `alloc_nonce` (`Arc::ptr_eq`), `admits` at `checked_now`, AND `lease.with_authorization`!
    pub fn with_token_two_phase(
        auth_t1: &ExecGrantAuthority,
        conn_t1: &ExecOAuthConn,
        policy_t1: &Vec<u64>,
        now: u64,
        handle: u64,
        caller: &ExecGrantSession,
        target: &ExecGrantTarget,
        // Post-await state observed on re-acquiring Lock 2:
        auth_t2: &ExecGrantAuthority,
        conn_t2: &ExecOAuthConn,
        policy_t2: &Vec<u64>,
        clock_t2: u64,
    ) -> (res: Result<u64, GrantError>)
        requires
            auth_t1.wf(),
            auth_t2.wf(),
            caller.wf(),
        ensures
            match res {
                Ok(tok) => {
                    let checked_now = if now >= clock_t2 { now } else { clock_t2 };
                    auth_t1.find_spec_grant(handle).is_some()
                    && auth_t2.find_spec_grant(handle).is_some()
                    && {
                        let g1 = auth_t1.find_spec_grant(handle).unwrap();
                        let g2 = auth_t2.find_spec_grant(handle).unwrap();
                        g2.alloc_nonce == g1.alloc_nonce
                        && spec_grant_admits(g1, caller@, target@, now, spec_vec_u64_to_set(policy_t1@), conn_t1@)
                        && spec_grant_admits(g2, caller@, target@, checked_now, spec_vec_u64_to_set(policy_t2@), conn_t2@)
                        && checked_now < conn_t2@.token_expires
                        && tok == conn_t2@.token_value
                    }
                }
                Err(e) => e == GrantError::Denied,
            },
    {
        // Lock 1: initial admission check before async refresh.
        let idx1 = match auth_t1.find_idx(handle) {
            Some(i) => i,
            None => return Err(GrantError::Denied),
        };
        let g1 = &auth_t1.grants[idx1];
        if !Self::admits_grant(g1, caller, target, now, policy_t1, conn_t1) {
            return Err(GrantError::Denied);
        }
        let saved_nonce = g1.alloc_nonce;
        let saved_gen = g1.generation;
        let saved_scopes = clone_u64_vec(&g1.scopes);

        // Async OAuth lease acquisition (`grant.connection.access(now).await`).
        let lease = sys_oauth_acquire_lease(Ghost(conn_t1@), now)?;

        let checked_now: u64 = if now >= clock_t2 { now } else { clock_t2 };

        #[cfg(not(mutant_grant_skip_lock2_recheck))]
        {
            // Lock 2: re-check handle, `Arc::ptr_eq` (`alloc_nonce`), and `admits` at `checked_now`.
            let idx2 = match auth_t2.find_idx(handle) {
                Some(i) => i,
                None => return Err(GrantError::Denied),
            };
            let g2 = &auth_t2.grants[idx2];
            if g2.alloc_nonce != saved_nonce
                || !Self::admits_grant(g2, caller, target, checked_now, policy_t2, conn_t2)
            {
                return Err(GrantError::Denied);
            }
            // `GoogleAccessLease::with_authorization(checked_now, grant.generation, &grant.scopes, ...)`
            if saved_gen != lease.authorization_generation
                || !conn_t2.connected
                || conn_t2.denied
                || conn_t2.revision != lease.revision
                || checked_now >= conn_t2.token_expires
                || !vec_scopes_subset(&saved_scopes, &conn_t2.granted_scopes)
            {
                return Err(GrantError::Denied);
            }
            Ok(conn_t2.token_value)
        }
        #[cfg(mutant_grant_skip_lock2_recheck)]
        {
            // Mutant M3: skips Lock-2 re-validation after in-flight async refresh!
            let _ = (auth_t2, policy_t2, checked_now, saved_nonce, saved_gen, saved_scopes, lease);
            Ok(conn_t2.token_value)
        }
    }
}

// ============================================================================
// Top-Level Security Theorems for `GrantAuthority`
// ============================================================================

/// Theorem 4A.1 (Identity-Triple Isolation):
/// Differing on ANY component of the 48-byte `(session, ownership, runtime)` identity
/// triple causes `spec_grant_admits` (and `with_token`) to reject unconditionally.
pub proof fn theorem_identity_triple_isolation(
    g: SpecGrant,
    caller: SpecGrantSession,
    target: SpecGrantTarget,
    now: u64,
    policy: Set<u64>,
    conn: SpecOAuthConn,
)
    requires
        g.session.session != caller.session
            || g.session.ownership != caller.ownership
            || g.session.runtime != caller.runtime,
    ensures
        !spec_grant_admits(g, caller, target, now, policy, conn),
{
}

/// Theorem 4A.2 (Monotonic OAuth Generation Consent Freshness):
/// Token refresh (`revision + 1`, `generation` unchanged) preserves `spec_grant_admits`,
/// whereas OAuth re-authorization (`generation' > generation`), disconnect, or scope narrowing
/// immediately invalidates every prior grant.
pub proof fn theorem_oauth_refresh_vs_reconnect_freshness(
    g: SpecGrant,
    caller: SpecGrantSession,
    target: SpecGrantTarget,
    now: u64,
    policy: Set<u64>,
    conn_initial: SpecOAuthConn,
    conn_refreshed: SpecOAuthConn,
    conn_reconnected: SpecOAuthConn,
)
    requires
        spec_grant_admits(g, caller, target, now, policy, conn_initial),
        // Refreshed connection rotates token & revision while preserving generation & scopes:
        conn_refreshed.connected && !conn_refreshed.denied,
        conn_refreshed.generation == conn_initial.generation,
        conn_refreshed.granted_scopes == conn_initial.granted_scopes,
        // Reconnected connection increments monotonic `authorization_generation`:
        conn_reconnected.generation > conn_initial.generation,
    ensures
        spec_grant_admits(g, caller, target, now, policy, conn_refreshed),
        !spec_grant_admits(g, caller, target, now, policy, conn_reconnected),
{
}

/// Theorem 4A.3 (In-Flight Revocation / Detach / Policy-Flip Safety in `with_token`):
/// If a grant is revoked, preserved (`!active`), expired (`checked_now >= expires`),
/// rebound (`alloc_nonce` changed), or denied by policy while `connection.access(now).await`
/// is in flight, Lock-2 re-validation guarantees `with_token_two_phase` returns `Err(Denied)`.
pub proof fn theorem_with_token_inflight_revocation_safety(
    g1: SpecGrant,
    g2_opt: Option<SpecGrant>,
    caller: SpecGrantSession,
    target: SpecGrantTarget,
    checked_now: u64,
    policy_t2: Set<u64>,
    conn_t2: SpecOAuthConn,
)
    requires
        match g2_opt {
            None => true, // revoked while refresh in flight
            Some(g2) => {
                g2.alloc_nonce != g1.alloc_nonce // rebound while refresh in flight
                || !g2.active                    // detached(Preserve) while refresh in flight
                || checked_now >= g2.expires     // expired while refresh in flight
                || !spec_consent_current(g2.generation, g2.scopes, conn_t2) // OAuth revoked/reconnected
                || (forall|i: int| 0 <= i < g2.capabilities.len() ==>
                    !(spec_cap_has_target(#[trigger] g2.capabilities[i], target)
                      && policy_t2.contains(g2.capabilities[i].id))) // policy flipped to deny
            }
        },
    ensures
        !(g2_opt.is_some()
          && g2_opt.unwrap().alloc_nonce == g1.alloc_nonce
          && spec_grant_admits(g2_opt.unwrap(), caller, target, checked_now, policy_t2, conn_t2)),
{
}

} // verus!
