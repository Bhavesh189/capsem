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

// C-07 Probe: Host Lifecycle Gate (`host_state.rs`) + Guest-Host Vsock
// Replay & `4096`-`.clear()` Live Bug `B5` (`control_reader.rs:161-162`,
// `control_writer.rs:86-87`).

use vstd::prelude::*;

verus! {

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum HostState {
    Created,
    Booting,
    VsockConnected,
    Handshaking,
    Running,
    ShuttingDown,
    Stopped,
    Error,
}

pub open spec fn state_rank(s: HostState) -> nat {
    match s {
        HostState::Created => 0,
        HostState::Booting => 1,
        HostState::VsockConnected => 2,
        HostState::Handshaking => 3,
        HostState::Running => 4,
        HostState::ShuttingDown => 5,
        HostState::Error => 6,
        HostState::Stopped => 7,
    }
}

pub open spec fn is_valid_transition(from: HostState, to: HostState) -> bool {
    match (from, to) {
        (HostState::Created, HostState::Booting) => true,
        (HostState::Created, HostState::Error) => true,
        (HostState::Booting, HostState::VsockConnected) => true,
        (HostState::Booting, HostState::Error) => true,
        (HostState::Booting, HostState::Stopped) => true,
        (HostState::VsockConnected, HostState::Handshaking) => true,
        (HostState::VsockConnected, HostState::Error) => true,
        (HostState::VsockConnected, HostState::Stopped) => true,
        (HostState::Handshaking, HostState::Running) => true,
        (HostState::Handshaking, HostState::Error) => true,
        (HostState::Handshaking, HostState::Stopped) => true,
        (HostState::Running, HostState::ShuttingDown) => true,
        (HostState::Running, HostState::Error) => true,
        (HostState::Running, HostState::Stopped) => true,
        (HostState::ShuttingDown, HostState::Stopped) => true,
        (HostState::ShuttingDown, HostState::Error) => true,
        (HostState::Error, HostState::Stopped) => true,
        _ => false,
    }
}

pub fn check_transition(from: HostState, to: HostState) -> (ok: bool)
    ensures
        (ok == is_valid_transition(from, to)),
        ok ==> state_rank(from) < state_rank(to),
        matches!(from, HostState::Stopped) ==> !ok,
{
    #[cfg(mutant_c07_allow_stopped_to_running)]
    {
        // Mutant M1: permits Stopped -> Running (breaks DAG + absorbing sink).
        if matches!(from, HostState::Stopped) && matches!(to, HostState::Running) {
            return true;
        }
    }
    match (from, to) {
        (HostState::Created, HostState::Booting)
        | (HostState::Created, HostState::Error)
        | (HostState::Booting, HostState::VsockConnected)
        | (HostState::Booting, HostState::Error)
        | (HostState::Booting, HostState::Stopped)
        | (HostState::VsockConnected, HostState::Handshaking)
        | (HostState::VsockConnected, HostState::Error)
        | (HostState::VsockConnected, HostState::Stopped)
        | (HostState::Handshaking, HostState::Running)
        | (HostState::Handshaking, HostState::Error)
        | (HostState::Handshaking, HostState::Stopped)
        | (HostState::Running, HostState::ShuttingDown)
        | (HostState::Running, HostState::Error)
        | (HostState::Running, HostState::Stopped)
        | (HostState::ShuttingDown, HostState::Stopped)
        | (HostState::ShuttingDown, HostState::Error)
        | (HostState::Error, HostState::Stopped) => true,
        _ => false,
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum GuestMsgTag {
    Ready,
    BootReady,
    FileContent,
    ExecDone,
    Other,
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum HostMsgTag {
    BootConfig,
    SetEnv,
    FileWrite,
    BootConfigDone,
    Shutdown,
    Exec,
    Other,
}

pub fn validate_guest_msg(tag: GuestMsgTag, state: HostState) -> (allowed: bool)
    ensures
        !matches!(state, HostState::Running) ==> (
            allowed <==> (
                (matches!(state, HostState::VsockConnected) && matches!(tag, GuestMsgTag::Ready))
                || (matches!(state, HostState::Handshaking) && matches!(tag, GuestMsgTag::BootReady))
            )
        ),
{
    #[cfg(mutant_c07_guest_file_in_handshaking)]
    {
        // Mutant M2: allows FileContent before BootReady completes.
        if matches!(tag, GuestMsgTag::FileContent) && matches!(state, HostState::Handshaking) {
            return true;
        }
    }
    match (tag, state) {
        (GuestMsgTag::Ready, HostState::VsockConnected) => true,
        (GuestMsgTag::Ready, _) => false,
        (GuestMsgTag::BootReady, HostState::Handshaking) => true,
        (GuestMsgTag::BootReady, _) => false,
        (_, HostState::Running) => true,
        _ => false,
    }
}

pub fn validate_host_msg(tag: HostMsgTag, state: HostState) -> (allowed: bool)
    ensures
        !matches!(state, HostState::Running) ==> (
            allowed <==> (
                matches!(tag, HostMsgTag::Shutdown)
                || (matches!(state, HostState::Handshaking) && (
                    matches!(tag, HostMsgTag::BootConfig)
                    || matches!(tag, HostMsgTag::SetEnv)
                    || matches!(tag, HostMsgTag::FileWrite)
                    || matches!(tag, HostMsgTag::BootConfigDone)
                ))
            )
        ),
{
    match (tag, state) {
        (HostMsgTag::BootConfig, HostState::Handshaking) => true,
        (HostMsgTag::BootConfig, _) => false,
        (HostMsgTag::SetEnv, HostState::Handshaking) => true,
        (HostMsgTag::SetEnv, _) => false,
        (HostMsgTag::BootConfigDone, HostState::Handshaking) => true,
        (HostMsgTag::BootConfigDone, _) => false,
        (HostMsgTag::FileWrite, HostState::Handshaking) => true,
        (HostMsgTag::Shutdown, _) => true,
        (_, HostState::Running) => true,
        _ => false,
    }
}

/// Models bounded `exec_done` and `pending_responses` ring (`CAP = 4096`)
/// vs. `control_reader.rs:161-162` & `control_writer.rs:86-87` `.clear()` bug (`B5`).
pub const RING_CAP: usize = 4096;

pub struct BoundedRing {
    pub ids: Vec<u64>,
}

impl BoundedRing {
    pub open spec fn wf(&self) -> bool {
        self.ids.len() <= RING_CAP
    }

    pub open spec fn contains_spec(&self, id: u64) -> bool {
        exists|i: int| 0 <= i < self.ids.len() && self.ids@[i] == id
    }
}

/// Unfixed `.clear()` admission (`control_reader.rs:161-162`, `control_writer.rs:86-87`).
pub fn admit_unfixed_clear(mut ring: BoundedRing, id: u64) -> (out: BoundedRing)
    requires
        ring.wf(),
    ensures
        out.wf(),
        out.contains_spec(id),
        ring.ids.len() >= RING_CAP ==> out.ids.len() == 1,
{
    if ring.ids.len() >= RING_CAP {
        ring.ids.clear();
    }
    ring.ids.push(id);
    assert(ring.ids@[ring.ids.len() - 1] == id);
    ring
}

/// Repaired FIFO ring for `exec_done`: evicts ONLY the oldest entry (`idx 0`) at `RING_CAP`.
pub fn admit_exec_done_fifo(mut ring: BoundedRing, id: u64) -> (out: BoundedRing)
    requires
        ring.wf(),
    ensures
        out.wf(),
        out.contains_spec(id),
        ring.ids.len() < RING_CAP ==> (
            forall|k: int| 0 <= k < ring.ids.len() ==> out.contains_spec(ring.ids@[k])
        ),
        ring.ids.len() == RING_CAP ==> (
            forall|k: int| 1 <= k < ring.ids.len() ==> out.contains_spec(ring.ids@[k])
        ),
{
    let ghost orig = ring.ids@;
    let was_below = ring.ids.len() < RING_CAP;
    if !was_below {
        let mut next: Vec<u64> = Vec::new();
        let mut i: usize = 1;
        while i < ring.ids.len()
            invariant
                1 <= i <= ring.ids.len(),
                ring.ids@ == orig,
                next.len() == i - 1,
                forall|k: int| 0 <= k < next.len() ==> next@[k] == orig[k + 1],
            decreases ring.ids.len() - i,
        {
            next.push(ring.ids[i]);
            i += 1;
        }
        ring.ids = next;
    }
    ring.ids.push(id);
    proof {
        assert(ring.ids@[ring.ids.len() - 1] == id);
        if was_below {
            assert forall|k: int| 0 <= k < orig.len() implies ring.contains_spec(orig[k]) by {
                assert(ring.ids@[k] == orig[k]);
            };
        } else {
            assert forall|k: int| 1 <= k < orig.len() implies ring.contains_spec(orig[k]) by {
                assert(ring.ids@[k - 1] == orig[k]);
            };
        }
    }
    ring
}

/// Repaired `pending_responses` backpressure: NEVER drops any existing unacknowledged ID!
pub fn admit_pending_no_drop(mut ring: BoundedRing, id: u64) -> (res: (BoundedRing, bool))
    requires
        ring.wf(),
    ensures
        res.0.wf(),
        (forall|k: int| 0 <= k < ring.ids.len() ==> res.0.contains_spec(ring.ids@[k])),
        res.1 ==> res.0.contains_spec(id),
        ring.ids.len() < RING_CAP ==> res.1,
{
    let ghost orig = ring.ids@;
    #[cfg(mutant_c07_b5_keep_clear)]
    {
        // Mutant M3: retains Live Bug B5 `.clear()`, dropping all 4096 unacked entries.
        if ring.ids.len() >= RING_CAP {
            ring.ids.clear();
        }
        ring.ids.push(id);
        return (ring, true);
    }
    #[cfg(not(mutant_c07_b5_keep_clear))]
    {
        if ring.ids.len() >= RING_CAP {
            assert forall|k: int| 0 <= k < orig.len() implies ring.contains_spec(orig[k]) by {
                assert(ring.ids@[k] == orig[k]);
            };
            return (ring, false);
        }
        ring.ids.push(id);
        assert(ring.ids@[ring.ids.len() - 1] == id);
        assert forall|k: int| 0 <= k < orig.len() implies ring.contains_spec(orig[k]) by {
            assert(ring.ids@[k] == orig[k]);
        };
        (ring, true)
    }
}

/// Constructive Live Bug `B5` witness:
/// Starting with 4096 entries `0..4096` (including `id = 4095`), unfixed `.clear()` on
/// admitting `4096` drops `4095` completely (`!contains_spec(4095)`), causing lost acks in
/// `pending_responses` and duplicate execution on reconnect replay in `exec_done`;
/// repaired FIFO ring preserves `4095` (`contains_spec(4095)`).
pub fn theorem_b5_clear_drops_4095_vs_fifo_preserves() {
    let mut unfixed = BoundedRing { ids: Vec::new() };
    let mut fixed = BoundedRing { ids: Vec::new() };
    let mut i: u64 = 0;
    while i < 4096
        invariant
            i <= 4096,
            unfixed.ids.len() == i,
            fixed.ids.len() == i,
            forall|k: int| 0 <= k < i ==> unfixed.ids@[k] == k as u64,
            forall|k: int| 0 <= k < i ==> fixed.ids@[k] == k as u64,
        decreases 4096 - i,
    {
        unfixed.ids.push(i);
        fixed.ids.push(i);
        i += 1;
    }
    assert(unfixed.ids@[4095] == 4095u64);
    assert(fixed.ids@[4095] == 4095u64);

    let unfixed_after = admit_unfixed_clear(unfixed, 4096);
    assert(unfixed_after.ids.len() == 1);
    assert(unfixed_after.ids@[0] == 4096u64);
    assert(!unfixed_after.contains_spec(4095u64)); // B5 proved: 4095 wiped!

    let fixed_after = admit_exec_done_fifo(fixed, 4096);
    assert(fixed_after.contains_spec(4095u64)); // Repaired: 4095 survives!
    assert(fixed_after.contains_spec(4096u64));
}

fn main() {}

} // verus!
