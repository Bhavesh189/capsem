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

// C-05 Delta Probe (beyond Track 3 DNS fuzz-lift): Complete DNS Egress Mediation,
// Redirect Cross-Family Filtering, Cache Coherence & Coalescer Ordering.
//
// Models `crates/capsem-core/src/net/dns/server.rs:374-591`,
// `crates/capsem-core/src/net/dns/cache.rs:107-267`,
// `crates/capsem-core/src/net/dns/coalesce.rs:29-131`, and
// `crates/capsem-core/src/net/parsers/dns_parser.rs:111-164`.

use vstd::prelude::*;

verus! {

#[derive(PartialEq, Eq, Structural, Copy, Clone)]
pub enum DecisionKind {
    Allowed,
    Denied,
    Redirected,
    Error,
}

#[derive(PartialEq, Eq, Structural, Copy, Clone)]
pub enum IpKind {
    V4,
    V6,
}

#[derive(PartialEq, Eq, Structural, Copy, Clone)]
pub enum AnswerRec {
    A,
    AAAA,
}

pub open spec fn rec_matches_query(qtype: u16, ip: IpKind) -> Option<AnswerRec> {
    if qtype == 1 && matches!(ip, IpKind::V4) {
        Some(AnswerRec::A)
    } else if qtype == 28 && matches!(ip, IpKind::V6) {
        Some(AnswerRec::AAAA)
    } else {
        None
    }
}

pub fn filter_redirect_record(qtype: u16, ip: IpKind) -> (out: Option<AnswerRec>)
    ensures
        (out == rec_matches_query(qtype, ip)),
        (qtype == 1 && out.is_some() ==> out == Some(AnswerRec::A)),
        (qtype == 28 && out.is_some() ==> out == Some(AnswerRec::AAAA)),
        (qtype != 1 && qtype != 28 ==> out.is_none()),
{
    #[cfg(mutant_c05_cross_family_redirect)]
    {
        // Mutant M1: fabricates A record for V4 even on AAAA (qtype == 28) query.
        match ip {
            IpKind::V4 => return Some(AnswerRec::A),
            IpKind::V6 => return Some(AnswerRec::AAAA),
        }
    }
    #[cfg(not(mutant_c05_cross_family_redirect))]
    {
        match (qtype, ip) {
            (1u16, IpKind::V4) => Some(AnswerRec::A),
            (28u16, IpKind::V6) => Some(AnswerRec::AAAA),
            _ => None,
        }
    }
}

pub fn build_redirect_answers(qtype: u16, answers: &Vec<IpKind>) -> (recs: Vec<AnswerRec>)
    ensures
        forall|i: int| 0 <= i < recs.len() ==> {
            (qtype == 1 ==> recs@[i] == AnswerRec::A)
            && (qtype == 28 ==> recs@[i] == AnswerRec::AAAA)
            && (qtype != 1 && qtype != 28 ==> false)
        },
        recs.len() <= answers.len(),
{
    let mut recs: Vec<AnswerRec> = Vec::new();
    let mut idx: usize = 0;
    while idx < answers.len()
        invariant
            idx <= answers.len(),
            recs.len() <= idx,
            forall|i: int| 0 <= i < recs.len() ==> {
                (qtype == 1 ==> recs@[i] == AnswerRec::A)
                && (qtype == 28 ==> recs@[i] == AnswerRec::AAAA)
                && (qtype != 1 && qtype != 28 ==> false)
            },
        decreases answers.len() - idx,
    {
        if let Some(r) = filter_redirect_record(qtype, answers[idx]) {
            recs.push(r);
        }
        idx += 1;
    }
    recs
}

#[derive(Copy, Clone)]
pub struct QueryPacket {
    pub id: u16,
    pub parsed_ok: bool,
    pub extra_questions: u16,
    pub header_flags_nonzero: bool, // query_bytes[2] & 0xF8 != 0 (opcode != 0 or QR == 1)
    pub qname_hash: u64,
    pub qtype: u16,
}

#[derive(Copy, Clone)]
pub struct CacheState {
    pub has_entry: bool,
    pub entry_qname_hash: u64,
    pub entry_qtype: u16,
    pub entry_expired: bool,
    pub entry_rcode: u16,
    pub entry_id: u16,
}

#[derive(Copy, Clone)]
pub struct HandlerOutcome {
    pub decision: DecisionKind,
    pub rcode: u16,
    pub resp_id: u16,
    pub used_cache: bool,
    pub called_upstream: bool,
    pub cache_inserted: bool,
}

pub open spec fn cache_hit_valid(c: CacheState, q: QueryPacket, has_redirect: bool) -> bool {
    c.has_entry
    && c.entry_qname_hash == q.qname_hash
    && c.entry_qtype == q.qtype
    && !c.entry_expired
    && !has_redirect
}

pub open spec fn cacheable_rcode(rcode: u16, has_soa: bool) -> bool {
    rcode == 0u16 || (rcode == 3u16 && has_soa)
}

pub fn should_cache_upstream_rcode(rcode: u16, has_soa: bool) -> (cacheable: bool)
    ensures
        cacheable ==> (rcode == 0u16 || rcode == 3u16),
        rcode == 2u16 ==> !cacheable, // SERVFAIL must NEVER be cached
{
    #[cfg(mutant_c05_cache_servfail)]
    {
        // Mutant M3: caches SERVFAIL (rcode == 2) across queries.
        return rcode == 0u16 || rcode == 2u16 || (rcode == 3u16 && has_soa);
    }
    #[cfg(not(mutant_c05_cache_servfail))]
    {
        rcode == 0u16 || (rcode == 3u16 && has_soa)
    }
}

/// Models `DnsHandler::handle_inner` (`server.rs:374-591`) and `DnsAnswerCache`
/// (`cache.rs:107-189`) under a policy snapshot (`security_allowed`, `has_redirect`).
pub fn handle_dns_query(
    q: QueryPacket,
    security_allowed: bool,
    is_private_or_bogus: bool,
    has_redirect: bool,
    cache: CacheState,
    upstream_ok: bool,
    upstream_rcode: u16,
    upstream_has_soa: bool,
) -> (out: HandlerOutcome)
    ensures
        // 1. Malformed, multi-question, or non-standard opcode/reflected QR queries
        //    always fail closed with FormErr before security, cache, or upstream.
        (!q.parsed_ok || q.extra_questions != 0 || q.header_flags_nonzero) ==> (
            matches!(out.decision, DecisionKind::Error)
            && out.rcode == 1u16
            && !out.used_cache
            && !out.called_upstream
            && !out.cache_inserted
        ),
        // 2. Complete DNS Egress Mediation: a security-blocked query NEVER
        //    reaches cache, redirect, or upstream UDP!
        (q.parsed_ok && q.extra_questions == 0 && !q.header_flags_nonzero && !security_allowed) ==> (
            matches!(out.decision, DecisionKind::Denied)
            && out.rcode == 3u16
            && !out.used_cache
            && !out.called_upstream
            && !out.cache_inserted
        ),
        // 3. Redirect precedence: redirect never fires upstream and never hits cache.
        (q.parsed_ok && q.extra_questions == 0 && !q.header_flags_nonzero
         && security_allowed && !is_private_or_bogus && has_redirect) ==> (
            matches!(out.decision, DecisionKind::Redirected)
            && !out.used_cache
            && !out.called_upstream
        ),
        // 4. Transaction ID preservation on any non-error/answered path.
        (q.parsed_ok && q.extra_questions == 0 && !q.header_flags_nonzero) ==> out.resp_id == q.id,
        // 5. SERVFAIL is never cached.
        (out.called_upstream && (!upstream_ok || upstream_rcode == 2u16)) ==> !out.cache_inserted,
{
    if !q.parsed_ok || q.extra_questions != 0 || q.header_flags_nonzero {
        return HandlerOutcome {
            decision: DecisionKind::Error,
            rcode: 1u16,
            resp_id: q.id,
            used_cache: false,
            called_upstream: false,
            cache_inserted: false,
        };
    }

    #[cfg(mutant_c05_cache_before_security)]
    {
        // Mutant M2: checks DnsAnswerCache BEFORE evaluate_security_boundary
        // (allows a newly blocked domain to serve a stale cached Allow!).
        if cache.has_entry
            && cache.entry_qname_hash == q.qname_hash
            && cache.entry_qtype == q.qtype
            && !cache.entry_expired
            && !has_redirect
        {
            return HandlerOutcome {
                decision: DecisionKind::Allowed,
                rcode: cache.entry_rcode,
                resp_id: q.id,
                used_cache: true,
                called_upstream: false,
                cache_inserted: false,
            };
        }
    }

    if !security_allowed {
        return HandlerOutcome {
            decision: DecisionKind::Denied,
            rcode: 3u16,
            resp_id: q.id,
            used_cache: false,
            called_upstream: false,
            cache_inserted: false,
        };
    }

    if is_private_or_bogus {
        return HandlerOutcome {
            decision: DecisionKind::Redirected,
            rcode: 0u16,
            resp_id: q.id,
            used_cache: false,
            called_upstream: false,
            cache_inserted: false,
        };
    }

    if has_redirect {
        return HandlerOutcome {
            decision: DecisionKind::Redirected,
            rcode: 0u16,
            resp_id: q.id,
            used_cache: false,
            called_upstream: false,
            cache_inserted: false,
        };
    }

    if cache.has_entry
        && cache.entry_qname_hash == q.qname_hash
        && cache.entry_qtype == q.qtype
        && !cache.entry_expired
        && !has_redirect
    {
        // Patch query.id into cached response bytes[0..2] (cache.rs:139).
        return HandlerOutcome {
            decision: DecisionKind::Allowed,
            rcode: cache.entry_rcode,
            resp_id: q.id,
            used_cache: true,
            called_upstream: false,
            cache_inserted: false,
        };
    }

    if upstream_ok {
        let inserted = should_cache_upstream_rcode(upstream_rcode, upstream_has_soa);
        HandlerOutcome {
            decision: DecisionKind::Allowed,
            rcode: upstream_rcode,
            resp_id: q.id,
            used_cache: false,
            called_upstream: true,
            cache_inserted: inserted,
        }
    } else {
        HandlerOutcome {
            decision: DecisionKind::Error,
            rcode: 2u16,
            resp_id: q.id,
            used_cache: false,
            called_upstream: true,
            cache_inserted: false,
        }
    }
}

/// Policy-tightening non-staleness theorem (`server.rs:426-528` + `cache.rs:114-121`):
/// Even if an earlier `Allowed` lookup populated `cache` with a positive answer,
/// once `security_allowed` flips to `false` (or `has_redirect` flips to `true`),
/// a subsequent query NEVER receives the stale cached `Allowed` answer.
pub fn theorem_policy_tightening_defeats_stale_cache(
    q: QueryPacket,
    cached_id: u16,
    cached_rcode: u16,
    tightened_to_block: bool,
)
    requires
        q.parsed_ok && q.extra_questions == 0 && !q.header_flags_nonzero,
    ensures
        true,
{
    let cache = CacheState {
        has_entry: true,
        entry_qname_hash: q.qname_hash,
        entry_qtype: q.qtype,
        entry_expired: false,
        entry_rcode: cached_rcode,
        entry_id: cached_id,
    };
    if tightened_to_block {
        let out = handle_dns_query(q, false, false, false, cache, false, 0, false);
        assert(matches!(out.decision, DecisionKind::Denied));
        assert(!out.used_cache);
        assert(!out.called_upstream);
    } else {
        let out = handle_dns_query(q, true, false, true, cache, false, 0, false);
        assert(matches!(out.decision, DecisionKind::Redirected));
        assert(!out.used_cache);
        assert(!out.called_upstream);
    }
}

fn main() {}

} // verus!
