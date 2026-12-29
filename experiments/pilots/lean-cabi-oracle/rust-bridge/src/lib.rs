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

//! Safe Rust `extern "C"` FFI bindings to the compiled Lean 4 C-ABI
//! verification kernel (Tier A), differential oracle (Tier B), and
//! auto-generated Capsem policy schema (Tier C).
//!
//! This crate is strictly test-only: production `capsem` crates take zero
//! Lean or FFI dependencies.

use std::ffi::c_char;

mod sys {
    use super::c_char;

    extern "C" {
        pub fn capsem_cabi_init();

        // Tier A: Unboxed O(1) zero-heap scalar kernels.
        pub fn capsem_cabi_decision_rank(kind: u8) -> u8;
        pub fn capsem_cabi_decision_merge(self_kind: u8, req_kind: u8) -> u8;
        pub fn capsem_cabi_eval_merge_seq(init_kind: u8, reqs: *const u8, len: usize) -> u8;
        pub fn capsem_cabi_requested_decision_for_rule(rule_action: u8) -> u8;
        pub fn capsem_cabi_decision_stage_for_rule(rule_action: u8) -> u8;
        pub fn capsem_cabi_requested_boundary_decision(
            has_rule: u8,
            rule_action: u8,
            event_type_tag: u8,
        ) -> u8;
        pub fn capsem_cabi_apply_event_decision(event_effective: u8, enf_action: u8) -> u8;
        pub fn capsem_cabi_ask_resolution_action(
            enf_action: u8,
            ask_id_matches: u8,
            status: u8,
        ) -> u8;
        pub fn capsem_cabi_check_conjoin_complexity(c1: u64, a1: u64, c2: u64, a2: u64) -> u8;
        pub fn capsem_cabi_check_disjoin_complexity(c1: u64, a1: u64, c2: u64, a2: u64) -> u8;

        // Tier C: Auto-generated policy schema queries.
        pub fn capsem_cabi_policy_field_count() -> u32;
        pub fn capsem_cabi_event_type_count() -> u32;
        pub fn capsem_cabi_rule_action_count() -> u32;
        pub fn capsem_cabi_max_compiled_clauses() -> u64;
        pub fn capsem_cabi_max_compiled_atoms() -> u64;
        pub fn capsem_cabi_policy_field_is_validity(tag: u16) -> u8;
        pub fn capsem_cabi_event_type_is_default_deny(event_type_tag: u8) -> u8;
        pub fn capsem_cabi_is_known_cel_field(field: *const c_char, len: usize) -> u8;
        pub fn capsem_cabi_cel_field_tag(field: *const c_char, len: usize) -> u16;
        pub fn capsem_cabi_is_known_event_type(ev: *const c_char, len: usize) -> u8;

        // Tier B: Compiled in-process differential oracles.
        pub fn capsem_cabi_oracle_rule_decision(
            req: *const c_char,
            req_len: usize,
            out_buf: *mut c_char,
            out_cap: usize,
        ) -> i64;
        pub fn capsem_cabi_oracle_cel(
            req: *const c_char,
            req_len: usize,
            out_buf: *mut c_char,
            out_cap: usize,
        ) -> i64;
        pub fn capsem_cabi_eval_cel_direct(
            raw: *const c_char,
            raw_len: usize,
            subj: *const c_char,
            subj_len: usize,
            out_buf: *mut c_char,
            out_cap: usize,
        ) -> i64;
        pub fn capsem_cabi_eval_sigma_direct(
            guard: *const c_char,
            guard_len: usize,
            sel: *const c_char,
            sel_len: usize,
            subj: *const c_char,
            subj_len: usize,
            out_buf: *mut c_char,
            out_cap: usize,
        ) -> i64;
    }
}

pub fn init() {
    unsafe { sys::capsem_cabi_init() };
}

// --- Tier A: Unboxed Scalar Kernels ---

pub fn decision_rank(kind: u8) -> u8 {
    unsafe { sys::capsem_cabi_decision_rank(kind) }
}

pub fn decision_merge(self_kind: u8, req_kind: u8) -> u8 {
    unsafe { sys::capsem_cabi_decision_merge(self_kind, req_kind) }
}

pub fn eval_merge_seq(init_kind: u8, reqs: &[u8]) -> u8 {
    unsafe { sys::capsem_cabi_eval_merge_seq(init_kind, reqs.as_ptr(), reqs.len()) }
}

pub fn requested_decision_for_rule(rule_action: u8) -> u8 {
    unsafe { sys::capsem_cabi_requested_decision_for_rule(rule_action) }
}

pub fn decision_stage_for_rule(rule_action: u8) -> u8 {
    unsafe { sys::capsem_cabi_decision_stage_for_rule(rule_action) }
}

pub fn requested_boundary_decision(has_rule: bool, rule_action: u8, event_type_tag: u8) -> u8 {
    unsafe {
        sys::capsem_cabi_requested_boundary_decision(
            u8::from(has_rule),
            rule_action,
            event_type_tag,
        )
    }
}

pub fn apply_event_decision(event_effective: u8, enf_action: u8) -> u8 {
    unsafe { sys::capsem_cabi_apply_event_decision(event_effective, enf_action) }
}

pub fn ask_resolution_action(enf_action: u8, ask_id_matches: bool, status: u8) -> Option<u8> {
    let raw = unsafe {
        sys::capsem_cabi_ask_resolution_action(enf_action, u8::from(ask_id_matches), status)
    };
    if raw == 255 {
        None
    } else {
        Some(raw)
    }
}

pub fn check_conjoin_complexity(c1: u64, a1: u64, c2: u64, a2: u64) -> bool {
    unsafe { sys::capsem_cabi_check_conjoin_complexity(c1, a1, c2, a2) != 0 }
}

pub fn check_disjoin_complexity(c1: u64, a1: u64, c2: u64, a2: u64) -> bool {
    unsafe { sys::capsem_cabi_check_disjoin_complexity(c1, a1, c2, a2) != 0 }
}

// --- Tier C: Auto-Generated Policy Schema ---

pub fn policy_field_count() -> u32 {
    unsafe { sys::capsem_cabi_policy_field_count() }
}

pub fn event_type_count() -> u32 {
    unsafe { sys::capsem_cabi_event_type_count() }
}

pub fn rule_action_count() -> u32 {
    unsafe { sys::capsem_cabi_rule_action_count() }
}

pub fn max_compiled_clauses() -> u64 {
    unsafe { sys::capsem_cabi_max_compiled_clauses() }
}

pub fn max_compiled_atoms() -> u64 {
    unsafe { sys::capsem_cabi_max_compiled_atoms() }
}

pub fn policy_field_is_validity(tag: u16) -> Option<bool> {
    match unsafe { sys::capsem_cabi_policy_field_is_validity(tag) } {
        0 => Some(false),
        1 => Some(true),
        _ => None,
    }
}

pub fn event_type_is_default_deny(event_type_tag: u8) -> Option<bool> {
    match unsafe { sys::capsem_cabi_event_type_is_default_deny(event_type_tag) } {
        0 => Some(false),
        1 => Some(true),
        _ => None,
    }
}

pub fn is_known_cel_field(field: &str) -> bool {
    unsafe {
        sys::capsem_cabi_is_known_cel_field(field.as_ptr() as *const c_char, field.len()) != 0
    }
}

pub fn cel_field_tag(field: &str) -> Option<u16> {
    let raw = unsafe {
        sys::capsem_cabi_cel_field_tag(field.as_ptr() as *const c_char, field.len())
    };
    if raw == u16::MAX {
        None
    } else {
        Some(raw)
    }
}

pub fn is_known_event_type(ev: &str) -> bool {
    unsafe { sys::capsem_cabi_is_known_event_type(ev.as_ptr() as *const c_char, ev.len()) != 0 }
}

// --- Tier B: Compiled In-Process Differential Oracles ---

fn call_string_oracle<F>(mut f: F) -> String
where
    F: FnMut(*mut c_char, usize) -> i64,
{
    let mut stack_buf = [0u8; 4096];
    let n = f(stack_buf.as_mut_ptr() as *mut c_char, stack_buf.len());
    if n >= 0 {
        return String::from_utf8(stack_buf[..n as usize].to_vec())
            .expect("Lean oracle returned non-UTF-8 bytes");
    }
    let needed = (-n - 1) as usize;
    let mut heap_buf = vec![0u8; needed];
    let n2 = f(heap_buf.as_mut_ptr() as *mut c_char, heap_buf.len());
    assert!(n2 >= 0, "Lean oracle retry failed: {n2}");
    heap_buf.truncate(n2 as usize);
    String::from_utf8(heap_buf).expect("Lean oracle returned non-UTF-8 bytes")
}

pub fn oracle_rule_decision(req: &str) -> String {
    call_string_oracle(|out, cap| unsafe {
        sys::capsem_cabi_oracle_rule_decision(req.as_ptr() as *const c_char, req.len(), out, cap)
    })
}

pub fn oracle_cel(req: &str) -> String {
    call_string_oracle(|out, cap| unsafe {
        sys::capsem_cabi_oracle_cel(req.as_ptr() as *const c_char, req.len(), out, cap)
    })
}

pub fn eval_cel_direct(raw: &str, subj: &str) -> String {
    call_string_oracle(|out, cap| unsafe {
        sys::capsem_cabi_eval_cel_direct(
            raw.as_ptr() as *const c_char,
            raw.len(),
            subj.as_ptr() as *const c_char,
            subj.len(),
            out,
            cap,
        )
    })
}

pub fn eval_sigma_direct(guard: &str, sel: &str, subj: &str) -> String {
    call_string_oracle(|out, cap| unsafe {
        sys::capsem_cabi_eval_sigma_direct(
            guard.as_ptr() as *const c_char,
            guard.len(),
            sel.as_ptr() as *const c_char,
            sel.len(),
            subj.as_ptr() as *const c_char,
            subj.len(),
            out,
            cap,
        )
    })
}
