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

#ifndef CAPSEM_LEAN_CABI_H
#define CAPSEM_LEAN_CABI_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Idempotent, thread-safe Lean 4 runtime + module initialization. */
void capsem_cabi_init(void);

/* Tier A: Unboxed O(1) zero-heap scalar kernels. */
uint8_t capsem_cabi_decision_rank(uint8_t kind);
uint8_t capsem_cabi_decision_merge(uint8_t self_kind, uint8_t req_kind);
uint8_t capsem_cabi_eval_merge_seq(uint8_t init_kind, const uint8_t* reqs, size_t len);
uint8_t capsem_cabi_requested_decision_for_rule(uint8_t rule_action);
uint8_t capsem_cabi_decision_stage_for_rule(uint8_t rule_action);
uint8_t capsem_cabi_requested_boundary_decision(
    uint8_t has_rule, uint8_t rule_action, uint8_t event_type_tag);
uint8_t capsem_cabi_apply_event_decision(uint8_t event_effective, uint8_t enf_action);
uint8_t capsem_cabi_ask_resolution_action(
    uint8_t enf_action, uint8_t ask_id_matches, uint8_t status);
uint8_t capsem_cabi_check_conjoin_complexity(
    uint64_t c1, uint64_t a1, uint64_t c2, uint64_t a2);
uint8_t capsem_cabi_check_disjoin_complexity(
    uint64_t c1, uint64_t a1, uint64_t c2, uint64_t a2);

/* Tier C: Auto-generated policy schema queries (113 fields, 21 events, 6 actions). */
uint32_t capsem_cabi_policy_field_count(void);
uint32_t capsem_cabi_event_type_count(void);
uint32_t capsem_cabi_rule_action_count(void);
uint64_t capsem_cabi_max_compiled_clauses(void);
uint64_t capsem_cabi_max_compiled_atoms(void);
uint8_t capsem_cabi_policy_field_is_validity(uint16_t tag);
uint8_t capsem_cabi_event_type_is_default_deny(uint8_t event_type_tag);
uint8_t capsem_cabi_is_known_cel_field(const char* field, size_t len);
uint16_t capsem_cabi_cel_field_tag(const char* field, size_t len);
uint8_t capsem_cabi_is_known_event_type(const char* ev, size_t len);

/*
 * Tier B: Compiled in-process differential oracles.
 * Writes UTF-8 response bytes (without NUL) into `out_buf` (capacity `out_cap`).
 * Returns written byte length (>= 0) on success, or -(required_len + 1) if
 * `out_cap` is smaller than the response length.
 */
int64_t capsem_cabi_oracle_rule_decision(
    const char* req, size_t req_len, char* out_buf, size_t out_cap);
int64_t capsem_cabi_oracle_cel(
    const char* req, size_t req_len, char* out_buf, size_t out_cap);
int64_t capsem_cabi_eval_cel_direct(
    const char* raw, size_t raw_len,
    const char* subj, size_t subj_len,
    char* out_buf, size_t out_cap);
int64_t capsem_cabi_eval_sigma_direct(
    const char* guard, size_t guard_len,
    const char* sel, size_t sel_len,
    const char* subj, size_t subj_len,
    char* out_buf, size_t out_cap);

#ifdef __cplusplus
}
#endif

#endif /* CAPSEM_LEAN_CABI_H */
