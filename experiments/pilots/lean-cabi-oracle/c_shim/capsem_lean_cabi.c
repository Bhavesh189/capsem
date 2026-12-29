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

#include "capsem_lean_cabi.h"

#include <lean/lean.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void lean_initialize_runtime_module(void);
extern lean_object* initialize_lean__cabi__oracle_LeanCabiOracle_Ffi(uint8_t builtin);

/* Tier A Lean @[export ...] declarations. */
extern uint8_t capsem_lean_decision_rank(uint8_t kind);
extern uint8_t capsem_lean_decision_merge(uint8_t self_kind, uint8_t req_kind);
extern uint8_t capsem_lean_requested_decision_for_rule(uint8_t rule_action);
extern uint8_t capsem_lean_decision_stage_for_rule(uint8_t rule_action);
extern uint8_t capsem_lean_requested_boundary_decision(
    uint8_t has_rule, uint8_t rule_action, uint8_t event_type_tag);
extern uint8_t capsem_lean_apply_event_decision(uint8_t event_effective, uint8_t enf_action);
extern uint8_t capsem_lean_ask_resolution_action(
    uint8_t enf_action, uint8_t ask_id_matches, uint8_t status);
extern uint8_t capsem_lean_check_conjoin_complexity(
    uint64_t c1, uint64_t a1, uint64_t c2, uint64_t a2);
extern uint8_t capsem_lean_check_disjoin_complexity(
    uint64_t c1, uint64_t a1, uint64_t c2, uint64_t a2);

/* Tier C Lean @[export ...] declarations. */
extern uint32_t capsem_lean_policy_field_count(uint8_t unused);
extern uint32_t capsem_lean_event_type_count(uint8_t unused);
extern uint32_t capsem_lean_rule_action_count(uint8_t unused);
extern uint64_t capsem_lean_max_compiled_clauses(uint8_t unused);
extern uint64_t capsem_lean_max_compiled_atoms(uint8_t unused);
extern uint8_t capsem_lean_policy_field_is_validity(uint16_t tag);
extern uint8_t capsem_lean_event_type_is_default_deny(uint8_t event_type_tag);
extern uint8_t capsem_lean_is_known_cel_field(lean_object* field);
extern uint16_t capsem_lean_cel_field_tag(lean_object* field);
extern uint8_t capsem_lean_is_known_event_type(lean_object* ev);

/* Tier B Lean @[export ...] declarations (owned String args & owned String return). */
extern lean_object* capsem_lean_oracle_rule_decision(lean_object* req);
extern lean_object* capsem_lean_oracle_cel(lean_object* req);
extern lean_object* capsem_lean_eval_cel_direct(lean_object* raw, lean_object* subj);
extern lean_object* capsem_lean_eval_sigma_direct(
    lean_object* guard, lean_object* sel, lean_object* subj);

static pthread_once_t g_init_once = PTHREAD_ONCE_INIT;

static void do_init(void) {
  lean_initialize_runtime_module();
  lean_object* res = initialize_lean__cabi__oracle_LeanCabiOracle_Ffi(1);
  if (!lean_io_result_is_ok(res)) {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    fprintf(stderr, "FATAL: failed to initialize LeanCabiOracle.Ffi runtime module\n");
    abort();
  }
  lean_dec_ref(res);
  lean_io_mark_end_initialization();
}

void capsem_cabi_init(void) {
  pthread_once(&g_init_once, do_init);
}

static int64_t copy_lean_string_and_dec(lean_object* s_obj, char* out_buf, size_t out_cap) {
  const char* cstr = lean_string_cstr(s_obj);
  size_t byte_len = lean_string_size(s_obj);
  /* Lean string size includes trailing NUL terminator. */
  if (byte_len > 0) {
    byte_len -= 1;
  }
  if (byte_len > out_cap) {
    lean_dec_ref(s_obj);
    return -((int64_t)byte_len + 1);
  }
  if (byte_len > 0 && out_buf != NULL) {
    memcpy(out_buf, cstr, byte_len);
  }
  lean_dec_ref(s_obj);
  return (int64_t)byte_len;
}

uint8_t capsem_cabi_decision_rank(uint8_t kind) {
  capsem_cabi_init();
  return capsem_lean_decision_rank(kind);
}

uint8_t capsem_cabi_decision_merge(uint8_t self_kind, uint8_t req_kind) {
  capsem_cabi_init();
  return capsem_lean_decision_merge(self_kind, req_kind);
}

uint8_t capsem_cabi_eval_merge_seq(uint8_t init_kind, const uint8_t* reqs, size_t len) {
  capsem_cabi_init();
  uint8_t cur = init_kind;
  for (size_t i = 0; i < len; ++i) {
    cur = capsem_lean_decision_merge(cur, reqs[i]);
  }
  return cur;
}

uint8_t capsem_cabi_requested_decision_for_rule(uint8_t rule_action) {
  capsem_cabi_init();
  return capsem_lean_requested_decision_for_rule(rule_action);
}

uint8_t capsem_cabi_decision_stage_for_rule(uint8_t rule_action) {
  capsem_cabi_init();
  return capsem_lean_decision_stage_for_rule(rule_action);
}

uint8_t capsem_cabi_requested_boundary_decision(
    uint8_t has_rule, uint8_t rule_action, uint8_t event_type_tag) {
  capsem_cabi_init();
  return capsem_lean_requested_boundary_decision(has_rule, rule_action, event_type_tag);
}

uint8_t capsem_cabi_apply_event_decision(uint8_t event_effective, uint8_t enf_action) {
  capsem_cabi_init();
  return capsem_lean_apply_event_decision(event_effective, enf_action);
}

uint8_t capsem_cabi_ask_resolution_action(
    uint8_t enf_action, uint8_t ask_id_matches, uint8_t status) {
  capsem_cabi_init();
  return capsem_lean_ask_resolution_action(enf_action, ask_id_matches, status);
}

uint8_t capsem_cabi_check_conjoin_complexity(
    uint64_t c1, uint64_t a1, uint64_t c2, uint64_t a2) {
  capsem_cabi_init();
  return capsem_lean_check_conjoin_complexity(c1, a1, c2, a2);
}

uint8_t capsem_cabi_check_disjoin_complexity(
    uint64_t c1, uint64_t a1, uint64_t c2, uint64_t a2) {
  capsem_cabi_init();
  return capsem_lean_check_disjoin_complexity(c1, a1, c2, a2);
}

uint32_t capsem_cabi_policy_field_count(void) {
  capsem_cabi_init();
  return capsem_lean_policy_field_count(0);
}

uint32_t capsem_cabi_event_type_count(void) {
  capsem_cabi_init();
  return capsem_lean_event_type_count(0);
}

uint32_t capsem_cabi_rule_action_count(void) {
  capsem_cabi_init();
  return capsem_lean_rule_action_count(0);
}

uint64_t capsem_cabi_max_compiled_clauses(void) {
  capsem_cabi_init();
  return capsem_lean_max_compiled_clauses(0);
}

uint64_t capsem_cabi_max_compiled_atoms(void) {
  capsem_cabi_init();
  return capsem_lean_max_compiled_atoms(0);
}

uint8_t capsem_cabi_policy_field_is_validity(uint16_t tag) {
  capsem_cabi_init();
  return capsem_lean_policy_field_is_validity(tag);
}

uint8_t capsem_cabi_event_type_is_default_deny(uint8_t event_type_tag) {
  capsem_cabi_init();
  return capsem_lean_event_type_is_default_deny(event_type_tag);
}

uint8_t capsem_cabi_is_known_cel_field(const char* field, size_t len) {
  capsem_cabi_init();
  lean_object* s = lean_mk_string_from_bytes(field ? field : "", len);
  return capsem_lean_is_known_cel_field(s);
}

uint16_t capsem_cabi_cel_field_tag(const char* field, size_t len) {
  capsem_cabi_init();
  lean_object* s = lean_mk_string_from_bytes(field ? field : "", len);
  return capsem_lean_cel_field_tag(s);
}

uint8_t capsem_cabi_is_known_event_type(const char* ev, size_t len) {
  capsem_cabi_init();
  lean_object* s = lean_mk_string_from_bytes(ev ? ev : "", len);
  return capsem_lean_is_known_event_type(s);
}

int64_t capsem_cabi_oracle_rule_decision(
    const char* req, size_t req_len, char* out_buf, size_t out_cap) {
  capsem_cabi_init();
  lean_object* s = lean_mk_string_from_bytes(req ? req : "", req_len);
  lean_object* res = capsem_lean_oracle_rule_decision(s);
  return copy_lean_string_and_dec(res, out_buf, out_cap);
}

int64_t capsem_cabi_oracle_cel(
    const char* req, size_t req_len, char* out_buf, size_t out_cap) {
  capsem_cabi_init();
  lean_object* s = lean_mk_string_from_bytes(req ? req : "", req_len);
  lean_object* res = capsem_lean_oracle_cel(s);
  return copy_lean_string_and_dec(res, out_buf, out_cap);
}

int64_t capsem_cabi_eval_cel_direct(
    const char* raw, size_t raw_len,
    const char* subj, size_t subj_len,
    char* out_buf, size_t out_cap) {
  capsem_cabi_init();
  lean_object* s_raw = lean_mk_string_from_bytes(raw ? raw : "", raw_len);
  lean_object* s_subj = lean_mk_string_from_bytes(subj ? subj : "", subj_len);
  lean_object* res = capsem_lean_eval_cel_direct(s_raw, s_subj);
  return copy_lean_string_and_dec(res, out_buf, out_cap);
}

int64_t capsem_cabi_eval_sigma_direct(
    const char* guard, size_t guard_len,
    const char* sel, size_t sel_len,
    const char* subj, size_t subj_len,
    char* out_buf, size_t out_cap) {
  capsem_cabi_init();
  lean_object* s_guard = lean_mk_string_from_bytes(guard ? guard : "", guard_len);
  lean_object* s_sel = lean_mk_string_from_bytes(sel ? sel : "", sel_len);
  lean_object* s_subj = lean_mk_string_from_bytes(subj ? subj : "", subj_len);
  lean_object* res = capsem_lean_eval_sigma_direct(s_guard, s_sel, s_subj);
  return copy_lean_string_and_dec(res, out_buf, out_cap);
}
