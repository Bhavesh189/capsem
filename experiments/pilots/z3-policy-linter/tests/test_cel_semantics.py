# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Tests for exact Capsem 2-valued CEL semantics, escape decoding, DNF limits, and regex->SMT."""

from __future__ import annotations

import json
import unittest

from z3_policy_linter.cel import (
    MAX_COMPILED_ATOMS,
    MAX_COMPILED_CLAUSES,
    SECURITY_EVENT_CEL_FIELDS,
    CelParseError,
    compile_condition,
    regex_to_smt,
)
from z3_policy_linter.smt import (
    field_decls_3state,
    find_z3_binary,
    model_to_policy_event,
    parse_z3_model,
    run_z3_smt2,
)


class CelSemanticsTests(unittest.TestCase):
    def test_field_contract_has_113_fields(self) -> None:
        self.assertEqual(len(SECURITY_EVENT_CEL_FIELDS), 113)
        self.assertEqual(list(SECURITY_EVENT_CEL_FIELDS), sorted(SECURITY_EVENT_CEL_FIELDS))

    def test_two_valued_absent_and_present_semantics(self) -> None:
        present_post = {"http": {"method": "POST"}}
        absent = {"http": {}}
        present_null = {"http": {"method": None}}
        present_obj = {"http": {"method": {"nested": 1}}}

        matrix = [
            ("has(http.method)", True, False, True, True),
            ('http.method == "POST"', True, False, False, False),
            ('http.method == "GET"', False, False, False, False),
            ('http.method != "GET"', True, False, False, False),
            ('http.method != "POST"', False, False, False, False),
            ('http.method.contains("OS")', True, False, False, False),
            ('http.method.startsWith("PO")', True, False, False, False),
            ('http.method.endsWith("ST")', True, False, False, False),
            ('http.method.matches("^P.ST$")', True, False, False, False),
            ("http.method.contains_pii()", False, False, False, False),
        ]
        for cond_str, exp_post, exp_abs, exp_null, exp_obj in matrix:
            c = compile_condition(cond_str)
            self.assertEqual(c.evaluate_event(present_post), exp_post, cond_str)
            self.assertEqual(c.evaluate_event(absent), exp_abs, cond_str)
            self.assertEqual(c.evaluate_event(present_null), exp_null, cond_str)
            self.assertEqual(c.evaluate_event(present_obj), exp_obj, cond_str)

    def test_contains_pii_matches_email_and_ssn(self) -> None:
        c = compile_condition("file.export.content.contains_pii()")
        for good in ("mail me at person@example.com", "ssn 123-45-6789 on file", "@", "111-22-3333"):
            self.assertTrue(c.evaluate_event({"file": {"export": {"content": good}}}), good)
        for bad in ("nothing sensitive", "1234-56-7890", "12-34-5678", "123-45-678", ""):
            self.assertFalse(c.evaluate_event({"file": {"export": {"content": bad}}}), bad)
        self.assertFalse(c.evaluate_event({"file": {"export": {}}}))

    def test_string_escape_decoding_matches_condition_rs(self) -> None:
        self.assertTrue(compile_condition(r'http.path == "say \"hi\""').evaluate_event({"http": {"path": 'say "hi"'}}))
        self.assertTrue(compile_condition(r"http.path == 'it\'s'").evaluate_event({"http": {"path": "it's"}}))
        self.assertTrue(
            compile_condition(r'http.path == "C:\\Windows\\cmd.exe"').evaluate_event(
                {"http": {"path": r"C:\Windows\cmd.exe"}}
            )
        )
        self.assertTrue(compile_condition(r'http.path == "a\nb\t\r"').evaluate_event({"http": {"path": "a\nb\t\r"}}))
        self.assertTrue(compile_condition(r'http.path == "\u0041\x42"').evaluate_event({"http": {"path": "AB"}}))
        self.assertTrue(
            compile_condition(r'http.path == "\ud83d\ude00"').evaluate_event({"http": {"path": "\U0001F600"}})
        )
        # Unknown escapes like \q are kept verbatim as two chars
        self.assertTrue(compile_condition(r'http.path == "\q"').evaluate_event({"http": {"path": r"\q"}}))

    def test_dnf_expansion_and_complexity_ceiling(self) -> None:
        # 10 binary disjunctions => 2^10 = 1024 clauses, 10240 atoms -> allowed
        ok_cond = " && ".join(['(http.path == "a" || http.path == "b")'] * 10)
        compiled = compile_condition(ok_cond)
        self.assertEqual(len(compiled.clauses), MAX_COMPILED_CLAUSES)
        self.assertLessEqual(compiled.atom_count, MAX_COMPILED_ATOMS)

        # 11 binary disjunctions => 2^11 = 2048 clauses > 1024 -> rejected
        too_many = " && ".join(['(http.path == "a" || http.path == "b")'] * 11)
        with self.assertRaises(CelParseError):
            compile_condition(too_many)

    def test_rejects_unary_not_and_unknown_fields(self) -> None:
        for bad in (
            '!has(http.host)',
            '!(http.host == "a")',
            'unknown.field == "x"',
            'http.bogus == "x"',
            'http.host == "a" && ',
            '(http.host == "a"',
            'http.host == "unterminated',
        ):
            with self.assertRaises(CelParseError, msg=bad):
                compile_condition(bad)

    def test_z3_model_roundtrip_and_regex_parity(self) -> None:
        z3 = find_z3_binary()
        cond = compile_condition(
            'http.host.matches("(^|.*\\.)(openai\\.com|chatgpt\\.com)$") && http.method != "GET"'
        )
        smt2 = (
            "(set-logic QF_S)\n"
            + field_decls_3state(cond.fields)
            + f"\n(assert {cond.to_smt()})\n(check-sat)\n(get-model)\n"
        )
        res = run_z3_smt2(z3, smt2)
        self.assertEqual(res.status, "sat")
        event = model_to_policy_event(parse_z3_model(res.stdout), cond.fields)
        self.assertTrue(cond.evaluate_event(event), f"Z3 witness failed Python eval: {json.dumps(event)}")

    def test_z3_regex_boundary_and_quantifiers(self) -> None:
        z3 = find_z3_binary()
        # Verify exactness of anchored vs unanchored regex lowering via Z3 distinct check
        cond_a = compile_condition(r'http.host.matches("(^|.*\.)evil\.example$")')
        cond_b = compile_condition(r'http.host == "evil.example" || http.host.endsWith(".evil.example")')
        smt2 = (
            "(set-logic QF_S)\n"
            + field_decls_3state(["http.host"])
            + f"\n(assert (distinct {cond_a.to_smt()} {cond_b.to_smt()}))\n(check-sat)\n"
        )
        res = run_z3_smt2(z3, smt2)
        self.assertEqual(res.status, "unsat")

        # Verify contains_pii() SMT matches SSN word-boundary witness
        pii = compile_condition("file.read.content.contains_pii()")
        smt_pii = (
            "(set-logic QF_S)\n"
            + field_decls_3state(["file.read.content"])
            + f"\n(assert {pii.to_smt()})\n"
            + '(assert (not (str.contains v_file_read_content "@")))\n'
            + "(check-sat)\n(get-model)\n"
        )
        res_pii = run_z3_smt2(z3, smt_pii)
        self.assertEqual(res_pii.status, "sat")
        ev_pii = model_to_policy_event(parse_z3_model(res_pii.stdout), ["file.read.content"])
        self.assertTrue(pii.evaluate_event(ev_pii), f"Z3 SSN witness failed Python eval: {ev_pii}")

        # Verify regex compiler raises on unsupported lookaround
        with self.assertRaises(Exception):
            regex_to_smt("(?=abc)def")


if __name__ == "__main__":
    unittest.main()
