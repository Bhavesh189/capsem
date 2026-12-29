#!/usr/bin/env python3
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

"""Unit and negative security tests for shared `scripts/audit_tcb.py` and pilot wrappers."""

from __future__ import annotations

import io
import os
import pathlib
import re
import stat
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
PILOTS_DIR = REPO_ROOT / "pilots"
PROBES_DIR = REPO_ROOT / "probes"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import audit_tcb  # noqa: E402


def _make_pilot(
    tmp: pathlib.Path,
    verus_files: dict[str, str],
    kani_src: str | None = "pub fn clean() {}\n",
    verus_dir: str = "verus",
    manifest_rel: str | None = None,
    manifest_text: str | None = None,
    extra_kani_files: dict[str, str] | None = None,
) -> pathlib.Path:
    vdir = tmp / verus_dir
    vdir.mkdir(parents=True, exist_ok=True)
    for rel, content in verus_files.items():
        path = vdir / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
    if kani_src is not None:
        kani_path = tmp / "kani-harnesses" / "src" / "lib.rs"
        kani_path.parent.mkdir(parents=True, exist_ok=True)
        kani_path.write_text(kani_src, encoding="utf-8")
    if extra_kani_files:
        for rel, content in extra_kani_files.items():
            path = tmp / "kani-harnesses" / "src" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
    if manifest_rel is not None and manifest_text is not None:
        mpath = tmp / manifest_rel
        mpath.parent.mkdir(parents=True, exist_ok=True)
        mpath.write_text(manifest_text, encoding="utf-8")
    return tmp


class StripRustCommentsTests(unittest.TestCase):
    def test_preserves_code_after_slashes_in_string_literals(self) -> None:
        cases = [
            'let _ = "///session.db"; unsafe {}',
            'let _ = b"///session.db"; unsafe {}',
            'let _ = c"///session.db"; unsafe {}',
            'let _ = r"//"; unsafe {}',
            'let _ = r#"//"#; unsafe {}',
            'let _ = br#"///session.db"#; unsafe {}',
            'let _ = cr##"/* not comment */ //"##; unsafe {}',
            r'let _ = "escaped \" // still string"; unsafe {}',
            r'let _ = "trailing backslash \\"; unsafe {}',
        ]
        for src in cases:
            with self.subTest(src=src):
                stripped = audit_tcb.strip_rust_comments(src)
                self.assertIn("unsafe", stripped)

    def test_strips_line_and_nested_block_comments_preserving_newlines(self) -> None:
        src = (
            "// unsafe assume(false)\n"
            "/// external_body\n"
            "//! admit()\n"
            "/* outer /* inner unsafe */ still comment assume(false) */\n"
            "fn ok() {}\n"
        )
        stripped = audit_tcb.strip_rust_comments(src)
        self.assertEqual(stripped.count("\n"), src.count("\n"))
        for token in ("unsafe", "assume", "external_body", "admit"):
            self.assertNotIn(token, stripped)
        self.assertIn("fn ok() {}", stripped)

    def test_block_comment_separates_tokens(self) -> None:
        stripped = audit_tcb.strip_rust_comments("un/* comment */safe")
        self.assertIsNone(audit_tcb.UNSAFE_RE.search(stripped))

    def test_multiline_block_comment_preserves_line_numbers(self) -> None:
        src = "fn a() {}\n/* line 2\nline 3\n*/ unsafe {}\n"
        stripped = audit_tcb.strip_rust_comments(src)
        lines = stripped.split("\n")
        self.assertIn("unsafe", lines[3])
        self.assertNotIn("unsafe", lines[0])

    def test_lifetimes_and_char_literals(self) -> None:
        src = (
            "fn foo<'a, 'b: 'a>(x: &'a [u8], _: &'static str, _: &'_ u8) -> &'a [u8] {\n"
            "    'outer: loop { break 'outer; }\n"
            "    let _ = ('a', '\\'', '\\\\', '\"', '\\x7f', '\\u{22}', b'/', b'\\'', b'\"');\n"
            "    let _ = \"///session.db\"; unsafe {}\n"
            "    x\n"
            "}\n"
        )
        stripped = audit_tcb.strip_rust_comments(src)
        lines = stripped.split("\n")
        self.assertIn("unsafe", lines[3])

    def test_raw_identifier_does_not_open_raw_string(self) -> None:
        src = 'let r#match = "///"; unsafe {}\n'
        stripped = audit_tcb.strip_rust_comments(src)
        self.assertIn("unsafe", stripped)

    def test_comments_containing_quotes_do_not_desync_lexer(self) -> None:
        src = (
            '// don\'t open "string\n'
            '/* " /* \' */ still comment */\n'
            'unsafe {}\n'
        )
        stripped = audit_tcb.strip_rust_comments(src)
        self.assertIn("unsafe", stripped.split("\n")[2])

    def test_unterminated_constructs_fail_closed(self) -> None:
        malformed = [
            'let _ = "unterminated',
            'let _ = "unterminated\\',
            'let _ = b"unterminated',
            'let _ = r#"unterminated"',
            '/* unterminated block comment',
            '/* outer /* inner */ missing outer close',
            "let _ = '\\n",
            "let _ = '\\'; unsafe {} // '",
            "let _ = b'\\u{41}'",
            "let _ = b'a",
            "let _ = '\"",
        ]
        for src in malformed:
            with self.subTest(src=src):
                with self.assertRaises(audit_tcb.RustLexError):
                    audit_tcb.strip_rust_comments(src)


class AuditPilotTests(unittest.TestCase):
    def _run_main(
        self,
        root: pathlib.Path,
        pilot: str = "capsem-ledger",
    ) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            rc = audit_tcb.main(["--pilot", pilot, str(root)])
        return rc, out.getvalue(), err.getvalue()

    def test_verus_forbidden_tokens_after_strings_and_block_comments_fail(self) -> None:
        payloads = [
            ('let _ = "///session.db"; unsafe { }', "unsafe"),
            ('let _ = b"///session.db"; assume(false);', "assume("),
            ('let _ = r#"//"#; admit();', "admit("),
            ('let _ = br#"//"#; #[verifier::external_body]', "external_body"),
            ('/* ok */ #[verifier::external_fn_specification]', "external_fn_specification"),
            ('/* /* nested */ */ #[verifier::external]', "verifier::external"),
            ('let _ = "///"; todo!()', "todo!/unimplemented!"),
            ('let _ = r"//"; unimplemented!()', "todo!/unimplemented!"),
            ('let _ = "/*"; unsafe {} // */', "unsafe"),
        ]
        for line, expected_label in payloads:
            with self.subTest(line=line):
                with tempfile.TemporaryDirectory() as td:
                    root = _make_pilot(
                        pathlib.Path(td),
                        {"main.rs": f"fn bypass() {{\n    {line}\n}}\n"},
                    )
                    rc, stdout, stderr = self._run_main(root)
                    self.assertEqual(rc, 1)
                    self.assertEqual(stdout, "")
                    self.assertIn(f"verus/main.rs:2: forbidden `{expected_label}`", stderr)

    def test_kani_forbidden_tokens_after_strings_and_comments_fail(self) -> None:
        payloads = [
            ('let _ = b"///session.db"; kani::assume(false);', "unexpected kani::assume"),
            ('let _ = "///"; unsafe {}', "forbidden `unsafe`"),
            ('let _ = r#"//"#; todo!()', "forbidden `todo!/unimplemented!`"),
            ('/* ok */ kani::assume(false);', "unexpected kani::assume"),
            ('kani::assume(len <= 16); kani::assume(false);', "unexpected kani::assume"),
            ('kani /* split */ :: assume(false);', "unexpected kani::assume"),
            ('use kani::assume; assume(false);', "unexpected kani::assume"),
        ]
        for line, expected_msg in payloads:
            with self.subTest(line=line):
                with tempfile.TemporaryDirectory() as td:
                    root = _make_pilot(
                        pathlib.Path(td),
                        {"main.rs": "fn main() {}\n"},
                        kani_src=f"fn harness() {{\n    {line}\n}}\n",
                    )
                    rc, stdout, stderr = self._run_main(root)
                    self.assertEqual(rc, 1)
                    self.assertEqual(stdout, "")
                    self.assertIn(f"kani-harnesses/src/lib.rs:2: {expected_msg}", stderr)

    def test_kani_sibling_rs_file_is_scanned_and_caught(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _make_pilot(
                pathlib.Path(td),
                {"main.rs": "fn main() {}\n"},
                kani_src="pub fn clean() {}\n",
                extra_kani_files={"sneak.rs": "pub fn bad() { kani::assume(false); }\n"},
            )
            rc, stdout, stderr = self._run_main(root)
            self.assertEqual(rc, 1)
            self.assertEqual(stdout, "")
            self.assertIn("kani-harnesses/src/sneak.rs:1: unexpected kani::assume", stderr)

    def test_forbidden_tokens_inside_comments_pass(self) -> None:
        verus_src = (
            "// unsafe assume(false) admit() external_body todo!() unimplemented!()\n"
            "/* outer\n"
            "   /* inner unsafe assume(false) external_fn_specification */\n"
            "   verifier::external\n"
            "*/\n"
            "fn foo<'a>(x: &'a [u8]) -> &'a [u8] {\n"
            "    let _ = b\"///session.db\";\n"
            "    x\n"
            "}\n"
        )
        kani_src = (
            "// unsafe kani::assume(false) todo!()\n"
            "/* /* nested */ kani::assume(false); unsafe {} */\n"
            "fn h(len: usize) {\n"
            "    kani::assume(len <= 16); // bounded domain\n"
            "    kani::assume(len <= 16); /* also bounded */\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = _make_pilot(pathlib.Path(td), {"main.rs": verus_src}, kani_src=kani_src)
            rc, stdout, stderr = self._run_main(root)
            self.assertEqual(rc, 0, stderr)
            self.assertEqual(stderr, "")
            self.assertIn("2 audited bounded-domain kani::assume calls", stdout)
            self.assertIn("OK: 0-LoC Verus TCB", stdout)

    def test_unterminated_string_and_block_comment_fail_closed(self) -> None:
        for name, verus_src, kani_src, expected in [
            ("verus-string", 'let _ = "oops\n', "fn ok() {}\n", "unterminated string literal"),
            ("verus-block", "/* /* inner */\n", "fn ok() {}\n", "unterminated block comment"),
            ("kani-raw", "fn main() {}\n", 'let _ = r#"oops"\n', "unterminated raw string literal"),
        ]:
            with self.subTest(name=name):
                with tempfile.TemporaryDirectory() as td:
                    root = _make_pilot(pathlib.Path(td), {"main.rs": verus_src}, kani_src=kani_src)
                    rc, stdout, stderr = self._run_main(root)
                    self.assertEqual(rc, 1)
                    self.assertEqual(stdout, "")
                    self.assertIn(expected, stderr)

    def test_unexpected_verus_rs_file_is_scanned_and_caught(self) -> None:
        for extra_rel in ("unexpected_module.rs", "nested/hidden_tcb.rs"):
            with self.subTest(extra_rel=extra_rel):
                with tempfile.TemporaryDirectory() as td:
                    root = _make_pilot(
                        pathlib.Path(td),
                        {
                            "main.rs": "fn main() {}\n",
                            extra_rel: "pub fn sneak() { unsafe {} }\n",
                        },
                    )
                    rc, _, stderr = self._run_main(root)
                    self.assertEqual(rc, 1)
                    self.assertIn(f"verus/{extra_rel}:1: forbidden `unsafe`", stderr)

    def test_empty_or_missing_verus_dir_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _make_pilot(pathlib.Path(td), {})
            rc, _, stderr = self._run_main(root)
            self.assertEqual(rc, 1)
            self.assertIn("missing Verus .rs modules", stderr)

        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            kani_path = root / "kani-harnesses" / "src" / "lib.rs"
            kani_path.parent.mkdir(parents=True, exist_ok=True)
            kani_path.write_text("fn ok() {}\n", encoding="utf-8")
            rc, _, stderr = self._run_main(root)
            self.assertEqual(rc, 1)
            self.assertIn("missing Verus .rs modules", stderr)

    def test_lifetimes_do_not_confuse_char_literal_parsing(self) -> None:
        clean_src = (
            "pub fn parse<'a, 'b: 'a>(input: &'a [u8], _tag: &'b str) -> &'a [u8] {\n"
            "    let _ = b'/';\n"
            "    input\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = _make_pilot(pathlib.Path(td), {"lifetimes.rs": clean_src})
            rc, _, stderr = self._run_main(root)
            self.assertEqual(rc, 0, stderr)

        bypass_src = (
            "pub fn parse<'a>(input: &'a [u8]) -> &'a [u8] {\n"
            "    let _ = \"///session.db\"; unsafe { core::hint::unreachable_unchecked() }\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = _make_pilot(pathlib.Path(td), {"lifetimes.rs": bypass_src})
            rc, _, stderr = self._run_main(root)
            self.assertEqual(rc, 1)
            self.assertIn("verus/lifetimes.rs:2: forbidden `unsafe`", stderr)

    def test_tcb_pilot_enforces_loc_limit_and_lexed_hygiene(self) -> None:
        base_files = {
            "crypto_tcb.rs": "#[verifier::external_body]\npub fn ok() { unimplemented!() }\n",
            "main.rs": "fn main() {}\n",
            "spec.rs": "fn spec() {}\n",
            "grant_authority.rs": "fn g() {}\n",
            "security_admission.rs": "fn s() {}\n",
            "broker_injection.rs": "fn b() {}\n",
            "query_redaction_b3.rs": "fn q() {}\n",
        }
        with tempfile.TemporaryDirectory() as td:
            root = _make_pilot(pathlib.Path(td), base_files, kani_src=None)
            rc, stdout, stderr = self._run_main(root, pilot="credential-broker-grants")
            self.assertEqual(rc, 0, stderr)
            self.assertIn("verus/crypto_tcb.rs = 2 LoC (<= 80 limit), 1 audited #[verifier::external_body]", stdout)

        # Exceeding 80 LoC fails closed.
        with tempfile.TemporaryDirectory() as td:
            over = dict(base_files)
            over["crypto_tcb.rs"] = "\n".join(f"// line {i}" for i in range(81)) + "\n"
            root = _make_pilot(pathlib.Path(td), over, kani_src=None)
            rc, _, stderr = self._run_main(root, pilot="credential-broker-grants")
            self.assertEqual(rc, 1)
            self.assertIn("limit <= 80 LoC", stderr)

        # String-literal bypass hiding assume() or unsafe in TCB file fails closed.
        for payload, expected in [
            ('let _ = "///"; assume(false);', "forbidden `assume(`"),
            ('let _ = "///"; unsafe {}', "forbidden `unsafe`"),
        ]:
            with self.subTest(payload=payload):
                with tempfile.TemporaryDirectory() as td:
                    bad = dict(base_files)
                    bad["crypto_tcb.rs"] = f"pub fn t() {{\n    {payload}\n}}\n"
                    root = _make_pilot(pathlib.Path(td), bad, kani_src=None)
                    rc, _, stderr = self._run_main(root, pilot="credential-broker-grants")
                    self.assertEqual(rc, 1)
                    self.assertIn(f"verus/crypto_tcb.rs:2: {expected}", stderr)

        # Missing required untrusted module fails closed.
        with tempfile.TemporaryDirectory() as td:
            missing = dict(base_files)
            del missing["broker_injection.rs"]
            root = _make_pilot(pathlib.Path(td), missing, kani_src=None)
            rc, _, stderr = self._run_main(root, pilot="credential-broker-grants")
            self.assertEqual(rc, 1)
            self.assertIn("missing expected Verus module: verus/broker_injection.rs", stderr)

    def test_zero_dep_manifest_pilot_checks_dependencies_and_lexing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = _make_pilot(
                pathlib.Path(td),
                {"lib.rs": 'pub fn ok() { let _ = "///"; }\n'},
                kani_src="fn h(matched_rule_count: usize) {\n    kani::assume(matched_rule_count <= 8);\n}\n",
                verus_dir="crates/rule-emission-contracts/src",
                manifest_rel="crates/rule-emission-contracts/Cargo.toml",
                manifest_text='[package]\nname = "rule-emission-contracts"\n[dependencies]\n',
            )
            rc, stdout, stderr = self._run_main(root, pilot="rule-emission-functional-core")
            self.assertEqual(rc, 0, stderr)
            self.assertIn("0-LoC Verus TCB & 0 Cargo deps", stdout)
            self.assertIn("1 audited bounded-domain kani::assume calls", stdout)

        with tempfile.TemporaryDirectory() as td:
            root = _make_pilot(
                pathlib.Path(td),
                {"lib.rs": 'pub fn bad() { let _ = "///"; unsafe {} }\n'},
                kani_src="pub fn clean() {}\n",
                verus_dir="crates/rule-emission-contracts/src",
                manifest_rel="crates/rule-emission-contracts/Cargo.toml",
                manifest_text='[package]\nname = "rule-emission-contracts"\n[dependencies]\nserde = "1"\n',
            )
            rc, _, stderr = self._run_main(root, pilot="rule-emission-functional-core")
            self.assertEqual(rc, 1)
            self.assertIn("expected empty [dependencies]", stderr)
            self.assertIn("crates/rule-emission-contracts/src/lib.rs:1: forbidden `unsafe`", stderr)

    def test_verus_kani_shootout_probe_bypass_payloads_and_tcb_audit(self) -> None:
        def write_probe(tmp: pathlib.Path, files: dict[str, str]) -> pathlib.Path:
            for rel, content in files.items():
                path = tmp / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content, encoding="utf-8")
            return tmp

        clean_files = {
            "verus-contained/syscall_tcb.rs": (
                "#[verifier::external_body]\n"
                "pub fn sys_openat() { unimplemented!() }\n"
                "#[verifier::external_body]\n"
                "pub fn sys_fstat_is_regular() { unimplemented!() }\n"
            ),
            "verus-contained/contained_proof.rs": (
                "// unsafe assume(false) verifier::external\n"
                'pub fn ok() { let _ = "///"; }\n'
            ),
            "credential-broker/verus-probe/credential_broker_verus.rs": (
                "pub fn ok() {}\n"
            ),
        }

        # Positive case: clean probe passes with exact LoC and external_body count.
        with tempfile.TemporaryDirectory() as td:
            root = write_probe(pathlib.Path(td), clean_files)
            rc, stdout, stderr = self._run_main(root, pilot="verus-kani-shootout")
            self.assertEqual(rc, 0, stderr)
            self.assertEqual(stderr, "")
            self.assertIn(
                "OK: verus-contained/syscall_tcb.rs = 4 LoC (<= 80 limit), "
                "2 audited #[verifier::external_body] contracts",
                stdout,
            )
            self.assertIn("across 3 LoC", stdout)

        # Combined 3-payload bypass fixture fails closed on all 3 files.
        with tempfile.TemporaryDirectory() as td:
            combined = {
                "verus-contained/contained_proof.rs": (
                    'fn bypass() { let _ = "///"; unsafe {} assume(false); '
                    "#[verifier::external_body] }\n"
                ),
                "credential-broker/verus-probe/credential_broker_verus.rs": (
                    "#[verifier::external]\nfn ext_bypass() {}\n"
                ),
                "verus-contained/syscall_tcb.rs": (
                    "pub fn bad() { unsafe {} assume(false); admit(); }\n"
                ),
            }
            root = write_probe(pathlib.Path(td), combined)
            rc, stdout, stderr = self._run_main(root, pilot="verus-kani-shootout")
            self.assertEqual(rc, 1)
            self.assertEqual(stdout, "")
            for snippet in (
                "verus-contained/contained_proof.rs:1: forbidden `assume(`",
                "verus-contained/contained_proof.rs:1: forbidden `external_body`",
                "verus-contained/contained_proof.rs:1: forbidden `unsafe`",
                "credential-broker/verus-probe/credential_broker_verus.rs:1: forbidden `verifier::external`",
                "verus-contained/syscall_tcb.rs:1: forbidden `admit(`",
                "verus-contained/syscall_tcb.rs:1: forbidden `assume(`",
                "verus-contained/syscall_tcb.rs:1: forbidden `unsafe`",
            ):
                self.assertIn(snippet, stderr)

        # Each individual bypass payload fails independently.
        individual_cases = [
            (
                "verus-contained/contained_proof.rs",
                'fn bypass() { let _ = "///"; unsafe {} assume(false); #[verifier::external_body] }\n',
                "verus-contained/contained_proof.rs:1: forbidden `unsafe`",
            ),
            (
                "credential-broker/verus-probe/credential_broker_verus.rs",
                "#[verifier::external]\nfn ext_bypass() {}\n",
                "credential-broker/verus-probe/credential_broker_verus.rs:1: forbidden `verifier::external`",
            ),
            (
                "verus-contained/syscall_tcb.rs",
                "pub fn bad() { unsafe {} assume(false); admit(); }\n",
                "verus-contained/syscall_tcb.rs:1: forbidden `admit(`",
            ),
            (
                "verus-contained/syscall_tcb.rs",
                "#[verifier::external]\npub fn sneaky() {}\n",
                "verus-contained/syscall_tcb.rs:1: forbidden `verifier::external`",
            ),
        ]
        for rel, payload, expected_err in individual_cases:
            with self.subTest(rel=rel, expected_err=expected_err):
                with tempfile.TemporaryDirectory() as td:
                    files = dict(clean_files)
                    files[rel] = payload
                    root = write_probe(pathlib.Path(td), files)
                    rc, stdout, stderr = self._run_main(root, pilot="verus-kani-shootout")
                    self.assertEqual(rc, 1)
                    self.assertEqual(stdout, "")
                    self.assertIn(expected_err, stderr)

        # Exceeding 80 LoC in syscall_tcb.rs fails closed.
        with tempfile.TemporaryDirectory() as td:
            over = dict(clean_files)
            over["verus-contained/syscall_tcb.rs"] = "\n".join(f"// line {i}" for i in range(81)) + "\n"
            root = write_probe(pathlib.Path(td), over)
            rc, _, stderr = self._run_main(root, pilot="verus-kani-shootout")
            self.assertEqual(rc, 1)
            self.assertIn("verus-contained/syscall_tcb.rs is 81 LoC (limit <= 80 LoC)", stderr)

        # Missing required Verus proof module fails closed.
        with tempfile.TemporaryDirectory() as td:
            missing = dict(clean_files)
            del missing["credential-broker/verus-probe/credential_broker_verus.rs"]
            root = write_probe(pathlib.Path(td), missing)
            rc, _, stderr = self._run_main(root, pilot="verus-kani-shootout")
            self.assertEqual(rc, 1)
            self.assertIn(
                "missing expected Verus module: credential-broker/verus-probe/credential_broker_verus.rs",
                stderr,
            )

        # Unexpected .rs file in either probe Verus dir is scanned and caught.
        for extra_rel in (
            "verus-contained/sneak.rs",
            "credential-broker/verus-probe/sneak.rs",
        ):
            with self.subTest(extra_rel=extra_rel):
                with tempfile.TemporaryDirectory() as td:
                    files = dict(clean_files)
                    files[extra_rel] = "pub fn sneak() { unsafe {} }\n"
                    root = write_probe(pathlib.Path(td), files)
                    rc, _, stderr = self._run_main(root, pilot="verus-kani-shootout")
                    self.assertEqual(rc, 1)
                    self.assertIn(f"{extra_rel}:1: forbidden `unsafe`", stderr)

        # Ensure check.sh delegates stage [1/6] to shared audit_tcb.py (no inline split("//")).
        check_sh = (PROBES_DIR / "verus-kani-shootout" / "scripts" / "check.sh").read_text(
            encoding="utf-8"
        )
        self.assertIn('audit_tcb.py" --pilot verus-kani-shootout "$ROOT"', check_sh)
        self.assertNotIn('split("//"', check_sh)

    def test_real_unmodified_pilots_pass_shared_and_wrapper_clis(self) -> None:
        expected_outputs = {
            "capsem-ledger": (
                "OK: kani-harnesses/src/lib.rs = 838 LoC, 0 unsafe, 4 audited bounded-domain kani::assume calls",
                "OK: 0-LoC Verus TCB",
            ),
            "capsem-network-switch": (
                "OK: kani-harnesses/src/lib.rs = 679 LoC, 0 unsafe, 4 audited bounded-domain kani::assume calls",
                "OK: 0-LoC Verus TCB",
            ),
            "credential-broker-grants": (
                "OK: verus/crypto_tcb.rs = 50 LoC (<= 80 limit), 3 audited #[verifier::external_body] contracts",
                "across 3964 LoC",
            ),
            "rule-emission-functional-core": (
                "OK: kani-harnesses/src/lib.rs = 177 LoC, 0 unsafe, 4 audited bounded-domain kani::assume calls",
                "OK: 0-LoC Verus TCB & 0 Cargo deps",
            ),
            "virtiofs-budgets": (
                "OK: kani-harnesses/src (4 files) =",
                "0 unsafe, 0 audited bounded-domain kani::assume calls",
                "OK: 0-LoC Verus TCB",
            ),
            "virtiofs-contained-fsmonitor": (
                "OK: verus/syscall_tcb.rs = 78 LoC (<= 80 limit), 8 audited #[verifier::external_body] contracts",
                "across 3824 LoC",
            ),
        }

        for pilot, expected_snippets in expected_outputs.items():
            pilot_root = PILOTS_DIR / pilot
            wrapper = pilot_root / "scripts" / "audit_tcb.py"
            invocations = [
                [sys.executable, "-B", str(wrapper)],
                [sys.executable, "-B", str(wrapper), str(pilot_root)],
                [sys.executable, "-B", str(SCRIPTS_DIR / "audit_tcb.py"), str(pilot_root)],
                [sys.executable, "-B", str(SCRIPTS_DIR / "audit_tcb.py"), "--pilot", pilot],
            ]
            for cmd in invocations:
                with self.subTest(pilot=pilot, cmd=cmd[2:]):
                    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    self.assertEqual(proc.stderr, "")
                    for snippet in expected_snippets:
                        self.assertIn(snippet, proc.stdout)

        probe_root = PROBES_DIR / "verus-kani-shootout"
        probe_snippets = (
            "OK: verus-contained/syscall_tcb.rs = 80 LoC (<= 80 limit), 2 audited #[verifier::external_body] contracts",
            "across 998 LoC",
        )
        for cmd in (
            [sys.executable, "-B", str(SCRIPTS_DIR / "audit_tcb.py"), str(probe_root)],
            [sys.executable, "-B", str(SCRIPTS_DIR / "audit_tcb.py"), "--pilot", "verus-kani-shootout"],
        ):
            with self.subTest(probe="verus-kani-shootout", cmd=cmd[2:]):
                proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertEqual(proc.stderr, "")
                for snippet in probe_snippets:
                    self.assertIn(snippet, proc.stdout)

        proc_all = subprocess.run(
            [sys.executable, "-B", str(SCRIPTS_DIR / "audit_tcb.py"), "--all"],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc_all.returncode, 0, proc_all.stderr)
        self.assertEqual(proc_all.stderr, "")
        for pilot in (*expected_outputs, "verus-kani-shootout"):
            self.assertIn(f"=== {pilot} ===", proc_all.stdout)
        for snippet in probe_snippets:
            self.assertIn(snippet, proc_all.stdout)

    def test_cli_usage_and_unknown_pilot_errors(self) -> None:
        bad_invocations = [
            [],
            ["a", "b"],
            ["--unknown"],
            ["--pilot"],
            ["--pilot", "nonexistent-pilot"],
            ["/tmp/not-a-known-pilot-dir"],
        ]
        for args in bad_invocations:
            with self.subTest(args=args):
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err):
                    rc = audit_tcb.main(args)
                self.assertEqual(rc, 2)
                self.assertEqual(out.getvalue(), "")
                self.assertTrue(err.getvalue().strip())

        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            rc = audit_tcb.run_pilot_wrapper("capsem-ledger", PILOTS_DIR / "capsem-ledger", ["a", "b"])
        self.assertEqual(rc, 2)
        self.assertIn("usage:", err.getvalue())


class ShootoutCheckMutantGateTests(unittest.TestCase):
    """Negative/positive tests for run_verus_mutant and run_kani_mutant in shootout check.sh."""

    CHECK_SH = PROBES_DIR / "verus-kani-shootout" / "scripts" / "check.sh"

    @classmethod
    def _extract_bash_fn(cls, name: str) -> str:
        text = cls.CHECK_SH.read_text(encoding="utf-8")
        m = re.search(rf"(?ms)^{re.escape(name)}\(\)\s*\{{.*?^\}}", text)
        if m is None:
            raise AssertionError(f"function `{name}` not found in {cls.CHECK_SH}")
        return m.group(0)

    def _run_extracted(
        self,
        fn_name: str,
        stub_bin_name: str,
        stub_body: str,
        call_snippet: str,
    ) -> subprocess.CompletedProcess[str]:
        fn_src = self._extract_bash_fn(fn_name)
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            bin_dir = td_path / "bin"
            bin_dir.mkdir()
            stub_path = bin_dir / stub_bin_name
            stub_path.write_text(f"#!/usr/bin/env bash\n{stub_body}\n", encoding="utf-8")
            stub_path.chmod(stub_path.stat().st_mode | stat.S_IXUSR)

            log_dir = td_path / "logs"
            log_dir.mkdir()
            crate_dir = td_path / "crate"
            crate_dir.mkdir()
            target_dir = td_path / "target"
            target_dir.mkdir()

            script = (
                "set -euo pipefail\n"
                f"export PATH={str(bin_dir)!r}:\"$PATH\"\n"
                f"VERUS_BIN={str(stub_path)!r}\n"
                f"TMP_LOG_DIR={str(log_dir)!r}\n"
                f"TARGET_BASE={str(target_dir)!r}\n"
                f"CRATE_DIR={str(crate_dir)!r}\n"
                f"{fn_src}\n"
                f"{call_snippet}\n"
            )
            return subprocess.run(
                ["bash", "-c", script],
                capture_output=True,
                text=True,
                check=False,
                env={k: v for k, v in os.environ.items() if k != "RUSTFLAGS"},
            )

    def test_run_verus_mutant_rejects_compile_error_and_requires_smt_errors(self) -> None:
        # Syntax/compile error exits 1 without SMT verification results -> must FAIL non-zero.
        proc = self._run_extracted(
            "run_verus_mutant",
            "verus",
            "echo 'error: expected expression' >&2; exit 1",
            'run_verus_mutant "M1_test" "mutant_bogus" "/dev/null"',
        )
        self.assertNotEqual(proc.returncode, 0)
        self.assertNotIn("OK: KILLED", proc.stdout)
        self.assertIn("FAIL: Verus mutant M1_test", proc.stderr)
        self.assertIn("error: expected expression", proc.stderr)

        # Zero SMT errors with non-zero exit -> must FAIL non-zero.
        proc_zero = self._run_extracted(
            "run_verus_mutant",
            "verus",
            "echo 'verification results:: 19 verified, 0 errors'; exit 1",
            'run_verus_mutant "M1_zero" "mutant_bogus" "/dev/null"',
        )
        self.assertNotEqual(proc_zero.returncode, 0)
        self.assertNotIn("OK: KILLED", proc_zero.stdout)

        # Unexpectedly passing mutant (exit 0) -> must FAIL non-zero.
        proc_pass = self._run_extracted(
            "run_verus_mutant",
            "verus",
            "echo 'verification results:: 19 verified, 0 errors'; exit 0",
            'run_verus_mutant "M1_pass" "mutant_bogus" "/dev/null"',
        )
        self.assertNotEqual(proc_pass.returncode, 0)
        self.assertIn("unexpectedly PASSED", proc_pass.stderr)

        # Genuine SMT verification failure -> passes gate and prints OK: KILLED.
        proc_ok = self._run_extracted(
            "run_verus_mutant",
            "verus",
            "echo 'verification results:: 18 verified, 1 errors'; exit 1",
            'run_verus_mutant "M1_real" "mutant_drop_nofollow" "/dev/null"',
        )
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        self.assertIn(
            "OK: KILLED Verus mutant M1_real (mutant_drop_nofollow) -> "
            "verification results:: 18 verified, 1 errors",
            proc_ok.stdout,
        )

    def test_run_kani_mutant_rejects_ice_and_requires_verification_failed(self) -> None:
        # Kani compiler ICE (exit 101) without VERIFICATION:- FAILED -> must FAIL non-zero.
        proc_ice = self._run_extracted(
            "run_kani_mutant",
            "cargo",
            "echo \"thread 'rustc' panicked at kani-compiler/src/intrinsics.rs:243:17\" >&2; exit 101",
            'run_kani_mutant "M5_ice" "$CRATE_DIR" "sub" "mutant_bogus" "some_harness"',
        )
        self.assertNotEqual(proc_ice.returncode, 0)
        self.assertNotIn("OK: KILLED", proc_ice.stdout)
        self.assertIn("FAIL: Kani mutant M5_ice", proc_ice.stderr)
        self.assertIn("kani-compiler/src/intrinsics.rs:243:17", proc_ice.stderr)

        # Compile error (exit 101) without VERIFICATION:- FAILED -> must FAIL non-zero.
        proc_compile = self._run_extracted(
            "run_kani_mutant",
            "cargo",
            "echo 'error[E0425]: cannot find value `x`' >&2; exit 101",
            'run_kani_mutant "M5_compile" "$CRATE_DIR" "sub" "mutant_bogus" "some_harness"',
        )
        self.assertNotEqual(proc_compile.returncode, 0)
        self.assertNotIn("OK: KILLED", proc_compile.stdout)

        # Unexpectedly passing mutant (exit 0) -> must FAIL non-zero.
        proc_pass = self._run_extracted(
            "run_kani_mutant",
            "cargo",
            "echo 'VERIFICATION:- SUCCESSFUL'; exit 0",
            'run_kani_mutant "M5_pass" "$CRATE_DIR" "sub" "mutant_bogus" "some_harness"',
        )
        self.assertNotEqual(proc_pass.returncode, 0)
        self.assertIn("unexpectedly PASSED", proc_pass.stderr)

        # Genuine Kani verification failure -> passes gate and prints OK: KILLED.
        proc_ok = self._run_extracted(
            "run_kani_mutant",
            "cargo",
            "printf 'Failed Checks: assertion failed\\nVERIFICATION:- FAILED\\n'; exit 1",
            'run_kani_mutant "M5_real" "$CRATE_DIR" "sub" "mutant_host_allow_nodot_suffix" "h"',
        )
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        self.assertIn(
            "OK: KILLED Kani mutant M5_real (mutant_host_allow_nodot_suffix) -> "
            "Failed Checks: assertion failed",
            proc_ok.stdout,
        )

    def test_parallel_kani_mutant_waits_check_each_pid_individually(self) -> None:
        text = self.CHECK_SH.read_text(encoding="utf-8")
        self.assertNotIn('wait "$PID_M5" "$PID_M6"', text)
        self.assertNotIn('wait "$PID_M7" "$PID_M8"', text)


class RemainingCandidatesCheckMutantGateTests(unittest.TestCase):
    """Negative/positive tests for mutant gates and parallel waits in remaining-candidates check.sh."""

    CHECK_SH = PROBES_DIR / "remaining-candidates" / "scripts" / "check.sh"

    @classmethod
    def _extract_bash_fn(cls, name: str) -> str:
        text = cls.CHECK_SH.read_text(encoding="utf-8")
        m = re.search(rf"(?ms)^{re.escape(name)}\(\)\s*\{{.*?^\}}", text)
        if m is None:
            raise AssertionError(f"function `{name}` not found in {cls.CHECK_SH}")
        return m.group(0)

    @classmethod
    def _extract_parallel_kani_mutant_block(cls) -> str:
        text = cls.CHECK_SH.read_text(encoding="utf-8")
        m = re.search(
            r'(?ms)^(run_kani_mutant "MK1_c05_cross_family".*?)\n\necho ""\necho "=== \[4/5\]',
            text,
        )
        if m is None:
            raise AssertionError(f"MK1-MK5 parallel block not found in {cls.CHECK_SH}")
        return m.group(1)

    def _run_extracted(
        self,
        fn_name: str,
        stub_bin_name: str,
        stub_body: str,
        call_snippet: str,
    ) -> subprocess.CompletedProcess[str]:
        fn_src = self._extract_bash_fn(fn_name)
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            bin_dir = td_path / "bin"
            bin_dir.mkdir()
            stub_path = bin_dir / stub_bin_name
            stub_path.write_text(f"#!/usr/bin/env bash\n{stub_body}\n", encoding="utf-8")
            stub_path.chmod(stub_path.stat().st_mode | stat.S_IXUSR)

            log_dir = td_path / "logs"
            log_dir.mkdir()
            crate_dir = td_path / "crate"
            crate_dir.mkdir()
            target_dir = td_path / "target"
            target_dir.mkdir()

            script = (
                "set -euo pipefail\n"
                f"export PATH={str(bin_dir)!r}:\"$PATH\"\n"
                f"VERUS_BIN={str(stub_path)!r}\n"
                f"TMP_LOG_DIR={str(log_dir)!r}\n"
                f"TARGET_BASE={str(target_dir)!r}\n"
                f"CRATE_DIR={str(crate_dir)!r}\n"
                f"{fn_src}\n"
                f"{call_snippet}\n"
            )
            return subprocess.run(
                ["bash", "-c", script],
                capture_output=True,
                text=True,
                check=False,
                env={k: v for k, v in os.environ.items() if k != "RUSTFLAGS"},
            )

    def _run_parallel_mk_block(self, stub_cargo_body: str) -> subprocess.CompletedProcess[str]:
        fn_src = self._extract_bash_fn("run_kani_mutant")
        block_src = self._extract_parallel_kani_mutant_block()
        with tempfile.TemporaryDirectory() as td:
            td_path = pathlib.Path(td)
            bin_dir = td_path / "bin"
            bin_dir.mkdir()
            stub_path = bin_dir / "cargo"
            stub_path.write_text(f"#!/usr/bin/env bash\n{stub_cargo_body}\n", encoding="utf-8")
            stub_path.chmod(stub_path.stat().st_mode | stat.S_IXUSR)

            root_dir = td_path / "root"
            for rel in (
                "c05-dns-egress/kani-egress",
                "c06-mitm-decompression/kani-probe",
                "c07-vsock-control/kani-host-state",
            ):
                (root_dir / rel).mkdir(parents=True)

            log_dir = td_path / "logs"
            log_dir.mkdir()
            target_dir = td_path / "target"
            target_dir.mkdir()

            script = (
                "set -euo pipefail\n"
                f"export PATH={str(bin_dir)!r}:\"$PATH\"\n"
                f"ROOT={str(root_dir)!r}\n"
                f"TMP_LOG_DIR={str(log_dir)!r}\n"
                f"TARGET_BASE={str(target_dir)!r}\n"
                f"{fn_src}\n"
                f"{block_src}\n"
            )
            return subprocess.run(
                ["bash", "-c", script],
                capture_output=True,
                text=True,
                check=False,
                env={k: v for k, v in os.environ.items() if k != "RUSTFLAGS"},
            )

    def test_run_verus_mutant_rejects_compile_error_and_requires_smt_errors(self) -> None:
        # Syntax/compile error exits 1 without SMT verification results -> must FAIL non-zero.
        proc = self._run_extracted(
            "run_verus_mutant",
            "verus",
            "echo 'error: expected expression' >&2; exit 1",
            'run_verus_mutant "MV_compile" "mutant_bogus" "/dev/null"',
        )
        self.assertNotEqual(proc.returncode, 0)
        self.assertNotIn("OK: KILLED", proc.stdout)
        self.assertIn("FAIL: Verus mutant MV_compile", proc.stderr)
        self.assertIn("error: expected expression", proc.stderr)

        # Zero SMT errors with non-zero exit -> must FAIL non-zero.
        proc_zero = self._run_extracted(
            "run_verus_mutant",
            "verus",
            "echo 'verification results:: 12 verified, 0 errors'; exit 1",
            'run_verus_mutant "MV_zero" "mutant_bogus" "/dev/null"',
        )
        self.assertNotEqual(proc_zero.returncode, 0)
        self.assertNotIn("OK: KILLED", proc_zero.stdout)

        # Unexpectedly passing mutant (exit 0) -> must FAIL non-zero.
        proc_pass = self._run_extracted(
            "run_verus_mutant",
            "verus",
            "echo 'verification results:: 12 verified, 0 errors'; exit 0",
            'run_verus_mutant "MV_pass" "mutant_bogus" "/dev/null"',
        )
        self.assertNotEqual(proc_pass.returncode, 0)
        self.assertIn("unexpectedly PASSED", proc_pass.stderr)

        # Genuine SMT verification failure -> passes gate and prints OK: KILLED.
        proc_ok = self._run_extracted(
            "run_verus_mutant",
            "verus",
            "echo 'verification results:: 11 verified, 1 errors'; exit 1",
            'run_verus_mutant "MV1_c05_cross_family" "mutant_c05_cross_family_redirect" "/dev/null"',
        )
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        self.assertIn(
            "OK: KILLED Verus mutant MV1_c05_cross_family (mutant_c05_cross_family_redirect) -> "
            "verification results:: 11 verified, 1 errors",
            proc_ok.stdout,
        )

    def test_run_kani_mutant_rejects_ice_and_requires_verification_failed(self) -> None:
        # Kani compiler ICE (exit 101) without VERIFICATION:- FAILED -> must FAIL non-zero.
        proc_ice = self._run_extracted(
            "run_kani_mutant",
            "cargo",
            "echo \"thread 'rustc' panicked at kani-compiler/src/intrinsics.rs:243:17\" >&2; exit 101",
            'run_kani_mutant "MK_ice" "$CRATE_DIR" "sub" "mutant_bogus" "some_harness"',
        )
        self.assertNotEqual(proc_ice.returncode, 0)
        self.assertNotIn("OK: KILLED", proc_ice.stdout)
        self.assertIn("FAIL: Kani mutant MK_ice", proc_ice.stderr)
        self.assertIn("kani-compiler/src/intrinsics.rs:243:17", proc_ice.stderr)

        # Compile error (exit 101) without VERIFICATION:- FAILED -> must FAIL non-zero.
        proc_compile = self._run_extracted(
            "run_kani_mutant",
            "cargo",
            "echo 'error[E0425]: cannot find value `x`' >&2; exit 101",
            'run_kani_mutant "MK_compile" "$CRATE_DIR" "sub" "mutant_bogus" "some_harness"',
        )
        self.assertNotEqual(proc_compile.returncode, 0)
        self.assertNotIn("OK: KILLED", proc_compile.stdout)
        self.assertIn("error[E0425]", proc_compile.stderr)

        # Unexpectedly passing mutant (exit 0) -> must FAIL non-zero.
        proc_pass = self._run_extracted(
            "run_kani_mutant",
            "cargo",
            "echo 'VERIFICATION:- SUCCESSFUL'; exit 0",
            'run_kani_mutant "MK_pass" "$CRATE_DIR" "sub" "mutant_bogus" "some_harness"',
        )
        self.assertNotEqual(proc_pass.returncode, 0)
        self.assertIn("unexpectedly PASSED", proc_pass.stderr)

        # Genuine Kani verification failure -> passes gate and prints OK: KILLED.
        proc_ok = self._run_extracted(
            "run_kani_mutant",
            "cargo",
            "printf 'Failed Checks: assertion failed\\nVERIFICATION:- FAILED\\n'; exit 1",
            'run_kani_mutant "MK1_c05_cross_family" "$CRATE_DIR" "sub" "mutant_c05_cross_family_redirect" "h"',
        )
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        self.assertIn(
            "OK: KILLED Kani mutant MK1_c05_cross_family (mutant_c05_cross_family_redirect) -> "
            "Failed Checks: assertion failed",
            proc_ok.stdout,
        )

    def test_parallel_mk1_to_mk5_wait_propagates_surviving_mutants_and_ice(self) -> None:
        text = self.CHECK_SH.read_text(encoding="utf-8")
        self.assertNotIn('wait "$PM1" "$PM2"', text)

        mutants = [
            ("MK1_c05_cross_family", "mutant_c05_cross_family_redirect"),
            ("MK2_c05_skip_qr", "mutant_c05_skip_qr_check"),
            ("MK3_c06_fextra_oob", "mutant_c06_fextra_oob"),
            ("MK4_c06_cap_off_by_one", "mutant_c06_cap_off_by_one"),
            ("MK5_c07_stopped_running", "mutant_c07_allow_stopped_to_running"),
        ]

        # Each individual surviving mutant (especially MK1-MK4, previously masked by multi-PID wait)
        # must fail the parallel wait block non-zero.
        for name, cfg_flag in mutants:
            with self.subTest(surviving=name):
                stub_cargo = (
                    f'if [[ "${{RUSTFLAGS:-}}" == *"--cfg {cfg_flag}"* ]]; then\n'
                    "  echo 'VERIFICATION:- SUCCESSFUL'\n"
                    "  exit 0\n"
                    "fi\n"
                    "printf 'Failed Checks: assertion failed\\nVERIFICATION:- FAILED\\n'\n"
                    "exit 1"
                )
                proc = self._run_parallel_mk_block(stub_cargo)
                self.assertNotEqual(proc.returncode, 0, f"{name} survival was swallowed!")
                self.assertIn(f"FAIL: Kani mutant {name} ({cfg_flag}) unexpectedly PASSED!", proc.stderr)
                self.assertNotIn(f"OK: KILLED Kani mutant {name}", proc.stdout)

        # An ICE in an earlier parallel mutant (MK2) while later mutants pass kill checks
        # must also fail the parallel wait block non-zero.
        stub_ice = (
            'if [[ "${RUSTFLAGS:-}" == *"--cfg mutant_c05_skip_qr_check"* ]]; then\n'
            "  echo \"thread 'rustc' panicked at kani-compiler/src/intrinsics.rs:243:17\" >&2\n"
            "  exit 101\n"
            "fi\n"
            "printf 'Failed Checks: assertion failed\\nVERIFICATION:- FAILED\\n'\n"
            "exit 1"
        )
        proc_ice = self._run_parallel_mk_block(stub_ice)
        self.assertNotEqual(proc_ice.returncode, 0)
        self.assertIn("FAIL: Kani mutant MK2_c05_skip_qr", proc_ice.stderr)
        self.assertIn("failed without VERIFICATION:- FAILED", proc_ice.stderr)
        self.assertNotIn("OK: KILLED Kani mutant MK2_c05_skip_qr", proc_ice.stdout)

        # All 5 genuinely killed -> passes exit 0 with all 5 OK: KILLED lines.
        stub_all_killed = (
            "printf 'Failed Checks: assertion failed\\nVERIFICATION:- FAILED\\n'\n"
            "exit 1"
        )
        proc_ok = self._run_parallel_mk_block(stub_all_killed)
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        for name, _ in mutants:
            self.assertIn(f"OK: KILLED Kani mutant {name}", proc_ok.stdout)


if __name__ == "__main__":
    unittest.main()
