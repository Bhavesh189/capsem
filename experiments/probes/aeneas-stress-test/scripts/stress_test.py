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

"""Reproducible Charon + Aeneas extraction & Lean-compilation stress test on unmodified capsem-config.

Targets (100% unmodified source files, verified by SHA-256):
  - crates/capsem-config/src/condition.rs (631 LoC)
  - crates/capsem-config/src/security_rule_profile/sigma.rs (273 LoC, Live Bug B1)
  - crates/capsem-config/src/security_rule_profile.rs (940 LoC)
"""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import time
from collections import Counter

HOME = pathlib.Path.home()
AENEAS_DIR = pathlib.Path(os.environ.get("AENEAS_DIR", str(HOME / ".cache/fv-tools/aeneas")))
CHARON_BIN = AENEAS_DIR / "charon"
AENEAS_BIN = AENEAS_DIR / "aeneas"
AENEAS_LEAN_DIR = pathlib.Path(
    os.environ.get("AENEAS_LEAN_DIR", str(AENEAS_DIR / "backends" / "lean"))
)
CAPSEM_SRC = pathlib.Path(
    os.environ.get("CAPSEM_STRESS_ROOT", str(HOME / ".cache/fv-tools/capsem-unmodified-head"))
)
WORK_SNAP = pathlib.Path(
    os.environ.get("CAPSEM_STRESS_WORK", str(HOME / ".cache/fv-tools/aeneas-stress-capsem-work"))
)
OUT_ROOT = pathlib.Path(
    os.environ.get("AENEAS_STRESS_OUT", str(HOME / ".cache/fv-tools/aeneas-stress-out"))
)
CARGO_TARGET = pathlib.Path(
    os.environ.get("AENEAS_STRESS_TARGET", str(HOME / ".cache/fv-tools/aeneas-stress-config-target"))
)

ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]|\r")

TARGET_REL_PATHS = [
    "crates/capsem-config/src/condition.rs",
    "crates/capsem-config/src/security_rule_profile/sigma.rs",
    "crates/capsem-config/src/security_rule_profile.rs",
]


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def clean_log(text: str) -> str:
    return ANSI_RE.sub("", text)


def run_cmd(
    cmd: list[str], cwd: pathlib.Path, env: dict[str, str], timeout: int = 300
) -> tuple[int, float, str]:
    t0 = time.monotonic()
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=timeout,
    )
    dt = time.monotonic() - t0
    return proc.returncode, dt, clean_log(proc.stdout)


def classify_error_reason(block: str) -> str:
    b = block.lower()
    if "fnmut" in b or "fnonce" in b or "core::ops::function::fn" in b or "closure" in b:
        return "higher_order_fn_closure_trait"
    if "policysubject" in b or "unsized" in b or "?sized" in b or "dyn " in b:
        return "unsized_trait_bound_PolicySubject"
    if "btree" in b:
        return "BTreeMap_stdlib_collection"
    if "regex" in b:
        return "external_crate_regex"
    if "serde" in b or "toml" in b:
        return "external_crate_serde_toml"
    if "lazylock" in b or "sync::" in b:
        return "LazyLock_static_sync"
    if "chars" in b or "iter" in b or "sliceindex" in b or "str::" in b or "index" in b:
        return "str_slice_range_or_char_iterator"
    if "fmt" in b or "format" in b:
        return "string_formatting_core_fmt"
    if "loop" in b or "cfg" in b or "reconstruct" in b or "span_data" in b:
        return "control_flow_loop_cfg"
    if "float" in b or "f64" in b:
        return "floating_point_f64"
    return "other_aeneas_limitation"


def parse_aeneas_log_and_lean(log_text: str, lean_files: list[pathlib.Path]) -> dict:
    # Aeneas logs `[Error]` blocks with source locations and function names.
    lines = log_text.splitlines()
    error_blocks = []
    i = 0
    while i < len(lines):
        s = lines[i].strip()
        if s.startswith("[Error]"):
            chunk = [s]
            j = i + 1
            while j < len(lines) and not lines[j].strip().startswith("[") and len(chunk) < 8:
                if lines[j].strip():
                    chunk.append(lines[j].strip())
                j += 1
            error_blocks.append(" | ".join(chunk))
            i = j
        else:
            i += 1

    categories = Counter(classify_error_reason(b) for b in error_blocks)

    m_trans = re.findall(r"Translated transparent functions:\s*\[[#\-]+\]\s*(\d+)/(\d+)", log_text)
    m_opaque = re.findall(r"Translated opaque functions:\s*\[[#\-]+\]\s*(\d+)/(\d+)", log_text)
    transparent_total = int(m_trans[-1][1]) if m_trans else None
    opaque_total = int(m_opaque[-1][1]) if m_opaque else None

    lean_loc = 0
    axioms = []
    defs = []
    error_defs = []
    for lf in lean_files:
        if not lf.is_file():
            continue
        txt = lf.read_text(errors="replace")
        flines = txt.splitlines()
        lean_loc += len(flines)
        for idx, l in enumerate(flines):
            ls = l.strip()
            if ls.startswith("axiom ") or ls.startswith("public axiom "):
                toks = ls.split()
                axioms.append(toks[1] if toks[0] == "axiom" else toks[2])
            elif ls.startswith("def ") or ls.startswith("public def "):
                toks = ls.split()
                name = toks[1] if toks[0] == "def" else toks[2]
                defs.append(name)
            elif "Error" in ls and ls.startswith("-- ["):
                error_defs.append(ls)

    return {
        "transparent_total": transparent_total,
        "opaque_total": opaque_total,
        "error_count": len(error_blocks),
        "error_categories": dict(categories),
        "error_blocks": error_blocks,
        "lean_files": [f.name for f in lean_files if f.is_file()],
        "lean_loc": lean_loc,
        "axiom_count": len(axioms),
        "axioms": axioms,
        "def_count": len(defs),
        "defs": defs,
    }


def prepare_unmodified_work_copy() -> dict[str, dict]:
    """Mirror CAPSEM_SRC to WORK_SNAP with ONLY .cargo/config.toml line `rustc-workspace-wrapper` removed,
    and assert byte-for-byte SHA-256 identity on all Rust/Cargo files in capsem-config."""
    subprocess.run(
        [
            "rsync",
            "-a",
            "--delete",
            "--exclude",
            "target/",
            "--exclude",
            "cache/",
            f"{CAPSEM_SRC}/",
            f"{WORK_SNAP}/",
        ],
        check=True,
    )
    cfg = WORK_SNAP / ".cargo" / "config.toml"
    if cfg.is_file():
        filtered = [
            line
            for line in cfg.read_text().splitlines(keepends=True)
            if not line.lstrip().startswith("rustc-workspace-wrapper")
        ]
        cfg.write_text("".join(filtered))

    hashes = {}
    for rel in TARGET_REL_PATHS:
        src_f = CAPSEM_SRC / rel
        wrk_f = WORK_SNAP / rel
        h_src = sha256_file(src_f)
        h_wrk = sha256_file(wrk_f)
        assert h_src == h_wrk, f"SHA-256 mismatch on {rel}"
        hashes[rel] = {
            "loc": len(src_f.read_text().splitlines()),
            "sha256": h_src,
        }
    return hashes


def check_lean_compile(lean_file: pathlib.Path, env: dict[str, str]) -> dict:
    """Test whether an Aeneas-generated .lean file actually compiles under Lean v4.36.0 + Aeneas + mathlib4."""
    pkg_dir = lean_file.parent / "lean-compile-check"
    if pkg_dir.exists():
        shutil.rmtree(pkg_dir)
    (pkg_dir / ".lake").mkdir(parents=True)
    os.symlink(AENEAS_LEAN_DIR, pkg_dir / ".lake" / "aeneas-lean-backend")
    os.symlink(AENEAS_LEAN_DIR / ".lake" / "packages", pkg_dir / ".lake" / "packages")
    (pkg_dir / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
    stem = lean_file.stem
    (pkg_dir / "lakefile.lean").write_text(
        f"""import Lake
open Lake DSL
require aeneas from ".lake/aeneas-lean-backend"
package «stress_check» where
  leanOptions := #[⟨`weak.linter.dupNamespace, false⟩]
@[default_target]
lean_lib «{stem}» where
  roots := #[`{stem}]
"""
    )
    # Reuse pre-locked manifest if available
    manifest_packages = json.loads((AENEAS_LEAN_DIR / "lake-manifest.json").read_text())["packages"]
    manifest = {
        "version": "1.3.0",
        "packagesDir": ".lake/packages",
        "packages": [
            {
                "type": "path",
                "scope": "",
                "name": "aeneas",
                "manifestFile": "lake-manifest.json",
                "inherited": False,
                "dir": ".lake/aeneas-lean-backend",
                "copy": False,
                "configFile": "lakefile.lean",
            }
        ]
        + [{**p, "inherited": True} for p in manifest_packages],
        "name": "stress_check",
        "lakeDir": ".lake",
        "fixedToolchain": False,
    }
    (pkg_dir / "lake-manifest.json").write_text(json.dumps(manifest, indent=2))
    shutil.copy2(lean_file, pkg_dir / lean_file.name)

    rc, dt, out = run_cmd(["lake", "build"], pkg_dir, env, timeout=180)
    err_lines = [l.strip() for l in out.splitlines() if "error:" in l]
    shutil.rmtree(pkg_dir, ignore_errors=True)
    return {
        "lean_build_rc": rc,
        "lean_build_time_s": round(dt, 2),
        "lean_error_count": len(err_lines),
        "lean_errors_sample": err_lines[:15],
    }


def main() -> None:
    OUT_ROOT.mkdir(parents=True, exist_ok=True)
    CARGO_TARGET.mkdir(parents=True, exist_ok=True)
    file_hashes = prepare_unmodified_work_copy()

    base_env = os.environ.copy()
    base_env["PATH"] = f"{HOME / '.elan/bin'}:{AENEAS_DIR}:{HOME / '.cargo/bin'}:{base_env.get('PATH', '')}"
    base_env["CARGO_TARGET_DIR"] = str(CARGO_TARGET)

    COMMON_OPAQUE_DEPS = [
        "--opaque", "core::fmt",
        "--opaque", "alloc::fmt",
        "--opaque", "serde",
        "--opaque", "serde_json",
        "--opaque", "serde_saphyr",
        "--opaque", "toml",
        "--opaque", "regex",
        "--opaque", "std::sync::lazy_lock",
        "--opaque", "alloc::collections::btree",
        "--opaque", "capsem_proto",
    ]

    passes = [
        {
            "id": "pass0_unmodified_workspace_wrapper",
            "desc": "Stock .cargo/config.toml (rustc-workspace-wrapper active) on unmodified capsem-config",
            "cwd": CAPSEM_SRC,
            "cap_lints": False,
            "charon_args": ["--preset", "aeneas", "--start-from", "capsem_config::condition"],
            "compile_lean": False,
        },
        {
            "id": "pass1_whole_capsem_config_raw",
            "desc": "Whole unmodified capsem-config crate (--preset aeneas, wrapper disabled, --cap-lints=allow)",
            "cwd": WORK_SNAP,
            "cap_lints": True,
            "charon_args": ["--preset", "aeneas"],
            "compile_lean": False,
        },
        {
            "id": "pass2a_condition_raw",
            "desc": "Unmodified condition.rs (631 LoC): --start-from capsem_config::condition (raw --preset aeneas)",
            "cwd": WORK_SNAP,
            "cap_lints": True,
            "charon_args": ["--preset", "aeneas", "--start-from", "capsem_config::condition"],
            "compile_lean": True,
        },
        {
            "id": "pass2b_condition_opaque_deps",
            "desc": "Unmodified condition.rs (631 LoC): external crates/fmt/LazyLock marked --opaque",
            "cwd": WORK_SNAP,
            "cap_lints": True,
            "charon_args": ["--preset", "aeneas"] + COMMON_OPAQUE_DEPS + ["--start-from", "capsem_config::condition"],
            "compile_lean": True,
        },
        {
            "id": "pass3a_sigma_raw",
            "desc": "Unmodified sigma.rs (273 LoC, Live Bug B1): --start-from capsem_config::security_rule_profile::sigma (raw)",
            "cwd": WORK_SNAP,
            "cap_lints": True,
            "charon_args": ["--preset", "aeneas", "--start-from", "capsem_config::security_rule_profile::sigma"],
            "compile_lean": True,
        },
        {
            "id": "pass3b_sigma_opaque_deps",
            "desc": "Unmodified sigma.rs (273 LoC, Live Bug B1): serde/serde_json/BTreeMap/fmt marked --opaque",
            "cwd": WORK_SNAP,
            "cap_lints": True,
            "charon_args": ["--preset", "aeneas"] + COMMON_OPAQUE_DEPS + ["--start-from", "capsem_config::security_rule_profile::sigma"],
            "compile_lean": True,
        },
        {
            "id": "pass4a_security_rule_profile_raw",
            "desc": "Unmodified security_rule_profile.rs (940 LoC): --start-from capsem_config::security_rule_profile (raw)",
            "cwd": WORK_SNAP,
            "cap_lints": True,
            "charon_args": ["--preset", "aeneas", "--start-from", "capsem_config::security_rule_profile"],
            "compile_lean": True,
        },
        {
            "id": "pass4b_security_rule_profile_opaque_deps",
            "desc": "Unmodified security_rule_profile.rs (940 LoC): serde/toml/serde_saphyr/BTreeMap/regex/fmt marked --opaque",
            "cwd": WORK_SNAP,
            "cap_lints": True,
            "charon_args": ["--preset", "aeneas"] + COMMON_OPAQUE_DEPS + ["--start-from", "capsem_config::security_rule_profile"],
            "compile_lean": True,
        },
        {
            "id": "pass5_pure_leaf_functions_in_unmodified_crate",
            "desc": "Targeted pure leaf functions inside unmodified condition.rs, sigma.rs, and security_rule_profile.rs",
            "cwd": WORK_SNAP,
            "cap_lints": True,
            "charon_args": ["--preset", "aeneas"]
            + COMMON_OPAQUE_DEPS
            + [
                "--start-from", "capsem_config::condition::check_complexity",
                "--start-from", "capsem_config::security_rule_profile::SecurityRuleSource::default_priority",
                "--start-from", "capsem_config::security_rule_profile::SecurityRulePriority::resolve",
                "--start-from", "capsem_config::security_rule_profile::SecurityRulePriority::is_named_default",
                "--start-from", "capsem_config::security_rule_profile::SecurityPluginConfig::active_detection_level",
                "--start-from", "capsem_config::security_rule_profile::validate_priority_for_source",
                "--start-from", "capsem_config::security_rule_profile::SecurityRule::effective_priority",
            ],
            "compile_lean": True,
        },
    ]

    results = []
    for p in passes:
        pid = p["id"]
        pdir = OUT_ROOT / pid
        if pdir.exists():
            shutil.rmtree(pdir)
        pdir.mkdir(parents=True)

        llbc = pdir / "capsem_config.llbc"
        env = base_env.copy()
        if p["cap_lints"]:
            env["RUSTFLAGS"] = "--cap-lints=allow"

        charon_cmd = (
            [str(CHARON_BIN), "cargo"]
            + p["charon_args"]
            + ["--dest-file", str(llbc), "--", "-p", "capsem-config", "--lib"]
        )
        c_rc, c_dt, c_log = run_cmd(charon_cmd, p["cwd"], env, timeout=300)
        (pdir / "charon.log").write_text(c_log)

        entry = {
            "id": pid,
            "desc": p["desc"],
            "charon_cmd": " ".join(charon_cmd),
            "charon_rc": c_rc,
            "charon_time_s": round(c_dt, 2),
            "llbc_bytes": llbc.stat().st_size if llbc.is_file() else 0,
        }

        if c_rc == 0 and llbc.is_file():
            aeneas_cmd = [str(AENEAS_BIN), "-backend", "lean", "-dest", str(pdir), str(llbc)]
            a_rc, a_dt, a_log = run_cmd(aeneas_cmd, pdir, env, timeout=300)
            (pdir / "aeneas.log").write_text(a_log)
            lean_files = sorted(pdir.glob("*.lean"))
            metrics = parse_aeneas_log_and_lean(a_log, lean_files)
            entry.update(
                {
                    "aeneas_cmd": " ".join(aeneas_cmd),
                    "aeneas_rc": a_rc,
                    "aeneas_time_s": round(a_dt, 2),
                    **metrics,
                }
            )
            if p["compile_lean"] and lean_files:
                entry["lean_compile"] = check_lean_compile(lean_files[0], env)
        else:
            entry["charon_tail"] = "\n".join(c_log.splitlines()[-20:])

        results.append(entry)
        lc = entry.get("lean_compile", {})
        print(
            f"[{pid}] charon={c_rc}({c_dt:.2f}s) aeneas={entry.get('aeneas_rc')}({entry.get('aeneas_time_s')}s) "
            f"trans={entry.get('transparent_total')} errs={entry.get('error_count')} "
            f"defs={entry.get('def_count')} axioms={entry.get('axiom_count')} "
            f"lean_loc={entry.get('lean_loc')} lean_build={lc.get('lean_build_rc')}({lc.get('lean_build_time_s')}s)",
            flush=True,
        )

    payload = {
        "toolchains": {
            "charon": clean_log(subprocess.check_output([str(CHARON_BIN), "version"], text=True)).strip(),
            "aeneas": clean_log(subprocess.check_output([str(AENEAS_BIN), "-version"], text=True)).strip(),
            "lean": clean_log(subprocess.check_output(["lean", "--version"], env=base_env, text=True)).splitlines()[0].strip(),
        },
        "target_files": file_hashes,
        "passes": results,
    }
    (OUT_ROOT / "summary.json").write_text(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
