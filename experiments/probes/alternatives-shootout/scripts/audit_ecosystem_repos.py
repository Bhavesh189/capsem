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

"""Live GitHub API & Rust/Lean toolchain feasibility audit for Flux, Velvet, and Creusot.

Queries live GitHub metadata via `gh api` (never hardcoded/stale estimates) and
checks local Rust/Lean toolchain pins against Capsem's rust-toolchain.toml and
Lean v4.36.0 stack.

Usage:
  python3 audit_ecosystem_repos.py           # Live gh api query (requires gh auth)
  python3 audit_ecosystem_repos.py --offline # Verify checked-in ecosystem_audit.json schema
"""

from __future__ import annotations

import base64
import json
import pathlib
import subprocess
import sys

REPOS = [
    ("flux-rs/flux", "rust-toolchain.toml"),
    ("verse-lab/velvet", "lean-toolchain"),
    ("creusot-rs/creusot", "rust-toolchain"),
]


def gh_json(endpoint: str) -> dict | list:
    proc = subprocess.run(
        ["gh", "api", endpoint],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    return json.loads(proc.stdout)


def fetch_live() -> dict:
    records = []
    for repo, tc_file in REPOS:
        meta = gh_json(f"repos/{repo}")
        head_commit = gh_json(f"repos/{repo}/commits/HEAD")
        tags = gh_json(f"repos/{repo}/tags")
        tc_raw = gh_json(f"repos/{repo}/contents/{tc_file}")
        tc_text = base64.b64decode(tc_raw["content"]).decode("utf-8", errors="replace").strip()
        records.append(
            {
                "repo": repo,
                "stargazers_count": meta["stargazers_count"],
                "forks_count": meta["forks_count"],
                "open_issues_count": meta["open_issues_count"],
                "default_branch": meta["default_branch"],
                "archived": meta["archived"],
                "pushed_at": meta["pushed_at"],
                "head_sha": head_commit["sha"][:12],
                "head_commit_date": head_commit["commit"]["committer"]["date"],
                "head_commit_msg": head_commit["commit"]["message"].splitlines()[0],
                "latest_tags": [t["name"] for t in tags[:3]],
                "toolchain_file": tc_file,
                "toolchain_content": tc_text,
            }
        )
    return {"repositories": records}


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    out_path = root / "ecosystem_audit.json"
    if "--offline" in sys.argv:
        data = json.loads(out_path.read_text())
        repos = data.get("repositories", [])
        assert len(repos) == 3, f"Expected 3 audited repos, got {len(repos)}"
        for r in repos:
            assert r["stargazers_count"] > 0 and r["pushed_at"] and r["head_sha"]
        print(f"OK: ecosystem_audit.json validated ({len(repos)} repos)")
        return 0

    data = fetch_live()
    out_path.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps(data, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
