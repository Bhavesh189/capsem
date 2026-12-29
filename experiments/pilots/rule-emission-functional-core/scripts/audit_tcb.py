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

"""Thin wrapper delegating to `verified-agent-sandboxes/scripts/audit_tcb.py`."""

from __future__ import annotations

import importlib.util
import pathlib
import sys

PILOT_ROOT = pathlib.Path(__file__).resolve().parent.parent
SHARED_AUDITOR = PILOT_ROOT.parent.parent / "scripts" / "audit_tcb.py"


def _load_shared():
    spec = importlib.util.spec_from_file_location("_shared_audit_tcb", SHARED_AUDITOR)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load shared auditor at {SHARED_AUDITOR}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def main(argv: list[str] | None = None) -> int:
    return _load_shared().run_pilot_wrapper("rule-emission-functional-core", PILOT_ROOT, argv)


if __name__ == "__main__":
    raise SystemExit(main())
