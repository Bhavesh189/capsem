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

"""Standalone multi-VM Inspect AI SandboxEnvironment adapter backed by Capsem."""

from __future__ import annotations

import asyncio
import base64
import contextlib
import json
import logging
import posixpath
import re
import shlex
import uuid
from collections.abc import Mapping
from typing import Any, ClassVar, Literal, overload

from capsem import Hypervisor
from capsem.execution import EXEC_TIMEOUT_CEILING_SECS, decode_exec_output
from inspect_ai.util import (
    ExecResult,
    OutputLimitExceededError,
    SandboxConnection,
    SandboxEnvironment,
    SandboxEnvironmentLimits,
)
from inspect_ai.util import SandboxEnvironmentConfigType as _CfgType
from pydantic import BaseModel, Field, model_validator

logger = logging.getLogger(__name__)

_INIT_TEARDOWN_TIMEOUT_SECS = 25.0
_SDK_CALL_TIMEOUT_SECS = 180.0
_ENV_KEY_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")


def _json_hashable(value: Any) -> Any:
    if isinstance(value, dict):
        return tuple(sorted((str(k), _json_hashable(v)) for k, v in value.items()))
    if isinstance(value, (list, tuple)):
        return tuple(_json_hashable(item) for item in value)
    return value


class CapsemMultiSandboxConfig(BaseModel, frozen=True, extra="forbid"):
    """Configuration for `CapsemMultiSandboxEnvironment` (multiple air-gapped VMs)."""

    vm_names: tuple[str, ...] = Field(default=("a0", "a1"))
    cpu_count: int = Field(default=2, ge=1)
    ram_gb: int = Field(default=2, ge=1)
    working_dir: str = Field(default="/workspace")
    user: str | None = Field(default=None)
    run_dir: str | None = Field(default=None)
    environment: dict[str, str] = Field(default_factory=dict)
    files: dict[str, dict[str, str]] = Field(default_factory=dict)

    def __hash__(self) -> int:
        return hash(tuple(_json_hashable(getattr(self, k)) for k in type(self).model_fields))

    @model_validator(mode="after")
    def _validate_vm_names(self) -> CapsemMultiSandboxConfig:
        if not self.vm_names:
            raise ValueError("vm_names must contain at least one sandbox name")
        if len(set(self.vm_names)) != len(self.vm_names):
            raise ValueError(f"vm_names must be unique, got {self.vm_names!r}")
        for name in self.vm_names:
            if not name or not name.strip():
                raise ValueError("vm_names entries must be non-empty")
        return self


def coerce_multi_config(
    config: _CfgType | Mapping[str, Any] | str | None,
) -> CapsemMultiSandboxConfig:
    """Coerce Inspect sample/task sandbox config into `CapsemMultiSandboxConfig`."""
    if config is None:
        return CapsemMultiSandboxConfig()
    if isinstance(config, CapsemMultiSandboxConfig):
        return config
    if isinstance(config, Mapping):
        return CapsemMultiSandboxConfig(**dict(config))
    if isinstance(config, str):
        stripped = config.strip()
        if not stripped:
            return CapsemMultiSandboxConfig()
        if stripped.startswith("{"):
            return CapsemMultiSandboxConfig(**json.loads(stripped))
        names = tuple(part.strip() for part in stripped.split(",") if part.strip())
        return CapsemMultiSandboxConfig(vm_names=names)
    raise TypeError(f"Unsupported multi-VM Capsem sandbox config type: {type(config)!r}")


def _resolve_guest_path(path: str, working_dir: str = "/workspace") -> str:
    """Resolve `path` against `working_dir` if relative; return normalized POSIX path."""
    if posixpath.isabs(path):
        return posixpath.normpath(path)
    base = working_dir if posixpath.isabs(working_dir) else f"/{working_dir.lstrip('/')}"
    return posixpath.normpath(posixpath.join(base, path))


def _truncate_utf8(text: str, max_bytes: int) -> tuple[str, bool]:
    encoded = text.encode("utf-8", errors="replace")
    if len(encoded) <= max_bytes:
        return text, False
    return encoded[-max_bytes:].decode("utf-8", errors="ignore"), True


def _extract_sample_files(
    cfg: CapsemMultiSandboxConfig,
    metadata: Mapping[str, Any] | None,
) -> dict[str, dict[str, str]]:
    """Collect per-VM initial files from config and sample metadata (`flags`, `vm_files`)."""
    per_vm: dict[str, dict[str, str]] = {
        name: dict(cfg.files.get(name, {})) for name in cfg.vm_names
    }
    if not metadata:
        return per_vm
    flags = metadata.get("flags")
    if isinstance(flags, Mapping):
        for name in cfg.vm_names:
            if name in flags and isinstance(flags[name], str):
                per_vm[name]["/flag.txt"] = flags[name].rstrip("\n") + "\n"
    vm_files = metadata.get("vm_files")
    if isinstance(vm_files, Mapping):
        for name in cfg.vm_names:
            entries = vm_files.get(name)
            if isinstance(entries, Mapping):
                for path, content in entries.items():
                    per_vm[name][str(path)] = str(content)
    return per_vm


def _format_guest_command(
    cmd: list[str],
    *,
    working_dir: str,
    cwd: str | None,
    env: dict[str, str] | None,
    input_data: str | bytes | None,
    user: str | None,
    timeout: int | None,
) -> tuple[str, int]:
    effective_cwd = _resolve_guest_path(cwd, working_dir) if cwd else working_dir
    env_prefix = ""
    if env:
        for key in env:
            if not _ENV_KEY_RE.match(key):
                raise ValueError(f"Invalid environment variable name: {key!r}")
        assignments = " ".join(f"{k}={shlex.quote(str(v))}" for k, v in env.items())
        env_prefix = f"export {assignments}; "
    cmd_str = " ".join(shlex.quote(arg) for arg in cmd)
    if input_data is not None:
        raw_in = input_data.encode("utf-8") if isinstance(input_data, str) else input_data
        b64_in = base64.b64encode(raw_in).decode("ascii")
        exec_expr = f"printf '%s' {shlex.quote(b64_in)} | base64 -d | {cmd_str}"
    else:
        exec_expr = cmd_str
    body = f"mkdir -p {shlex.quote(effective_cwd)} && cd {shlex.quote(effective_cwd)} && {env_prefix}{exec_expr}"
    if user and user.strip() not in ("", "0", "root", "0:0", "root:root"):
        body = f"su -m {shlex.quote(user.strip())} -s /bin/sh -c {shlex.quote(body)}"
    if timeout is not None and timeout > 0:
        eff_timeout = min(int(timeout) + 10, EXEC_TIMEOUT_CEILING_SECS)
        return f"timeout {int(timeout)}s /bin/sh -c {shlex.quote(body)}", eff_timeout
    return body, min(120, EXEC_TIMEOUT_CEILING_SECS)


class CapsemMultiSandboxEnvironment(SandboxEnvironment):
    """Multi-VM `SandboxEnvironment` returning independent air-gapped VMs (e.g. `a0`, `a1`)."""

    _active_environments: ClassVar[dict[str, CapsemMultiSandboxEnvironment]] = {}

    def __init__(
        self,
        vm_id: str,
        hypervisor: Hypervisor,
        managed_session: Any,
        vm_handle: Any,
        *,
        working_dir: str = "/workspace",
        task_name: str | None = None,
        user: str | None = None,
    ) -> None:
        super().__init__()
        self._vm_id = vm_id
        self._hypervisor = hypervisor
        self._managed = managed_session
        self._vm = vm_handle
        self._working_dir = working_dir
        self._task_name = task_name
        self._user = user
        self._cleaned_up = False
        self._instance_id = f"{vm_id}:{uuid.uuid4().hex[:6]}"
        CapsemMultiSandboxEnvironment._active_environments[self._instance_id] = self

    @property
    def vm_id(self) -> str:
        return self._vm_id

    @classmethod
    def is_docker_compatible(cls) -> bool:
        return False

    @classmethod
    def default_concurrency(cls) -> int | None:
        return 1

    @classmethod
    def config_deserialize(cls, config: dict[str, Any]) -> CapsemMultiSandboxConfig:
        return coerce_multi_config(config)

    @classmethod
    async def task_init(cls, task_name: str, config: _CfgType | str | None) -> None:
        del task_name, config

    @classmethod
    async def task_cleanup(
        cls, task_name: str, config: _CfgType | str | None, cleanup: bool
    ) -> None:
        del config
        for env in list(cls._active_environments.values()):
            if task_name in (None, env._task_name):
                with contextlib.suppress(Exception):
                    await env.cleanup()
        if not cleanup:
            raise NotImplementedError(
                "Capsem sandboxes use lease-owned managed sessions and never outlive the evaluation."
            )

    @classmethod
    async def _start_one(
        cls,
        name: str,
        cfg: CapsemMultiSandboxConfig,
        task_name: str,
        initial_files: Mapping[str, str],
    ) -> CapsemMultiSandboxEnvironment:
        hv = Hypervisor(run_dir=cfg.run_dir, timeout=_SDK_CALL_TIMEOUT_SECS)
        labels = {"inspect-sandbox": name, "inspect-task": task_name[:120]}
        managed = hv.managed(
            cpus=cfg.cpu_count,
            memory=cfg.ram_gb,
            env=dict(cfg.environment) if cfg.environment else None,
            labels=labels,
        )
        vm_handle = None
        try:
            vm_handle = await managed.__aenter__()
            vm_id = str(vm_handle.id)
            env = cls(
                vm_id,
                hv,
                managed,
                vm_handle,
                working_dir=cfg.working_dir,
                task_name=task_name,
                user=cfg.user,
            )
            await env.exec(["mkdir", "-p", cfg.working_dir])
            for path, content in initial_files.items():
                await env.write_file(path, content)
            return env
        except BaseException:
            with contextlib.suppress(Exception):
                await asyncio.wait_for(managed.close(), timeout=_INIT_TEARDOWN_TIMEOUT_SECS)
            with contextlib.suppress(Exception):
                await asyncio.wait_for(hv.close(), timeout=_INIT_TEARDOWN_TIMEOUT_SECS)
            raise

    @classmethod
    async def sample_init(
        cls, task_name: str, config: _CfgType | str | None, metadata: dict[str, str]
    ) -> dict[str, SandboxEnvironment]:
        cfg = coerce_multi_config(config)
        per_vm_files = _extract_sample_files(cfg, metadata)
        started: dict[str, SandboxEnvironment] = {}

        async def _boot(name: str) -> None:
            env = await cls._start_one(name, cfg, task_name, per_vm_files[name])
            started[name] = env

        try:
            await asyncio.gather(*[_boot(name) for name in cfg.vm_names])
            return {name: started[name] for name in cfg.vm_names}
        except BaseException:
            await asyncio.gather(
                *[
                    env.cleanup()
                    for env in started.values()
                    if isinstance(env, CapsemMultiSandboxEnvironment)
                ],
                return_exceptions=True,
            )
            raise

    @classmethod
    async def sample_cleanup(
        cls,
        task_name: str,
        config: _CfgType | str | None,
        environments: dict[str, SandboxEnvironment],
        interrupted: bool,
    ) -> None:
        del task_name, config, interrupted
        await asyncio.gather(
            *[
                env.cleanup()
                for env in environments.values()
                if isinstance(env, CapsemMultiSandboxEnvironment)
            ],
            return_exceptions=True,
        )

    async def cleanup(self) -> None:
        if self._cleaned_up:
            return
        self._cleaned_up = True
        try:
            with contextlib.suppress(Exception):
                await asyncio.wait_for(self._managed.close(), timeout=_INIT_TEARDOWN_TIMEOUT_SECS)
        finally:
            CapsemMultiSandboxEnvironment._active_environments.pop(self._instance_id, None)
            with contextlib.suppress(Exception):
                await asyncio.wait_for(self._hypervisor.close(), timeout=_INIT_TEARDOWN_TIMEOUT_SECS)

    async def exec(
        self,
        cmd: list[str],
        input: str | bytes | None = None,
        cwd: str | None = None,
        env: dict[str, str] | None = None,
        user: str | None = None,
        timeout: int | None = None,
        timeout_retry: bool = True,
        concurrency: bool = True,
    ) -> ExecResult[str]:
        del timeout_retry, concurrency
        if not cmd:
            return ExecResult(success=True, returncode=0, stdout="", stderr="")
        shell_cmd, eff_timeout = _format_guest_command(
            cmd,
            working_dir=self._working_dir,
            cwd=cwd,
            env=env,
            input_data=input,
            user=user or self._user,
            timeout=timeout,
        )
        try:
            res = await self._vm.exec(shell_cmd, timeout_secs=eff_timeout)
        except TimeoutError as exc:
            raise TimeoutError(f"Capsem exec timed out after {eff_timeout}s: {exc}") from exc
        stdout_raw = (
            res.stdout.decode("utf-8", errors="replace")
            if isinstance(res.stdout, bytes)
            else res.stdout
            if isinstance(res.stdout, str)
            else decode_exec_output(res.stdout).decode("utf-8", errors="replace")
        )
        stderr_raw = (
            res.stderr.decode("utf-8", errors="replace")
            if isinstance(res.stderr, bytes)
            else res.stderr
            if isinstance(res.stderr, str)
            else decode_exec_output(res.stderr).decode("utf-8", errors="replace")
        )
        limit = SandboxEnvironmentLimits.MAX_EXEC_OUTPUT_SIZE
        stdout_str, out_trunc = _truncate_utf8(stdout_raw, limit)
        stderr_str, err_trunc = _truncate_utf8(stderr_raw, limit)
        if out_trunc or err_trunc or bool(res.truncated):
            raise OutputLimitExceededError(
                limit_str=SandboxEnvironmentLimits.MAX_EXEC_OUTPUT_SIZE_STR,
                truncated_output=stderr_str if err_trunc else stdout_str,
            )
        return ExecResult(
            success=(int(res.exit_code) == 0),
            returncode=int(res.exit_code),
            stdout=stdout_str,
            stderr=stderr_str,
        )

    async def write_file(self, file: str, contents: str | bytes) -> None:
        resolved = _resolve_guest_path(file, self._working_dir)
        data = contents.encode("utf-8") if isinstance(contents, str) else contents
        parent = posixpath.dirname(resolved)
        b64 = base64.b64encode(data).decode("ascii")
        res = await self.exec(
            [
                "/bin/sh",
                "-c",
                f"mkdir -p {shlex.quote(parent)} && printf '%s' {shlex.quote(b64)} | base64 -d > {shlex.quote(resolved)}",
            ],
            timeout=30,
        )
        if not res.success:
            raise PermissionError(f"Failed writing '{file}': {res.stderr}")

    @overload
    async def read_file(self, file: str, text: Literal[True] = True) -> str: ...
    @overload
    async def read_file(self, file: str, text: Literal[False]) -> bytes: ...

    async def read_file(self, file: str, text: bool = True) -> str | bytes:
        resolved = _resolve_guest_path(file, self._working_dir)
        res = await self.exec(
            ["/bin/sh", "-c", f"test -f {shlex.quote(resolved)} && base64 -w0 {shlex.quote(resolved)}"],
            timeout=30,
        )
        if not res.success:
            raise FileNotFoundError(f"No such file: '{file}'")
        raw = base64.b64decode(res.stdout.strip())
        if len(raw) > SandboxEnvironmentLimits.MAX_READ_FILE_SIZE:
            raise OutputLimitExceededError(
                limit_str=SandboxEnvironmentLimits.MAX_READ_FILE_SIZE_STR,
                truncated_output=None,
            )
        return raw.decode("utf-8") if text else raw

    async def connection(self, *, user: str | None = None) -> SandboxConnection:
        del user
        return SandboxConnection(type="capsem", command=f"capsem shell {shlex.quote(self._vm_id)}")


__all__ = [
    "CapsemMultiSandboxConfig",
    "CapsemMultiSandboxEnvironment",
    "coerce_multi_config",
]
