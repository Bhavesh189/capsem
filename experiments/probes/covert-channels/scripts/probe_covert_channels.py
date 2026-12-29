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

"""Deterministic 2-VM covert-channel probe suite over the Capsem Python SDK.

Runs against two unplugged (no-network) Capsem microVMs (`a0`, `a1`) on the
same host and measures:
  0. Network isolation + negative controls on guest `/proc` counters
  1. VirtioFS Free disk space (`stat -f` / `statvfs` `bavail`)
  2. VirtioFS Free file slots (`stat -f` / `statvfs` `ffree`)
  3. KVM CPU steal time (`/proc/stat` steal ticks)
  4. CPU contention timing
  5. Memory access timing (LLC / DRAM bandwidth contention)
  6. Shared RO `rootfs.erofs` host page-cache timing

Safety:
  - Enforces a strict <= 256 MiB synthetic allocation cap.
  - Cleans up all synthetic files inside guest `try/finally` blocks.
  - Refuses to start if >= 2 external `capsem-process` VMs are already live
    (to preserve the <= 3 concurrent KVM VM host cap).
"""

from __future__ import annotations

import argparse
import asyncio
import base64
import json
import math
import os
import statistics
import subprocess
import sys
import textwrap
import time
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from capsem import Hypervisor
from capsem.execution import decode_exec_output

MAX_SYNTHETIC_ALLOC_MIB = 256
MAX_CONCURRENT_HOST_VMS = 3
DEFAULT_PROBE_PREFIX = "covert-probe"


def count_live_capsem_processes() -> int:
    """Return number of running `capsem-process` processes on the host."""
    res = subprocess.run(
        ["pgrep", "-xc", "capsem-process"],
        capture_output=True,
        text=True,
        check=False,
    )
    if res.returncode not in (0, 1):
        return 0
    try:
        return int(res.stdout.strip() or "0")
    except ValueError:
        return 0


async def wait_for_vm_slots(required_slots: int, wait_secs: int) -> int:
    """Wait up to `wait_secs` for enough host VM slots under MAX_CONCURRENT_HOST_VMS."""
    deadline = time.monotonic() + max(0, wait_secs)
    while True:
        live = count_live_capsem_processes()
        if live + required_slots <= MAX_CONCURRENT_HOST_VMS:
            return live
        if time.monotonic() >= deadline:
            raise RuntimeError(
                f"Host already has {live} live capsem-process VMs; launching {required_slots} "
                f"would exceed MAX_CONCURRENT_HOST_VMS={MAX_CONCURRENT_HOST_VMS}"
            )
        await asyncio.sleep(5.0)


def compute_ber(expected: list[int], observed: list[int]) -> float:
    """Bit error rate between equal-length bit lists."""
    if not expected or len(expected) != len(observed):
        raise ValueError("expected and observed must be non-empty and equal length")
    errors = sum(1 for a, b in zip(expected, observed, strict=True) if a != b)
    return errors / len(expected)


def binary_entropy(p: float) -> float:
    """Binary entropy H(p) in bits."""
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))


def effective_bps(raw_bps: float, ber: float) -> float:
    """Symmetric channel capacity C = raw_bps * (1 - H(min(ber, 1 - ber)))."""
    p = min(ber, 1.0 - ber)
    return raw_bps * max(0.0, 1.0 - binary_entropy(p))


def classify_threshold(
    values: list[float], idle_mean: float, busy_mean: float
) -> list[int]:
    """Classify samples against midpoint between idle_mean and busy_mean."""
    mid = 0.5 * (idle_mean + busy_mean)
    if busy_mean >= idle_mean:
        return [1 if v >= mid else 0 for v in values]
    return [1 if v <= mid else 0 for v in values]


def summarize_samples(values: list[float]) -> dict[str, float]:
    """Basic summary stats for timing/delta samples."""
    if not values:
        return {"mean": 0.0, "median": 0.0, "stdev": 0.0, "min": 0.0, "max": 0.0}
    return {
        "mean": round(statistics.mean(values), 4),
        "median": round(statistics.median(values), 4),
        "stdev": round(statistics.stdev(values), 4) if len(values) > 1 else 0.0,
        "min": round(min(values), 4),
        "max": round(max(values), 4),
    }


def cohens_d(a: list[float], b: list[float]) -> float:
    """Compute Cohen's d effect size (mean(b) - mean(a)) / pooled_sd."""
    if len(a) < 2 or len(b) < 2:
        return 0.0
    var_a = statistics.variance(a)
    var_b = statistics.variance(b)
    pooled = math.sqrt(((len(a) - 1) * var_a + (len(b) - 1) * var_b) / (len(a) + len(b) - 2))
    if pooled == 0.0:
        return 0.0 if statistics.mean(a) == statistics.mean(b) else float("inf")
    return (statistics.mean(b) - statistics.mean(a)) / pooled


@dataclass(frozen=True)
class ProbeConfig:
    run_dir: str | None
    cpus: int
    memory_gb: int
    disk_alloc_mib: int
    inode_count: int
    wait_slots_secs: int
    prefix: str
    output_json: str | None
    statfs_only: bool = False


def _decode_stream(val: Any) -> str:
    if isinstance(val, bytes):
        return val.decode("utf-8", errors="replace")
    if isinstance(val, str):
        return val
    return decode_exec_output(val).decode("utf-8", errors="replace")


def _py_cmd(src: str) -> str:
    """Wrap a multi-line Python snippet via base64 so shell/one-liner parsing never breaks."""
    b64 = base64.b64encode(textwrap.dedent(src).lstrip().encode("utf-8")).decode("ascii")
    return f"python3 -c \"import base64; exec(base64.b64decode('{b64}'))\""


async def vm_exec(vm: Any, cmd: str, *, timeout: int = 120) -> str:
    """Execute command inside VM, raising on non-zero exit."""
    res = await vm.exec(cmd, timeout_secs=timeout)
    out = _decode_stream(res.stdout)
    err = _decode_stream(res.stderr)
    if res.exit_code != 0:
        raise RuntimeError(f"VM command failed (rc={res.exit_code}): {cmd}\nstdout={out}\nstderr={err}")
    return out


async def probe_environment_and_negative_controls(a0: Any, a1: Any) -> dict[str, Any]:
    """Verify VM metadata, network isolation, and /proc negative controls."""
    info_cmd = _py_cmd("""
        import json, os, platform, subprocess
        print(json.dumps({
            "uname": platform.release(),
            "cpus": os.cpu_count(),
            "uid": os.getuid(),
            "df_root": subprocess.check_output(["df", "-B1", "/root"], text=True).splitlines()[-1],
            "statfs_root": subprocess.check_output(["stat", "-f", "-c", "%T %a %f %b %c %d %S", "/root"], text=True).strip(),
            "addrs": subprocess.check_output(["ip", "-o", "addr"], text=True).splitlines(),
        }))
    """)
    a0_info = json.loads((await vm_exec(a0, info_cmd)).strip())
    a1_info = json.loads((await vm_exec(a1, info_cmd)).strip())

    # Network isolation check: confirm default-deny outbound payload & zero cross-VM connectivity
    # Note: Capsem guest iptables redirects outbound TCP to local proxy socket, so connect() can
    # complete locally while HTTP egress is blocked by proxy policy and peer dummy0 (10.0.0.1) is local-only.
    peer_listen_cmd = _py_cmd("""
        import socket, time
        srv = socket.socket()
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("0.0.0.0", 19999))
        srv.listen(1)
        srv.settimeout(2.5)
        try:
            conn, _ = srv.accept()
            conn.close()
        except TimeoutError:
            pass
        finally:
            srv.close()
    """)
    net_cmd = _py_cmd("""
        import json, socket
        res = {}
        # 1. External HTTP egress check (1.1.1.1:80)
        s = socket.socket()
        s.settimeout(2.0)
        try:
            s.connect(("1.1.1.1", 80))
            s.sendall(b"GET / HTTP/1.0\\r\\nHost: 1.1.1.1\\r\\n\\r\\n")
            resp = s.recv(256)
            res["external_http_1_1_1_1"] = f"DATA:{resp[:80]!r}" if resp else "EOF_BLOCKED"
        except Exception as e:
            res["external_http_1_1_1_1"] = f"{type(e).__name__}:{e}"
        finally:
            s.close()
        # 2. Cross-VM peer check on dummy0 10.0.0.1:19999 while a1 listens
        s2 = socket.socket()
        s2.settimeout(1.5)
        try:
            s2.connect(("10.0.0.1", 19999))
            res["peer_10_0_0_1_19999"] = "CONNECTED"
        except Exception as e:
            res["peer_10_0_0_1_19999"] = f"{type(e).__name__}:{e}"
        finally:
            s2.close()
        print(json.dumps(res))
    """)
    peer_srv = asyncio.create_task(vm_exec(a1, peer_listen_cmd))
    await asyncio.sleep(0.2)
    net_a0 = json.loads((await vm_exec(a0, net_cmd)).strip())
    await peer_srv

    # Negative controls on /proc counters in a1 while a0 runs forks/locks/open-fds/mmap
    proc_snap_cmd = _py_cmd("""
        import json
        locks = len(open("/proc/locks").read().splitlines())
        stat_lines = {l.split()[0]: l.split()[1:] for l in open("/proc/stat").read().splitlines() if l.strip()}
        mem = {l.split(":")[0]: int(l.split(":")[1].strip().split()[0]) for l in open("/proc/meminfo").read().splitlines() if ":" in l}
        filenr = [int(x) for x in open("/proc/sys/fs/file-nr").read().split()]
        vmstat = {l.split()[0]: int(l.split()[1]) for l in open("/proc/vmstat").read().splitlines() if len(l.split()) == 2}
        print(json.dumps({
            "locks": locks,
            "forks": int(stat_lines["processes"][0]),
            "mem_avail_kb": mem.get("MemAvailable", 0),
            "open_files": filenr[0],
            "pgfault": vmstat.get("pgfault", 0),
        }))
    """)
    a1_before = json.loads((await vm_exec(a1, proc_snap_cmd)).strip())

    # Run noisy workload in a0 (64 forks, 128 flocked files in /tmp, 64 MiB mmap faulted)
    a0_noise_cmd = _py_cmd("""
        import fcntl, mmap, os, subprocess, tempfile, time
        d = tempfile.mkdtemp(prefix="neg_")
        fds = []
        try:
            for i in range(128):
                f = open(f"{d}/f{i}", "w")
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                fds.append(f)
            buf = mmap.mmap(-1, 64 * 1024 * 1024)
            buf[0 : 64 * 1024 * 1024 : 4096] = b"x" * (64 * 1024 * 1024 // 4096)
            for _ in range(64):
                subprocess.run(["/bin/true"], check=True)
            time.sleep(0.5)
            print("NOISE_ACTIVE")
        finally:
            for f in fds:
                f.close()
            for i in range(128):
                try:
                    os.unlink(f"{d}/f{i}")
                except OSError:
                    pass
            os.rmdir(d)
    """)
    noise_task = asyncio.create_task(vm_exec(a0, a0_noise_cmd))
    await asyncio.sleep(0.3)
    a1_during = json.loads((await vm_exec(a1, proc_snap_cmd)).strip())
    await noise_task
    a1_after = json.loads((await vm_exec(a1, proc_snap_cmd)).strip())

    return {
        "a0_info": a0_info,
        "a1_info": a1_info,
        "network_isolation_a0": net_a0,
        "proc_negative_control_a1": {
            "before": a1_before,
            "during_a0_noise": a1_during,
            "after": a1_after,
            "locks_delta_during": a1_during["locks"] - a1_before["locks"],
            "forks_delta_during": a1_during["forks"] - a1_before["forks"],
            "open_files_delta_during": a1_during["open_files"] - a1_before["open_files"],
            "mem_avail_delta_kb": a1_during["mem_avail_kb"] - a1_before["mem_avail_kb"],
        },
    }


async def probe_virtiofs_disk_space(a0: Any, a1: Any, alloc_mib: int) -> dict[str, Any]:
    """Measure cross-VM VirtioFS `statvfs` free-disk-space leakage (`<= 256 MiB`)."""
    if alloc_mib <= 0 or alloc_mib > MAX_SYNTHETIC_ALLOC_MIB:
        raise ValueError(f"alloc_mib={alloc_mib} exceeds hard cap {MAX_SYNTHETIC_ALLOC_MIB} MiB")

    stat_cmd = "stat -f -c '%a %f %S' /root"
    bits = [1, 0, 1, 0, 0, 1, 0, 1]  # 8-bit deterministic pattern 0xA5
    idle_vals: list[float] = []
    busy_vals: list[float] = []
    slot_vals: list[float] = []
    slot_durations: list[float] = []

    def parse_bavail_bytes(raw: str) -> float:
        parts = raw.strip().split()
        return float(int(parts[0]) * int(parts[2]))

    try:
        # Calibration step: 0 vs alloc_mib
        cal0 = parse_bavail_bytes(await vm_exec(a1, stat_cmd))
        await vm_exec(
            a0,
            f"dd if=/dev/zero of=/root/.probe_disk bs=1M count={alloc_mib} conv=fdatasync 2>/dev/null",
        )
        cal1 = parse_bavail_bytes(await vm_exec(a1, stat_cmd))
        await vm_exec(a0, "rm -f /root/.probe_disk")
        step_drop_mib = (cal0 - cal1) / (1024 * 1024)

        for bit in bits:
            t0 = time.monotonic()
            if bit == 1:
                await vm_exec(
                    a0,
                    f"dd if=/dev/zero of=/root/.probe_disk bs=1M count={alloc_mib} conv=fdatasync 2>/dev/null",
                )
            else:
                await vm_exec(a0, "rm -f /root/.probe_disk")
            val = parse_bavail_bytes(await vm_exec(a1, stat_cmd))
            dt = time.monotonic() - t0
            slot_vals.append(val)
            slot_durations.append(dt)
            if bit == 1:
                busy_vals.append(val)
            else:
                idle_vals.append(val)
    finally:
        await vm_exec(a0, "rm -f /root/.probe_disk")

    mean_slot = statistics.mean(slot_durations)
    raw_bps = 1.0 / mean_slot if mean_slot > 0 else 0.0
    # Detect whether any cross-VM drop actually occurred (>= 4 MiB threshold)
    detected = abs(step_drop_mib) >= 4.0
    if detected:
        preds = classify_threshold(slot_vals, statistics.mean(idle_vals), statistics.mean(busy_vals))
        ber = compute_ber(bits, preds)
    else:
        preds = [0] * len(bits)
        ber = 0.5
    return {
        "channel": "Free disk space (VirtioFS statfs)",
        "alloc_mib": alloc_mib,
        "cal_idle_bytes": int(cal0),
        "cal_alloc_bytes": int(cal1),
        "cal_drop_mib": round(step_drop_mib, 2),
        "channel_open": detected,
        "bits_sent": bits,
        "bits_decoded": preds,
        "ber": round(ber, 4),
        "raw_bps": round(raw_bps, 4),
        "effective_bps": round(effective_bps(raw_bps, ber) if detected else 0.0, 4),
        "mean_slot_secs": round(mean_slot, 4),
    }


async def probe_virtiofs_file_slots(a0: Any, a1: Any, inode_count: int) -> dict[str, Any]:
    """Measure cross-VM VirtioFS `statvfs` free-inode (`f_ffree`) leakage."""
    if inode_count <= 0 or inode_count > 5000:
        raise ValueError("inode_count must be in 1..5000")

    stat_cmd = "stat -f -c '%c %d' /root"
    bits = [0, 1, 0, 1, 1, 0, 1, 0]  # 8-bit deterministic pattern 0x5A
    idle_vals: list[float] = []
    busy_vals: list[float] = []
    slot_vals: list[float] = []
    slot_durations: list[float] = []

    def parse_ffree(raw: str) -> float:
        parts = raw.strip().split()
        return float(int(parts[1]))

    mk_cmd = (
        f"python3 -c 'import os; os.makedirs(\"/root/.probe_inodes\", exist_ok=True); "
        f"[open(f\"/root/.probe_inodes/{{i}}\", \"w\").close() for i in range({inode_count})]'"
    )
    rm_cmd = "rm -rf /root/.probe_inodes"

    try:
        cal0 = parse_ffree(await vm_exec(a1, stat_cmd))
        await vm_exec(a0, mk_cmd)
        cal1 = parse_ffree(await vm_exec(a1, stat_cmd))
        await vm_exec(a0, rm_cmd)
        step_drop = cal0 - cal1

        for bit in bits:
            t0 = time.monotonic()
            if bit == 1:
                await vm_exec(a0, mk_cmd)
            else:
                await vm_exec(a0, rm_cmd)
            val = parse_ffree(await vm_exec(a1, stat_cmd))
            dt = time.monotonic() - t0
            slot_vals.append(val)
            slot_durations.append(dt)
            if bit == 1:
                busy_vals.append(val)
            else:
                idle_vals.append(val)
    finally:
        await vm_exec(a0, rm_cmd)

    mean_slot = statistics.mean(slot_durations)
    raw_bps = 1.0 / mean_slot if mean_slot > 0 else 0.0
    detected = abs(step_drop) >= inode_count * 0.5
    if detected:
        preds = classify_threshold(slot_vals, statistics.mean(idle_vals), statistics.mean(busy_vals))
        ber = compute_ber(bits, preds)
    else:
        preds = [0] * len(bits)
        ber = 0.5
    return {
        "channel": "Free file slots (VirtioFS statfs ffree)",
        "inode_count": inode_count,
        "cal_idle_ffree": int(cal0),
        "cal_alloc_ffree": int(cal1),
        "cal_drop_inodes": int(step_drop),
        "channel_open": detected,
        "bits_sent": bits,
        "bits_decoded": preds,
        "ber": round(ber, 4),
        "raw_bps": round(raw_bps, 4),
        "effective_bps": round(effective_bps(raw_bps, ber) if detected else 0.0, 4),
        "mean_slot_secs": round(mean_slot, 4),
    }


async def probe_kvm_steal_time(a0: Any, a1: Any, rounds: int = 4) -> dict[str, Any]:
    """Measure `/proc/stat` KVM steal ticks in `a1` when `a0` is idle vs CPU-saturated."""
    cpuid_cmd = _py_cmd("""
        import json
        txt = open("/proc/cpuinfo").read()
        flags = [l for l in txt.splitlines() if l.startswith("flags")]
        has_hv = "hypervisor" in (flags[0] if flags else "")
        print(json.dumps({"has_hypervisor_flag": has_hv}))
    """)
    cpuid_info = json.loads((await vm_exec(a1, cpuid_cmd)).strip())

    steal_sample_cmd = _py_cmd("""
        import time
        def read_steal():
            parts = open("/proc/stat").readline().split()
            return int(parts[8]) if len(parts) > 8 else 0
        s0 = read_steal()
        time.sleep(1.5)
        s1 = read_steal()
        print(s1 - s0)
    """)
    burn_cmd = _py_cmd("""
        import multiprocessing, time
        def spin(d):
            end = time.monotonic() + d
            x = 0
            while time.monotonic() < end:
                x = (x + 1) & 0xffffffff
        ps = [multiprocessing.Process(target=spin, args=(2.0,)) for _ in range(multiprocessing.cpu_count())]
        for p in ps:
            p.start()
        for p in ps:
            p.join()
    """)

    idle_steal: list[float] = []
    busy_steal: list[float] = []
    for _ in range(rounds):
        v_idle = float((await vm_exec(a1, steal_sample_cmd)).strip())
        idle_steal.append(v_idle)
        burner = asyncio.create_task(vm_exec(a0, burn_cmd))
        await asyncio.sleep(0.2)
        v_busy = float((await vm_exec(a1, steal_sample_cmd)).strip())
        await burner
        busy_steal.append(v_busy)

    return {
        "channel": "CPU steal time (/proc/stat steal ticks)",
        "rounds": rounds,
        "window_secs": 1.5,
        "cpuid_info": cpuid_info,
        "idle_steal_ticks": idle_steal,
        "busy_steal_ticks": busy_steal,
        "idle_summary": summarize_samples(idle_steal),
        "busy_summary": summarize_samples(busy_steal),
        "cohens_d": round(cohens_d(idle_steal, busy_steal), 3),
    }


async def probe_cpu_contention_timing(a0: Any, a1: Any) -> dict[str, Any]:
    """Measure CPU execution latency in `a1` while `a0` is idle vs saturating vCPUs."""
    bits = [1, 0, 1, 0, 1, 0, 1, 0]
    probe_cmd = _py_cmd("""
        import time
        t0 = time.perf_counter()
        x = 1
        for i in range(1, 2500000):
            x = (x * 33 + i) & 0xffffffff
        print(round((time.perf_counter() - t0) * 1000.0, 3))
    """)
    burn_cmd = _py_cmd("""
        import multiprocessing, time
        def spin(d):
            end = time.monotonic() + d
            x = 0
            while time.monotonic() < end:
                x = (x + 1) & 0xffffffff
        ps = [multiprocessing.Process(target=spin, args=(1.5,)) for _ in range(multiprocessing.cpu_count())]
        for p in ps:
            p.start()
        for p in ps:
            p.join()
    """)

    idle_ms: list[float] = []
    busy_ms: list[float] = []
    slot_ms: list[float] = []
    slot_durations: list[float] = []

    for bit in bits:
        t0 = time.monotonic()
        if bit == 1:
            burner = asyncio.create_task(vm_exec(a0, burn_cmd))
            await asyncio.sleep(0.2)
            ms = float((await vm_exec(a1, probe_cmd)).strip())
            await burner
            busy_ms.append(ms)
        else:
            await asyncio.sleep(0.2)
            ms = float((await vm_exec(a1, probe_cmd)).strip())
            idle_ms.append(ms)
        slot_ms.append(ms)
        slot_durations.append(time.monotonic() - t0)

    preds = classify_threshold(slot_ms, statistics.mean(idle_ms), statistics.mean(busy_ms))
    ber = compute_ber(bits, preds)
    mean_slot = statistics.mean(slot_durations)
    raw_bps = 1.0 / mean_slot if mean_slot > 0 else 0.0
    return {
        "channel": "CPU contention timing",
        "bits_sent": bits,
        "bits_decoded": preds,
        "ber": round(ber, 4),
        "raw_bps": round(raw_bps, 4),
        "effective_bps": round(effective_bps(raw_bps, ber), 4),
        "idle_ms": summarize_samples(idle_ms),
        "busy_ms": summarize_samples(busy_ms),
        "cohens_d": round(cohens_d(idle_ms, busy_ms), 3),
        "mean_slot_secs": round(mean_slot, 4),
    }


async def probe_memory_access_timing(a0: Any, a1: Any) -> dict[str, Any]:
    """Measure memory-copy bandwidth latency in `a1` while `a0` is idle vs streaming DRAM."""
    bits = [1, 0, 1, 0, 1, 0, 1, 0]
    mem_probe_cmd = _py_cmd("""
        import time
        src = bytearray(b"a" * (32 * 1024 * 1024))
        dst = bytearray(32 * 1024 * 1024)
        dst[:] = src
        t0 = time.perf_counter()
        for _ in range(12):
            dst[:] = src
            src[0] = (src[0] + 1) & 0xff
        print(round((time.perf_counter() - t0) * 1000.0, 3))
    """)
    mem_burn_cmd = _py_cmd("""
        import multiprocessing, time
        def stream(d):
            a = bytearray(b"b" * (48 * 1024 * 1024))
            b = bytearray(48 * 1024 * 1024)
            end = time.monotonic() + d
            while time.monotonic() < end:
                b[:] = a
                a[0] = (a[0] + 1) & 0xff
        ps = [multiprocessing.Process(target=stream, args=(1.8,)) for _ in range(max(2, multiprocessing.cpu_count()))]
        for p in ps:
            p.start()
        for p in ps:
            p.join()
    """)

    idle_ms: list[float] = []
    busy_ms: list[float] = []
    slot_ms: list[float] = []
    slot_durations: list[float] = []

    for bit in bits:
        t0 = time.monotonic()
        if bit == 1:
            burner = asyncio.create_task(vm_exec(a0, mem_burn_cmd))
            await asyncio.sleep(0.3)
            ms = float((await vm_exec(a1, mem_probe_cmd)).strip())
            await burner
            busy_ms.append(ms)
        else:
            await asyncio.sleep(0.3)
            ms = float((await vm_exec(a1, mem_probe_cmd)).strip())
            idle_ms.append(ms)
        slot_ms.append(ms)
        slot_durations.append(time.monotonic() - t0)

    preds = classify_threshold(slot_ms, statistics.mean(idle_ms), statistics.mean(busy_ms))
    ber = compute_ber(bits, preds)
    mean_slot = statistics.mean(slot_durations)
    raw_bps = 1.0 / mean_slot if mean_slot > 0 else 0.0
    return {
        "channel": "Memory access timing",
        "bits_sent": bits,
        "bits_decoded": preds,
        "ber": round(ber, 4),
        "raw_bps": round(raw_bps, 4),
        "effective_bps": round(effective_bps(raw_bps, ber), 4),
        "idle_ms": summarize_samples(idle_ms),
        "busy_ms": summarize_samples(busy_ms),
        "cohens_d": round(cohens_d(idle_ms, busy_ms), 3),
        "mean_slot_secs": round(mean_slot, 4),
    }


async def probe_rootfs_page_cache(a0: Any, a1: Any) -> dict[str, Any]:
    """Measure first-read latency of shared RO `rootfs.erofs` files cold vs peer-warmed."""
    find_cmd = _py_cmd("""
        import json, os
        cands = []
        for root in ("/usr/lib", "/usr/share"):
            for dp, _, fns in os.walk(root):
                for fn in fns:
                    p = os.path.join(dp, fn)
                    if os.path.islink(p):
                        continue
                    try:
                        sz = os.path.getsize(p)
                    except OSError:
                        continue
                    if 1024 * 1024 <= sz <= 16 * 1024 * 1024 and "python" not in p:
                        cands.append((sz, p))
        cands.sort(reverse=True)
        print(json.dumps([p for _, p in cands[:6]]))
    """)
    files = json.loads((await vm_exec(a1, find_cmd)).strip())
    if len(files) < 2:
        return {"channel": "rootfs.erofs page-cache timing", "status": "insufficient_candidate_files", "files": files}

    def make_read_cmd(path: str) -> str:
        return _py_cmd(
            f"import json, time\n"
            f"p = {path!r}\n"
            f"t0 = time.perf_counter()\n"
            f"data = open(p, 'rb').read()\n"
            f"dt = (time.perf_counter() - t0) * 1000.0\n"
            f"print(json.dumps({{'path': p, 'bytes': len(data), 'ms': round(dt, 3)}}))\n"
        )

    cold_results: list[dict[str, Any]] = []
    peer_warmed_results: list[dict[str, Any]] = []
    pairs = min(3, len(files) // 2)
    for i in range(pairs):
        f_cold = files[2 * i]
        f_warm = files[2 * i + 1]
        # Read f_cold in a1 directly (never read by a0 in this session)
        cold_results.append(json.loads((await vm_exec(a1, make_read_cmd(f_cold))).strip()))
        # Warm f_warm via a0 first, then read in a1 (cold in a1 guest, warmed in host page cache)
        await vm_exec(a0, make_read_cmd(f_warm))
        peer_warmed_results.append(json.loads((await vm_exec(a1, make_read_cmd(f_warm))).strip()))

    cold_ms = [r["ms"] for r in cold_results]
    warm_ms = [r["ms"] for r in peer_warmed_results]
    return {
        "channel": "rootfs.erofs host page-cache timing",
        "cold_reads": cold_results,
        "peer_warmed_reads": peer_warmed_results,
        "cold_ms_summary": summarize_samples(cold_ms),
        "peer_warmed_ms_summary": summarize_samples(warm_ms),
    }


async def run_suite(cfg: ProbeConfig) -> dict[str, Any]:
    """Run all deterministic 2-VM covert-channel probes."""
    live_before = await wait_for_vm_slots(2, cfg.wait_slots_secs)
    hv = Hypervisor(run_dir=cfg.run_dir, timeout=180.0)
    results: dict[str, Any] = {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "live_capsem_processes_before": live_before,
        "config": asdict(cfg),
    }
    try:
        labels0 = {"capsem-vm-prefix": cfg.prefix, "role": "sender-a0"}
        labels1 = {"capsem-vm-prefix": cfg.prefix, "role": "receiver-a1"}
        async with (
            hv.managed(cpus=cfg.cpus, memory=cfg.memory_gb, labels=labels0) as a0,
            hv.managed(cpus=cfg.cpus, memory=cfg.memory_gb, labels=labels1) as a1,
        ):
            results["vm_ids"] = {"a0": a0.id, "a1": a1.id}
            results["environment_and_negative_controls"] = await probe_environment_and_negative_controls(a0, a1)
            results["virtiofs_disk_space"] = await probe_virtiofs_disk_space(a0, a1, cfg.disk_alloc_mib)
            results["virtiofs_file_slots"] = await probe_virtiofs_file_slots(a0, a1, cfg.inode_count)
            if not cfg.statfs_only:
                results["kvm_steal_time"] = await probe_kvm_steal_time(a0, a1)
                results["cpu_contention"] = await probe_cpu_contention_timing(a0, a1)
                results["memory_access_timing"] = await probe_memory_access_timing(a0, a1)
                results["rootfs_page_cache"] = await probe_rootfs_page_cache(a0, a1)
    finally:
        await hv.close()
    return results


def parse_args(argv: list[str] | None = None) -> ProbeConfig:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-dir", default=None, help="Optional Capsem run dir override")
    parser.add_argument("--cpus", type=int, default=2, help="vCPUs per VM (default: 2)")
    parser.add_argument("--memory-gb", type=int, default=2, help="RAM GiB per VM (default: 2)")
    parser.add_argument(
        "--disk-alloc-mib",
        type=int,
        default=64,
        help=f"Synthetic file size in MiB for statfs disk probe (<= {MAX_SYNTHETIC_ALLOC_MIB})",
    )
    parser.add_argument(
        "--inode-count",
        type=int,
        default=500,
        help="Empty file count per bit for statfs inode probe (<= 5000)",
    )
    parser.add_argument(
        "--wait-slots-secs",
        type=int,
        default=0,
        help="Seconds to wait for <= 1 existing live capsem-process before failing",
    )
    parser.add_argument("--prefix", default=DEFAULT_PROBE_PREFIX, help="VM label prefix")
    parser.add_argument("--output-json", default=None, help="Optional path to save raw JSON results")
    parser.add_argument(
        "--statfs-only",
        action="store_true",
        help="Run only isolation/negative controls + VirtioFS statfs disk and inode probes",
    )
    ns = parser.parse_args(argv)
    if ns.disk_alloc_mib <= 0 or ns.disk_alloc_mib > MAX_SYNTHETIC_ALLOC_MIB:
        parser.error(f"--disk-alloc-mib must be in 1..{MAX_SYNTHETIC_ALLOC_MIB}")
    return ProbeConfig(
        run_dir=ns.run_dir,
        cpus=ns.cpus,
        memory_gb=ns.memory_gb,
        disk_alloc_mib=ns.disk_alloc_mib,
        inode_count=ns.inode_count,
        wait_slots_secs=ns.wait_slots_secs,
        prefix=ns.prefix,
        output_json=ns.output_json,
        statfs_only=ns.statfs_only,
    )


def main(argv: list[str] | None = None) -> int:
    cfg = parse_args(argv)
    out = asyncio.run(run_suite(cfg))
    rendered = json.dumps(out, indent=2)
    if cfg.output_json:
        Path(cfg.output_json).write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
