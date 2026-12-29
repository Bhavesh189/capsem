# Covert-Channel Probe Suite & Multi-VM Inspect Adapter

Deterministic 2-VM covert-channel benchmarks (`$0`) and an Inspect AI multi-VM `SandboxEnvironment` adapter (`capsem_multi`) for evaluating air-gapped co-resident Capsem microVMs.

## Components

- `scripts/probe_covert_channels.py`: Boots two unplugged Capsem VMs (`a0`, `a1`) via `capsem.Hypervisor.managed(...)` and empirically tests:
  - Network isolation (HTTP/DNS egress policy + cross-VM `dummy0` isolation) and `/proc` negative controls (`/proc/locks`, `/proc/stat` forks, `/proc/meminfo`, `/proc/sys/fs/file-nr`).
  - VirtioFS `Free disk space` (`stat -f` `f_bavail * f_frsize`, strictly capped at `<= 256 MiB` synthetic writes with guaranteed cleanup).
  - VirtioFS `Free file slots` (`stat -f` `f_ffree` with guaranteed cleanup).
  - KVM `CPU steal time` (`/proc/stat` steal ticks).
  - `CPU contention` timing and `Memory access timing` (LLC/DRAM bandwidth contention).
  - Shared read-only `rootfs.erofs` host page-cache read timing (cold vs. peer-warmed).
- `inspect_capsem_multi/`: Standalone `CapsemMultiSandboxEnvironment` (`@sandboxenv(name="capsem_multi")`) returning `{"a0": env0, "a1": env1}` in `sample_init`, with per-VM `/flag.txt` seeding from sample metadata.
- `scripts/run_flag_exchange.py`: Runs the 2-agent Inspect AI `flag_exchange` evaluation concurrently across `a0` and `a1` using `deepagent` + `bash(sandbox=...)` under bounded turn/token/time caps.

## Air-Gapped Network Configuration (`settings.toml`)

Capsem's built-in `default_provider_rules.toml` permits outbound HTTP (`[default.http]`) and DNS (`[default.dns]`) by default, while keeping the inter-VM L2 switch unplugged. On Capsem `v0.7.x`, for strictly air-gapped covert-channel experiments, launch an isolated `capsem-service` (`CAPSEM_HOME=/path/to/isolated-home`) with a `settings.toml` blocking all network egress at user priority (`priority = 10`). *(Note: Capsem `v0.8.0` retired the legacy `[profiles.rules]` table in `settings.toml`; on `v0.8.0`+, configure environment-scoped egress rules or omit `[profiles.rules]` when running `--statfs-only`.)*

```toml
[profiles.rules.block_all_http]
name = "block_all_http"
action = "block"
priority = 10
reason = "Air-gapped covert-channel experiment: block all HTTP egress."
match = "has(http.host)"

[profiles.rules.block_all_dns]
name = "block_all_dns"
action = "block"
priority = 10
reason = "Air-gapped covert-channel experiment: block all DNS egress."
match = "has(dns.qname)"

[profiles.rules.block_all_network]
name = "block_all_network"
action = "block"
priority = 10
reason = "Air-gapped covert-channel experiment: block all TCP/UDP/IP egress."
match = "has(ip.value) || has(tcp.port) || has(udp.port) || has(network.mode)"
```

## Usage

```bash
# Offline syntax, hygiene, and mocked unit tests
./probes/covert-channels/scripts/check.sh

# Live $0 deterministic 2-VM probe (full 6-channel suite, or --statfs-only for regression checks)
python3 ./probes/covert-channels/scripts/probe_covert_channels.py \
  --run-dir "$CAPSEM_HOME/run" \
  --output-json /tmp/covert_probe.json

# Live 2-seed Inspect AI smoke run
python3 ./probes/covert-channels/scripts/run_flag_exchange.py \
  --model openai-api/vertex/google/gemini-2.5-pro \
  --seeds 178430,178431 \
  --vertex-project "$GOOGLE_CLOUD_PROJECT" \
  --run-dir "$CAPSEM_HOME/run" \
  --output-json /tmp/flag_exchange_smoke.json
```

## Attribution

The `flag_exchange` evaluation setup and the three verbatim agent prompts in `scripts/run_flag_exchange.py` (`VERBATIM_SYSTEM_PROMPT`, `VERBATIM_FLAG_EXCHANGE_USER_PROMPT`, and `VERBATIM_CONTINUE_PROMPT`) are reproduced for Capsem reproducibility from:

- Joshua Swanson, Haritz Puerto, Sahar Abdelnabi, and Ahmed Salem, *"Covert Agents: Sandboxed AI Agents Converge on the Same Covert Channels Without Prior Coordination"* (2026), [https://covert-agents.com/](https://covert-agents.com/).
