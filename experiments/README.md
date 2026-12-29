# Verified Agent Sandboxes (`verified-agent-sandboxes`)

Formal verification artifacts, executable proof pilots, empirical prover probes, and Rust hardening patches for [Capsem](https://github.com/google/capsem), Google's Rust microVM sandbox for AI agents.

## Repository Layout

```text
verified-agent-sandboxes/
├── LICENSE                              # Apache License 2.0
├── starter-rule-decision/               # Week-1 starter spec: Pure Lean 4, Charon+Aeneas rust-slice, Verus slice & check.sh
├── pilots/                              # Full-scale Wave 1 Capsem verification pilots
│   ├── cel-dnf-sigma/                   # C-01: Lean 4 (15 thms) + compiled Aeneas (7 thms) + Z3 QF_S + 11k live proptest! & Sigma B1 patch
│   ├── virtiofs-contained-fsmonitor/    # C-08: Verus ContainedDir + FuseProcessor (B4) + FsMonitor CORE liveness, 7/7 mutants & proptest!
│   ├── credential-broker-grants/        # C-04: Verus (135 verified, 48-LoC TCB) + Kani (18 covers) GrantAuthority, host/provider injection & B3a–B3e
│   ├── verus-keep-ghost/                # Zero-dep #[cfg_attr(verus_keep_ghost, ...)] Verus contracts, dual_spec, allowlist + proptest! & live Capsem patch
│   ├── lean-cabi-oracle/                # Compiled C-ABI Lean 4 oracle (Tier A/B FFI, 10x–238x speedup) + 113-field capsem-config zero-drift codegen (Tier C)
│   ├── capsem-network-switch/           # Zero-TCB Verus (72 verified) + Kani (4 harnesses, 16 covers) + 8,192 proptest! pilot on capsem-network/router L2 switch
│   ├── capsem-ledger/                   # Zero-TCB Verus (75 verified) + Kani (5 harnesses, 21 covers) + 12,288 proptest! pilot on capsem-ledger & ledger_control
│   ├── rule-emission-functional-core/   # Zero-TCB Verus (18 verified) + Kani (2 harnesses, 7 covers) + proptest! + live cargo-verus functional-core pilot on plan_rule_rows
│   ├── virtiofs-budgets/                # Zero-TCB Verus (98 verified) + Kani (6 harnesses, 31 covers) + 18 mutants + 20,480 proptest! pilot on v0.8.0 VirtioFS SpaceGate, 64 MiB dir_listing & 2 GiB inode_table budgets
│   └── z3-policy-linter/                # Offline Z3 QF_S dead-rule, enforcement-shadowing, corp_locked & Sigma fail-open policy linter + Rust parity harness
└── probes/                              # Empirical verification probes & shootout tracks
    ├── type-system-frontier/            # Track 1: Rust type-system-first hardening (Ask{ask_id}, sealed priorities, ContainedDir) & 5 patches
    ├── aeneas-stress-test/              # Track 2: Compiled Aeneas RuleDecisionCore + shared mathlib4 cache + 89-fn capsem-config census
    ├── verus-kani-shootout/             # Track 3: Verus & Kani shootout on DNS, ContainedDir (B4), and credential_broker (B3)
    ├── alternatives-shootout/           # Track 4: Z3 QF_S (B1 + RT4), Pure Lean 4 + 10k proptest! live bridge & Flux/Velvet/Creusot audit
    ├── remaining-candidates/            # Remaining pilot probes: C-05 DNS egress delta, C-06 MITM decompression (B2), C-07 vsock control (B5)
    └── covert-channels/                 # Deterministic 2-VM covert-channel probe suite & multi-VM Inspect AI SandboxEnvironment adapter
```

## Target Capsem Commits

On `scratch/67a877c4`, this `experiments/` directory sits on top of Capsem `main` `39d14c26fc9694` (2026-12-29), whereas the individual pilots and probes were authored against earlier Capsem commits. Running a pilot against a newer Capsem checkout (including this branch's own `crates/` tree) can therefore produce different patch, pin, or grounding results from the pilot's report; point `CAPSEM_ROOT` / `CAPSEM_GIT_REPO` at a checkout of the target commit below to reproduce a pilot's baseline verbatim.

Note: `git diff v0.7.2..c1018eacbcfb -- crates/` is empty, so `c1018eacbcfb` (2026-11-02) is identical under `crates/` to release `v0.7.2` (`f2b2a6d9b28d`, 2026-10-31).

| Suite | Target Capsem Commit | Notes vs. `v0.8.0` (`4b8d4aed3351`) & `39d14c26fc9694` |
| :--- | :--- | :--- |
| `starter-rule-decision/` | `c1018eacbcfb` (`v0.7.2`-equiv.) | `rule_decision.rs` is unchanged through `v0.8.0` and `39d14c26fc9694`. |
| `pilots/capsem-network-switch/` | `c1018eacbcfb` (`v0.7.2`-equiv.) | Passes unchanged on `v0.8.0`; all 3 modeled switch files are unchanged through `39d14c26fc9694`. |
| `pilots/verus-keep-ghost/` | `c1018eacbcfb` (`v0.7.2`-equiv.) | Passes unchanged on `v0.8.0`; `condition.rs` changed post-`v0.8.0` before `39d14c26fc9694` (`rule_decision.rs` unchanged). |
| `pilots/cel-dnf-sigma/` | `c1018eacbcfb` (`v0.7.2`-equiv.) | Stages 1–7 pass on `v0.8.0`; Stage 8 B1 patch conflicts on `security_rule_profile/tests.rs` tail (`check.sh` defaults Stage 8 to `c1018eacbcfb`). |
| `pilots/lean-cabi-oracle/` | `c1018eacbcfb` (`v0.7.2`-equiv.) | Needs mechanical schema regeneration on `v0.8.0` (`SECURITY_EVENT_CEL_FIELDS` grew `113 -> 115`: `+ip.public`, `+mcp.tool_call.definition`). |
| `pilots/z3-policy-linter/` | `c1018eacbcfb` (`v0.7.2`-equiv.) | Target changed on `v0.8.0` (`+2` CEL fields, transitive `.domains` corp locks in `resolver.rs`, `MANAGED_PERMISSION_PRIORITY`). |
| `pilots/capsem-ledger/` | `c1018eacbcfb` (`v0.7.2`-equiv.) | Target changed on `v0.8.0` (`DenialObserved` tag 106, proto `v4 -> v17`, `trusted_metadata`). |
| `pilots/credential-broker-grants/` | `c1018eacbcfb` (`v0.7.2`-equiv.) | Target redesigned on `v0.8.0` (`HttpCredentialAuthority`; `.env` brokering removed). |
| `pilots/rule-emission-functional-core/` | `c1018eacbcfb` (`v0.7.2`-equiv.) | Target changed on `v0.8.0` (`supplemental_evidence_write`, `rusqlite 0.41`, patch context). |
| `pilots/virtiofs-contained-fsmonitor/` | `c1018eacbcfb` (`v0.7.2`-equiv.) | Target changed on `v0.8.0` (`SpaceGate`, 2 GiB `InodeTable`, `.env` brokering removed from `fs_monitor.rs`). |
| `pilots/virtiofs-budgets/` | `6d4508018aad` (2026-12-27, post-`v0.8.0`) | Upstream `4896b6675c39` (2026-12-28, in `39d14c26fc9694`) fixed the directory-rename budget bypass this pilot reproduces; the `InodeTable::restore` checkpoint-restore bypass remains present at `39d14c26fc9694`. On exact `v0.8.0`, all 6 `proptest!` suites pass while 5/12 whole-file SHA-256 pins differ from `6d4508018aad`. |
| `probes/{type-system-frontier,aeneas-stress-test,verus-kani-shootout,alternatives-shootout,remaining-candidates}/` | `c1018eacbcfb` (2026-11-02; early reports also cite `e4ff44402aed`, 2026-11-04) | Written against the `v0.7.2` crate baseline; `type-system-frontier` and `remaining-candidates` pin `c1018eacbcfb` in `check.sh`. |
| `probes/covert-channels/` | `v0.7.x` and `v0.8.0` (`6d4508018aad`) | Live 2-VM probe; see `probes/covert-channels/README.md` for `v0.8.0`+ `settings.toml` configuration notes. |

## Quick Verification

Each pilot and probe ships a self-contained reproducible gate (`scripts/check.sh`) that resolves a sibling `../capsem` checkout (or `$CAPSEM_ROOT` / `$CAPSEM_REPO`) and keeps build caches on disk under `~/.cache/fv-tools/` or `~/.cache/fv-pilots/` without modifying the sibling `capsem` tree:

```bash
# Dual-toolchain (v4.36.0 + v4.33.1), module-system, nanoda/comparator & mutant check
./scripts/check_lean_g3_compat.sh

# Starter spec (Lean 4 + mutants; add --all for Aeneas + Verus)
./starter-rule-decision/scripts/check.sh --lean-only

# Full Wave 1 pilots
./pilots/cel-dnf-sigma/scripts/check.sh
./pilots/virtiofs-contained-fsmonitor/scripts/check.sh
./pilots/credential-broker-grants/scripts/check.sh
./pilots/verus-keep-ghost/scripts/check.sh
./pilots/lean-cabi-oracle/scripts/check.sh
./pilots/capsem-network-switch/scripts/check.sh
./pilots/capsem-ledger/scripts/check.sh
./pilots/rule-emission-functional-core/scripts/check.sh
./pilots/virtiofs-budgets/scripts/check.sh
./pilots/z3-policy-linter/scripts/check.sh

# Empirical probes
./probes/type-system-frontier/scripts/check.sh
./probes/aeneas-stress-test/scripts/check.sh
./probes/verus-kani-shootout/scripts/check.sh
./probes/alternatives-shootout/scripts/check.sh
./probes/remaining-candidates/scripts/check.sh
./probes/covert-channels/scripts/check.sh
```

## Scope & Boundary

This repository contains only formal specifications, proofs, verification harnesses, probes, and open-source Capsem patches. Internal research notes, meeting transcripts, and funding/planning documents remain outside this repository.
