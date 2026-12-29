# Pilot: Compiled C-ABI Lean 4 Oracle & Policy-Field Zero-Drift Codegen

This pilot evaluates a three-tier binary- and codegen-coupled Lean 4 verification architecture for Capsem's `security_engine` and `capsem-config` crates, eliminating subprocess IPC from differential `proptest!` suites and closing schema drift between Rust and Lean while keeping **zero** Lean runtime or Cargo dependencies in production Capsem binaries.

## Architecture

| Tier | Files | Purpose | Production Capsem Deps |
| :--- | :--- | :--- | :---: |
| **Tier A — Unboxed Scalar C-ABI Kernel** | `LeanCabiOracle/Ffi.lean`, `c_shim/capsem_lean_cabi.{h,c}` | 10 `@[export capsem_lean_*]` scalar decision, escalation, ask-resolution, and complexity-bound functions taking/returning only unboxed C integers (`uint8_t`, `uint16_t`, `uint32_t`, `uint64_t`) with **0** `lean_object*` heap allocations. | **0** |
| **Tier B — In-Process Differential Oracle** | `LeanCabiOracle/Ffi.lean`, `rust-bridge/src/lib.rs`, `rust-bridge/tests/cabi_differential_and_bench.rs` | Compiles `Capsem.RuleDecision` and `Capsem.CelDnfSigma` into a single test-only native library (`libcapsem_lean_cabi.so` / `.a`) invoked directly via Rust `extern "C"` FFI inside live `proptest!` suites (`RealRust(state, input) == CompiledLean(state, input)`). | **0** |
| **Tier C — Policy-Schema Zero-Drift Codegen** | `scripts/codegen_policy_fields.py`, `LeanCabiOracle/Generated/PolicyFields.lean`, `LeanCabiOracle/Proofs.lean`, `LeanCabiOracle/Audit.lean` | Deterministically generates Lean 4 enums and codecs from live `crates/capsem-config/src/` (`113` `SECURITY_EVENT_CEL_FIELDS`, `21` `security_event_type_is_known` variants, `6` `SecurityRuleAction` variants, `MAX_COMPILED_CLAUSES = 1024`, `MAX_COMPILED_ATOMS = 16384`) and enforces byte-for-byte zero drift in CI plus runtime reflection against compiled `capsem-config`. | **0** |

## Verification & Benchmark Results (`./pilots/lean-cabi-oracle/scripts/check.sh`)

All 6 stages pass end-to-end against unmodified Capsem `upstream-main` (`c1018eacb`, `rustc 1.97.1`) with **0 discrepancies** and **0 skipped tests**:

| Stage | Scope | Observed Result |
| :---: | :--- | :--- |
| **1. Tier C Drift & Mutants** | `codegen_policy_fields.py --check` + 3 negative drift mutants (`D1` added field, `D2` renamed field, `D3` changed `MAX_COMPILED_CLAUSES`) | **Byte-for-byte match** (`113` fields, `21` events, `6` actions, `11` namespaces); **`3/3` drift mutants rejected** |
| **2. Proof Gates & Dual Toolchain** | `check_lean_proof_gates.py` (`scan`, `nonvac`, `axioms`) + cold builds on `v4.36.0` & `v4.33.1` + `leanexport` + `nanoda_bin` replay | **`29/29`** `.lean` files clean; **`24/24`** theorems audited (`propext`, `Classical.choice`, `Quot.sound` only); **`v4.36.0`** (`33.23s`) & **`v4.33.1`** (`39.63s`) green; **`nanoda_bin`**: `Checked 3907 declarations with no errors` |
| **3. Native C-ABI Build** | `scripts/build_cabi_lib.sh` (`-O3 -fPIC`, linked against `libleanshared.so`) | `libcapsem_lean_cabi.so` (`1.04 MB`), `libcapsem_lean_cabi.a` (`1.21 MB`) |
| **4. Production Capsem Hygiene** | `git diff` on production `Cargo.toml` / `Cargo.lock` | **`0` lines changed** in production Capsem |
| **5. Live Rust FFI Differential & Benchmarks** | `cargo clippy --all-targets -- -D warnings` + `cargo test --release` (`Tier A`, `Tier B 30k + 11k`, `Tier C 113-field reflection`, `5/5` mutants, head-to-head benchmark) | **`5/5` passed** (`0` failed, `0` ignored, `9.85s`); **`0` discrepancies** across `41,000` live `proptest!` cases + `41,000` benchmarked cross-checks; `5/5` mutants killed |
| **6. Secondary `v4.33.1` Link Check** | `build_cabi_lib.sh --toolchain leanprover/lean4:v4.33.1` + `nm -D` export check | `libcapsem_lean_cabi.so` (`1.05 MB`) linked cleanly with all C-ABI symbols exported |

### Head-to-Head Latency & Throughput (Release Build, Identical Deterministic Corpora)

Every benchmarked query cross-checked C-ABI output against the persistent subprocess oracle output byte-for-byte (`0` discrepancies across all `41,000` queries):

| Workload | Persistent Subprocess (`lean_oracle` / `cel_oracle`) | Compiled C-ABI Wire-Identical | Compiled C-ABI Direct / Tier A Scalar | Speedup vs. Persistent Subprocess |
| :--- | :---: | :---: | :---: | :---: |
| **`RuleDecision` (`30,000` queries: 10k boundary + 10k merge + 10k ask)** | `721.36 ms` (`24.05 us/q`) | `70.84 ms` (`2.36 us/q`) | — | **`10.18x`** |
| **`RuleDecision` Tier A Scalar (`20,000` merge + ask queries)** | `~480.9 ms` (`24.05 us/q`) | — | `2.018 ms` (`100.91 ns/q`) | **`238.3x`** |
| **`CEL + Sigma` (`11,000` queries: 10k CEL + 1k Sigma)** | `2,124.48 ms` (`193.13 us/q`) | `1,557.94 ms` (`141.63 us/q`) | `1,487.43 ms` (`135.22 us/q`) | **`1.36x` (wire) / `1.43x` (direct)** |
| **Tier A Scalar Microbench (`2,000,000` calls)** | `2.91 ms` cold spawn / `24.05 us` piped | — | **`38.63 ns/call`** (`0` heap allocs) | **`~623x` vs. piped / `~75,300x` vs. cold spawn** |

### Why Speedup Differs Between `RuleDecision` (`10.2x`–`238x`) and `CEL + Sigma` (`1.43x`)

- **IPC-dominated vs. compute-dominated specs:** `RuleDecision` executes in `~2.36 us` per structured query (`~100 ns` as Tier A scalars), so stdio pipe round-trips (`~21.7 us/query`) accounted for **`~90%`** of subprocess runtime; eliminating IPC yields an immediate **`10.18x`** speedup with zero protocol changes and **`238.3x`** with unboxed Tier A scalars.
- By contrast, `CelDnfSigma.Spec` performs recursive `List Char` parsing and DNF cross-product expansion inside Lean (`~135 us/query`), so eliminating `~58 us/query` of stdio pipe and escaping overhead yields **`1.43x`**. Optimizing `CelDnfSigma`'s Lean string scanner (`String.Pos` slices instead of `List Char`) is now the primary lever if sub-10 us CEL oracle throughput is needed.

## Reproducing

```bash
# Full 6-stage C-ABI oracle, drift codegen, dual-toolchain, and benchmark gate
./pilots/lean-cabi-oracle/scripts/check.sh

# Repo-wide dual-toolchain (v4.36.0 + v4.33.1), proof gates, and Nanoda kernel replay
./scripts/check_lean_g3_compat.sh
```
