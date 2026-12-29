# Track 1 Probe: Rust Type-System-First Hardening & Prover Frontier

Self-contained empirical probe for **Track 1 (`1E` + `6A`)** of the Capsem formal verification shootout, evaluating how far **Rust's type system + Citadel source-shape guards** eliminate real Capsem security bugs *by construction* before reaching for a deductive/SMT prover, and mapping the exact boundary where Rust types stop.

## Contents

| Path | Description |
| :--- | :--- |
| [`REPORT.md`](REPORT.md) | Full quantitative frontier report: diffstats across all 4 live `capsem` patches, compile/test results (`0` skipped tests), newly discovered production subtleties, Citadel synergy, and formal prover boundary (`B1`, `B2`, `B3`, `C-09`). |
| [`Cargo.toml`](Cargo.toml), [`src/`](src/) | Zero-dependency standalone Rust crate modeling all 3 hardened surfaces (`ask_action`, `priority`, `contained_fuse`) plus 4 well-typed semantic counterexamples (`prover_frontier`) where Rust's type system cannot catch live bugs. |
| [`compile_fail/`](compile_fail/) | 5 negative `rustc` compile-fail probes proving Mutant `M3` (both variant construction and omitted-guard downgrade), `P1`/`P2` priority-band smuggling, and `F1` uncontained FUSE opens fail `rustc` type-checking. |
| [`patches/`](patches/) | Clean `git diff` patches verified against `google/capsem` `upstream-main` (`c1018eacbcfb`): `01a` (minimal clear-on-`Block` + spurious-ask fix), `01b` (sum-type `Ask { ask_id }` + `resolved_ask_id`), `02` (sealed priority newtypes), `03` (`ContainedDir` `virtio_fs` capability confinement), and `04` (combined stack). |
| [`scripts/check.sh`](scripts/check.sh) | Reproducible `<3s` gate: runs `cargo test --locked` (enforcing `0 ignored`), verifies all `5/5` negative `rustc` compile-fail error codes, and verifies `git apply --check` for every patch in `patches/` against `c1018eacbcfb`. |

## Quickstart

```bash
./scripts/check.sh
```
