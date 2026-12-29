# Track 3: Verus & Kani Empirical Shootout

Head-to-head empirical evaluation of **Kani `0.68.0` (CBMC `6.11.0`)** and **Verus `0.2026.11.21` (bundled Z3 `4.16.0`)** on Capsem's real escape and wire-format surfaces where Aeneas + Lean 4 encounters structural friction (`google/capsem` pinned to `upstream-main = c1018eacbcfb` / local `main = e4ff44402aed`).

## Layout

- `kani-dns/` — Kani `0.68.0` lift of all 4 `crates/capsem-core/fuzz/fuzz_targets/*.rs` harnesses (`parse_query`, `build_nxdomain`, `build_servfail`, `round_trip`) plus `net/policy.rs::DomainMatcher`, with `kani::cover!` non-vacuity checks, `hickory-proto 0.26.3` compatibility probe (`--features hickory-probe`), `cargo test` equivalence checks, and seeded mutants.
- `verus-contained/` — Verus `0.2026.11.21` capability-confinement proof over `ContainedDir` (`openat`/`O_NOFOLLOW` + post-open `fstat`) under a concurrent adversarial mutator vs. `FuseProcessor::do_open`'s path-based `canonicalize()` TOCTOU window (Live Bug `B4`), with all trusted POSIX syscall specs isolated in `syscall_tcb.rs` (`79` LoC `<= 80` LoC, `0` unapproved `assume`/`external_body` in `contained_proof.rs`).
- `credential-broker/` — Side-by-side **Kani** (`kani-probe/`) and **Verus** (`verus-probe/`) verification of `host_is_or_under` label-boundary non-spoofing and `percent_decode` / `redact_observed_credentials_in_text` round-trip soundness, mechanically surfacing **Live Bug `B3`** (lowercase `%2f`, `+`-as-space, over-encoded `%61`/`%35`, and Kani's automatically discovered trailing-incomplete-escape `%1` bypass) and verifying the repaired decoder-based redactor.
- `scripts/check.sh` — Reproducible end-to-end verification, TCB hygiene audit, `kani::cover!` non-vacuity check, live bug catch (`B3`, `B4`), and seeded mutant kill gate.
- `REPORT.md` — Full empirical measurements (wall times, CBMC unwind bounds, Verus Z3 rlimits, disk footprints, bug/mutant kills, and ergonomics vs. Aeneas + Lean 4).

## Quick Run

```bash
./probes/verus-kani-shootout/scripts/check.sh
```
