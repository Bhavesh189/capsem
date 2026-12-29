# Remaining Capsem Pilot Candidate Probes

Track-style executable verification probes for the remaining Capsem pilot candidates beyond Wave 1 (`C-01`, `C-04`, `C-08`) and beyond Track 3's DNS fuzz-lift + `DomainMatcher` probe, pinned to `google/capsem` `upstream-main = c1018eacbcfb`:

- **`c05-dns-egress/` (C-05 delta beyond Track 3)**:
  - `dns_egress_verus.rs` — Verus `0.2026.11.21` proof of `build_redirect_response` cross-family IPv4/IPv6 filtering, complete DNS egress mediation ordering (`FormErr` -> `security_allowed` -> `private`/`bogus` -> `redirect` -> `DnsAnswerCache` -> `InFlightLookups` -> upstream UDP), policy-tightening non-staleness, `SERVFAIL` non-caching, and 3 seeded mutants (`MV1–MV3`).
  - `kani-egress/` — Kani `0.68.0` bounded harnesses (`kani::cover!` non-vacuity satisfied) for `filter_redirect_answers`, `DnsRedirect` trailing-dot equivalence, and `capsem-agent/src/dns_proxy/wire.rs::Question::is_answered_by`, plus 2 seeded mutants (`MK1–MK2`).
- **`c06-mitm-decompression/` (C-06 MITM decompression & `B2a`/`B2b`)**:
  - `decompression_verus.rs` — Verus `0.2026.11.21` state-machine proofs for `cap_decoded`, constructive **Live Bug `B2b`** OOM/quadratic-scan witness (`header_buf` > `64 KiB` with `total_out == 0`) + bounded-cursor repair, constructive **Live Bug `B2a`** multi-member truncation witness + trailer-reset repair, and 3 seeded mutants (`MV4–MV6`).
  - `kani-probe/` — Kani `0.68.0` harnesses on verbatim `parse_gzip_header` (bounds & panic-freedom across `FEXTRA`/`FNAME`/`FCOMMENT`/`FHCRC`) and `cap_decoded`, plus 2 seeded mutants (`MK3–MK4`).
- **`c07-vsock-control/` (C-07 `host_state.rs` + vsock replay & `B5`)**:
  - `vsock_control_verus.rs` — Verus `0.2026.11.21` proofs of the 8-state `HostState` DAG + `Stopped` sink, `validate_host_msg`/`validate_guest_msg` phase isolation, constructive **Live Bug `B5`** witness at `4096` entries (`admit_unfixed_clear` wiping `id = 4095`), repaired FIFO `exec_done` ring + no-drop `pending_responses` backpressure, and 3 seeded mutants (`MV7–MV9`).
  - `kani-host-state/` — Kani `0.68.0` exhaustive symbolic checks over all `8` `HostState` variants × `15` `HostToGuest` / `10` `GuestToHost` tags, plus seeded mutant (`MK5`).
- **`live-capsem-bridge/`**: Cargo integration test suite linking directly to unmodified `capsem-core` & `capsem-proto` (`c1018eacb`), verifying live C-05 redirect filtering/trailing-dot behavior, reproducing live **`B2a`** and **`B2b`** against verbatim `DecompressionHook`, and validating live `HostStateMachine` + `B5` `4096`-`.clear()` vs. FIFO ring.
- **`REPORT.md`**: Empirical measurements, live bug witnesses, and full `c1018eacb`-grounded remainder triage (`C-02`, `C-03`, `C-09`, `C-10`, `S-11`, `S-12`).

## Quick Run

```bash
./probes/remaining-candidates/scripts/check.sh
```
