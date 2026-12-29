# Full Pilot C-04 Report: Credential Broker Provider-Bound Injection, Query Redaction (`B3a`–`B3e`), and `GrantAuthority` Admission

*Prepared 2026-11-27 ET (Wave 1 Pilot C-04). Verified end-to-end on a 16-core x86\_64 Linux runner against `google/capsem` `upstream-main` (`c1018eacbcfb1de12aaadb56b1a388d107ef074d`) + [`patches/01-credential-broker-b3-query-redaction.patch`](patches/01-credential-broker-b3-query-redaction.patch) using **Verus `0.2026.11.21.2c79db6`** (bundled **Z3 `4.16.0`**, Rust `1.100.0`), **Kani `0.68.0`** (**CBMC `6.11.0`**), and **Cargo / `rustc 1.97.1`** (`proptest 1`).*

---

## 1. Executive Summary & Headline Metrics

Pilot **C-04** scales formal verification across Capsem's **`1,370`-LoC host credential brokering and OAuth capability admission subsystem** (`capsem-core` + `capsem-credentials`):

1. **Slice 4A — Stateful `GrantAuthority`, OAuth Generation Freshness & `CredentialGrantAdmission` (`499` prod LoC — [`verus/grant_authority.rs`](verus/grant_authority.rs), [`verus/security_admission.rs`](verus/security_admission.rs), [`kani-harnesses/src/lib.rs`](kani-harnesses/src/lib.rs))**:
   - Proves 48-byte `(session, ownership, runtime)` identity-triple non-zero construction and strict isolation (`theorem_identity_triple_isolation`), capacity bounds (`grants.len() <= max_grants` after expired eviction), lifetime bounds (`0 < lifetime <= max_lifetime`), and OAuth scope subset monotonicity (`grant.scopes ⊆ authorization.granted_scopes`).
   - Proves **monotonic OAuth `generation` consent freshness** (`theorem_oauth_refresh_vs_reconnect_freshness`): access-token refresh (`revision + 1`, `generation` preserved) keeps active grants valid, whereas OAuth re-authorization (`reconnect` $\to$ `generation + 1`), `disconnect`, or scope narrowing immediately invalidates every prior grant.
   - Proves **two-phase async `with_token` Lock-1 $\to$ `access(now).await` $\to$ Lock-2 safety** (`theorem_with_token_inflight_revocation_safety`): any concurrent `revoke`, `detach(Preserve|Revoke)`, `rebind` (`alloc_nonce` / `Arc::ptr_eq`), policy flip, clock expiry (`checked_now = max(now, clock)`), or OAuth disconnect occurring while token refresh is in flight causes Lock 2 to deny before `use_token` can execute.
   - Proves **scoped lifecycle fencing** (`preserve_runtime`, `revoke`) and **single-use `rebind` handle rotation** (atomically invalidating `old_handle` and requiring `!active`, identical `(session, ownership)`, and a distinct `runtime`).
   - Proves `security_engine::CredentialGrantAdmission` enforces **dual-snapshot intersection** (`current.admits(cap) && applied.admits(cap)`), `SecurityPluginMode::Rewrite`, and **full-capability value equality** (`theorem_capability_id_reuse_non_escalation`, blocking profile-local capability ID reuse with broader scopes or extra targets).
2. **Slice 4B — Unbounded `host_is_or_under` & Provider-Bound `credential_broker` Injection (`credential_broker.rs` — [`verus/broker_injection.rs`](verus/broker_injection.rs), [`kani-harnesses/src/lib.rs`](kani-harnesses/src/lib.rs))**:
   - Proves unbounded DNS label-boundary non-spoofing (`theorem_host_non_spoofing_unbounded`, `theorem_host_rejects_empty_labels`) rejecting `evil-openai.com`, `openai.com.evil.example`, `.openai.com`, `a..openai.com`, and `openai.com..` while accepting single-dot FQDNs (`API.OPENAI.COM.`).
   - Proves **provider-bound non-exfiltration** (`theorem_provider_bound_non_exfiltration`): a `credential:blake3:<hash>` token owned by provider $P$ is dereferenced to plaintext in HTTP headers or query parameters **only if** `credential_provider_for_request(domain, ai_provider) == Some(P)` — unconditionally rejecting `ProviderKind::Ollama`, `ProviderKind::Unknown`, unbound hosts, lookalike domains, and cross-provider requests.
3. **Slice 4C — Complete `percent_decode` vs. Redaction Soundness (`B3a`–`B3e`) & Upstream Patch (`credential_broker.rs` — [`verus/query_redaction_b3.rs`](verus/query_redaction_b3.rs), [`patches/01-credential-broker-b3-query-redaction.patch`](patches/01-credential-broker-b3-query-redaction.patch))**:
   - Mechanically proves **4 production-length (`>= 12` byte) Live Bug `B3` leak witnesses** (`B3a` lowercase `%2f`, `B3b` `+`-as-space, `B3c` over-encoded `%73` = `'s'`, `B3d` trailing incomplete `%1`) and reproduces all 4 live against unmodified `capsem-core::credential_broker` on OAuth `/token` form-urlencoded POST bodies.
   - **New Kani discovery (`B3e`)**: Symbolic checking in `kani_b3_span_redactor_complete` caught a subtle **hex-escape mid-token desynchronization hazard** (`wire = b"%2626"` where `%26 = '&'` and `secret = b"26"`): advancing `pos += 1` on a failed prefix match steps into the hex nibbles of `%26`, splitting `%26` into an orphan `'%'`! Advancing by atomic wire tokens (`step_wire_token`: `3` bytes across valid `%HH`, `1` byte otherwise) closed `B3e` across Verus, Kani, and [`01-credential-broker-b3-query-redaction.patch`](patches/01-credential-broker-b3-query-redaction.patch).

### Measured Live Gate Results (`./scripts/check.sh`)

| Gate Stage | Artifact / Target | Measured Result | Latency |
| :--- | :--- | :--- | ---: |
| **`[1/6]` TCB & Hygiene Audit** | [`verus/crypto_tcb.rs`](verus/crypto_tcb.rs) + `6` untrusted Verus modules (`3,880` LoC) | **`48` LoC TCB** (`<= 80` limit, `3` contracts); **`0` `assume`/`admit`/`external_body`/`unsafe`** outside TCB | `< 0.1 s` |
| **`[2/6]` Verus `0.2026.11.21` Proofs** | [`verus/main.rs`](verus/main.rs) (Slices `4A` + `4B` + `4C`) | **`135 verified, 0 errors`** (`23,220,444` Z3 rlimit across 6 threads) | **`3.9–7.2 s`** (`2.3–4.5 s` verify-crate) |
| **`[3/6]` Kani `0.68.0` Suite** | [`kani-harnesses/src/lib.rs`](kani-harnesses/src/lib.rs) (`5` positive + `1` auto `B3/B3d` catch) | **`5 / 5` harnesses VERIFIED**, **`18 / 18` `kani::cover!` `SATISFIED`** (`0` `UNSATISFIABLE`) + auto `B3/B3d` catch (`4.1 s`) | **`~47–65 s`** parallel |
| **`[4/6]` Multi-Layer Mutant Gate** | `M1`–`M8` (Verus) + `KM1`–`KM4` (Kani) + `SM1`–`SM4` (live Capsem source) | **`8 / 8` Verus + `4 / 4` Kani + `4 / 4` live source mutants killed (`100%`)** | `~55 s` |
| **`[5/6]` Live `proptest!` Grounding** | [`rust-grounding/src/lib.rs`](rust-grounding/src/lib.rs) vs. unmodified `upstream-main` | **`6 / 6` tests passed, `0` skipped** (**`1,600` randomized `proptest!` traces/cases** + live `B3a–B3d` repro + `3` SHA-256 pins) | **`14.62 s`** test exec |
| **`[6/6]` Patched Capsem + Citadel** | Detached `c1018eacbcfb` worktree + `01-credential-broker-b3-query-redaction.patch` | `git apply --check` clean + **`grants` (`15/15`) + `credential_broker` (`37/37`) + `credential_grants` (`2/2`) + Citadel (`2/2`)**, **`0` skipped** | **`~1.5 s`** test exec |

---

## 2. Architecture, Audited `48`-LoC TCB & Spec/Proof Separation

```text
pilots/credential-broker-grants/
├── REPORT.md                                          # Technical readout, findings (B3a–B3e), & reproducibility matrix
├── patches/
│   └── 01-credential-broker-b3-query-redaction.patch  # Clean upstream-main patch fixing B3a–B3e + regression tests
├── scripts/
│   ├── audit_tcb.py                                   # Mechanical TCB <= 80 LoC & 0-assume/external_body auditor
│   └── check.sh                                       # 6-stage SSH-safe (`exec </dev/null`) reproducible gate
├── verus/
│   ├── main.rs                 (  24 LoC)             # Crate root wiring all Verus modules
│   ├── spec.rs                 ( 525 LoC)             # Human-audited specs for GrantAuthority, Admission, Broker & B3
│   ├── crypto_tcb.rs           (  48 LoC)             # SOLE file with #[verifier::external_body] (3 boundary contracts)
│   ├── grant_authority.rs      (1639 LoC)             # Slice 4A: GrantAuthority state machine, generation & 2-phase with_token
│   ├── security_admission.rs   ( 328 LoC)             # Slice 4A+: CredentialGrantAdmission dual-snapshot & ID-reuse guard
│   ├── broker_injection.rs     ( 613 LoC)             # Slice 4B: Unbounded host_is_or_under & provider-bound injection
│   └── query_redaction_b3.rs   ( 751 LoC)             # Slice 4C: B3a–B3d witnesses + unbounded token-aligned span redactor
├── kani-harnesses/
│   ├── Cargo.toml                                     # Standalone allocation-free Kani crate
│   └── src/lib.rs              (1268 LoC)             # 6 Kani 0.68.0 harnesses (18 kani::cover! witnesses + auto B3 catch)
└── rust-grounding/
    ├── Cargo.toml                                     # Links live unmodified capsem-core & capsem-credentials + proptest 1
    └── src/lib.rs              (1165 LoC)             # 1,600 proptest! cases across live GrantAuthority, Admission & Broker
```

### The `3` Audited Contracts in [`verus/crypto_tcb.rs`](verus/crypto_tcb.rs) (`48` LoC)
1. **`sys_csprng_fresh_handle`**: Models `GrantAuthority::new_handle` (`grants.rs:257-265`), filling 32 CSPRNG bytes via `capsem_crypto::random::fill` and rejecting collisions against active/preserved handles (`!existing_handles@.contains(h)`).
2. **`sys_blake3_credential_ref`**: Models `capsem_logger::credential_reference(provider.as_str(), raw_value)` (`credential_broker.rs:51, 259`), producing an 82-byte `"credential:blake3:<64-lower-hex>"` reference containing zero `'%'` or `'+'` bytes.
3. **`sys_oauth_acquire_lease`**: Models the async OAuth refresh/lease boundary `grant.connection.access(now).await` (`grants.rs:309`) between Lock 1 and Lock 2 of `GrantAuthority::with_token`.

---

## 3. Deep Technical Findings

### 3.1 Five Query/Form Redaction Subtleties (`B3a`–`B3e`) — Including Live Kani Catch `B3e`

In live Capsem (`credential_broker.rs:771-809` + `telemetry_hook.rs:297-335`), OAuth `/token` requests (`application/x-www-form-urlencoded`) extract secrets via `percent_decode(value)` (producing decoded `observation.raw_value`), and then sanitize stored `request_body`, `response_body`, `request_headers`, and `response_headers` via `redact_observed_credentials_in_text`. Notably, `credential_broker/tests.rs:243` tested `code=4%2F0AfJohXsecret` (uppercase `%2F`), which happened to match `percent_encode_query_value` (`%{byte:02X}`).

Formalizing `percent_decode` against `redact_observed_credentials_in_text` exposed **five distinct canonicalization & tokenization invariants**:

| Sub-Case | Wire Input Example | `percent_decode` Output (`raw_value`) | Unfixed `credential_broker.rs` Behavior | Repaired Token-Aligned Span Redactor |
| :--- | :--- | :--- | :--- | :--- |
| **`B3a`** *(Lowercase hex)* | `code=4%2f0AfJohXsecret` | `4/0AfJohXsecret` | Searches `4/0Af...` and `4%2F0Af...` $\to$ **LEAKS** | `step_wire_token` decodes `%2f` $\to$ `'/'`, redacts span |
| **`B3b`** *(`+`-as-space)* | `client_secret=sk-ant+secret+1234` | `sk-ant secret 1234` | Searches `sk-ant secret...` and `%20` $\to$ **LEAKS** | `step_wire_token` decodes `+` $\to$ `' '`, redacts span |
| **`B3c`** *(Over-encoded ASCII)* | `client_secret=%73k-ant-secret1234` | `sk-ant-secret1234` | `percent_encode_query_value` leaves `'s'` unencoded $\to$ **LEAKS** *(and `%34` = `'4'` leaves orphan `"%3"`!)* | `step_wire_token` decodes `%73` $\to$ `'s'`, redacts span |
| **`B3d`** *(Trailing/delimited `%1`)* | `client_secret=sk-ant123456%2Fa%1&id=1` | `sk-ant123456/a%1` | `i + 2 < len` passes `%1` literally; encoder emits `%251` $\to$ **LEAKS** | Non-hex `&` / EOF falls through literally, redacts exact span before `&` |
| **`B3e`** *(Hex-nibble boundary — **caught by Kani!**)* | `redirect=%2626secret123456` (`%26 = '&'`, `raw = 26secret123456`) | `&26secret123456` | *(Naive byte-step `pos += 1` scanner)* matches `"26..."` starting at byte `1` of `%26`, emitting orphan `"%credential:blake3:..."`! | **Advances `pos` by `step_wire_token` (`3` bytes across `%HH`)**, preserving `"%26"` intact and redacting `"26secret123456"` |

In [`verus/query_redaction_b3.rs`](verus/query_redaction_b3.rs), `lemma_percent_decode_prefix_split` proves both **unbounded whole-value completeness** (`theorem_whole_value_redaction_complete_unbounded`) and **unbounded embedded-substring token alignment** (`theorem_token_alignment_substring_completeness`).

### 3.2 Two-Phase `GrantAuthority::with_token`, `GoogleConnection::restore` & Live `proptest!` Edge Cases
1. **Why `Arc::ptr_eq` (`alloc_nonce`) + Lock-2 `admits` are both mandatory (`grants.rs:310-318`)**: Because `grant.connection.access(now).await` releases `self.grants.lock()` across an async network refresh, a concurrent caller may `revoke`, `detach(Preserve)`, `rebind`, or tighten policy while refresh is in flight. `with_token_two_phase` (`verus/grant_authority.rs:1430-1522`) proves that checking both `alloc_nonce` (`Arc` identity) and `admits(..., checked_now)` under Lock 2 prevents any post-revocation token materialization (killed by Mutant `M3`).
2. **Offline `GoogleConnection::restore` freshness & `canonical_scope` invariants (`oauth/google/connection/storage.rs:188-208`, `google.rs:510-515`)**: Live differential `proptest!` surfaced two defense-in-depth invariants: `GoogleConnection::restore` sets `expires_at = Instant::now()` on disk reload (*"Never reuse an access token based on a restart's wall clock"*), and `OAuthConnectionStorage::read` enforces already-canonicalized scopes (`"email"` $\to$ `"https://www.googleapis.com/auth/userinfo.email"`), rejecting un-canonicalized disk records with `GoogleConnectionError::InvalidRecord`.
3. **Detection vs. injection precedence on `github.com` (`credential_broker.rs:151-152, 699-707`)**: Live `proptest!` also surfaced an intentional asymmetry between `detect_http_credential_with_provider` and `substitute_brokered_upstream_credentials`: header *detection* runs `provider_for_token` before `provider_for_header_hint` (attributing `"authorization"` headers on `github.com` subdomains to `Github` even when `ai_provider` is set), whereas *injection* consults `credential_provider_for_request(domain, ai_provider)` directly.

### 3.3 `CredentialGrantAdmission` Dual-Snapshot & Capability ID Reuse Non-Escalation
`security_engine/credential_grants.rs` keys its precomputed map by `capability.id() -> Vec<GrantCapability>` and checks `allowed.contains(capability)` (`FullEq` over `(id, scopes, targets)`). `theorem_capability_id_reuse_non_escalation` (`verus/security_admission.rs:290-326`) and Kani Harness 1 prove that reusing a profile-local capability ID with an extra scope or unapproved target URL is always rejected, and that `current.admits(cap) && applied.admits(cap)` prevents TOCTOU issuance across pending policy reloads (killed by Mutant `M5`).

---

## 4. Multi-Layer Mutant Anti-Vacuity Scoreboard (`16 / 16` Killed Across 3 Layers)

| ID | Layer | Flag / Target | Injected Semantic Bug | Outcome | Killed? |
| :-: | :--- | :--- | :--- | :--- | :-: |
| **`M1`** | Verus | `mutant_grant_ignore_runtime_id` | Ignore `runtime` (`[u8; 16]`) in `GrantAuthority::admits` | `134 verified, 1 errors` | **YES** |
| **`M2`** | Verus | `mutant_grant_skip_generation_check` | Omit `conn.generation == grant.generation` in `consent_current` | `134 verified, 1 errors` | **YES** |
| **`M3`** | Verus | `mutant_grant_skip_lock2_recheck` | Skip Lock-2 re-admission check after async `access(now).await` | `134 verified, 1 errors` | **YES** |
| **`M4`** | Verus | `mutant_rebind_keep_old_handle` | Keep `old_handle` active/present on `GrantAuthority::rebind` | `134 verified, 1 errors` | **YES** |
| **`M5`** | Verus | `mutant_admission_single_snapshot_or_id_only` | Ignore `applied` snapshot & check `capability.id` only | `133 verified, 2 errors` | **YES** |
| **`M6`** | Verus | `mutant_host_allow_nodot_suffix` | Replace `.`-boundary check with raw suffix match (`evil-openai.com`) | `134 verified, 1 errors` | **YES** |
| **`M7`** | Verus | `mutant_broker_all_provider_fallback` | Restore all-provider fallback when `provider_hint == None` | `134 verified, 1 errors` | **YES** |
| **`M8`** | Verus | `mutant_b3_unfixed_encoder_only` | Skip `'+' -> ' '` decode in `step_wire_token` (`B3b` leak) | `134 verified, 1 errors` | **YES** |
| **`KM1`–`KM4`** | Kani | `M1`, `M6`, `M7`, `M8` in `kani-harnesses` | Same 4 bugs across `GrantAuthority`, `host_is_or_under`, injection, `B3` | `4 / 4` `VERIFICATION:- FAILED` | **YES** |
| **`SM1`** | Live Capsem | `crates/capsem-credentials/src/grants.rs` | Re-inject `session`+`ownership`-only check (drop `runtime`) | `cargo test -p capsem-credentials --lib grants` `FAILED` | **YES** |
| **`SM2`** | Live Capsem | `crates/capsem-credentials/src/grants.rs` | Drop `a.generation == grant.generation` in `consent_current` | `cargo test -p capsem-credentials --lib grants` `FAILED` | **YES** |
| **`SM3`** | Live Capsem | `crates/capsem-core/src/credential_broker.rs` | Drop `.` boundary in `host_is_or_under` | `cargo test -p capsem-core --lib credential_broker::tests::host_binding` `FAILED` | **YES** |
| **`SM4`** | Live Capsem | `crates/capsem-core/src/credential_broker.rs` | Disable `'+' -> ' '` decode in `step_wire_token` (`B3b` regression) | `cargo test -p capsem-core --lib credential_broker::tests::b3_redaction` `FAILED` | **YES** |

---

## 5. Audited Capsem Source Baseline (`upstream-main = c1018eacbcfb1d`)

Verified mechanically on every run by `live_capsem_source_sha256_pins_match_audited_baseline` in [`rust-grounding/src/lib.rs`](rust-grounding/src/lib.rs):

| Capsem Source File | `upstream-main` LoC (`main` LoC) | Audited `upstream-main` SHA-256 | Citadel Guard(s) |
| :--- | ---: | :--- | :--- |
| `crates/capsem-core/src/credential_broker.rs` | `866` (`871`) | `676ed9ea404805d3b4f1ce193b6ba02aa3868b5829b46207ef3ad8fcce93324e` | `test_stored_headers_are_redacted.py` |
| `crates/capsem-credentials/src/grants.rs` | `414` (`414`) | `d733a159a461ec07a14dbad007cc322176fd849052b096ae627f8a825bbae9e7` | Host-only `capsem-credentials` boundary |
| `crates/capsem-core/src/security_engine/credential_grants.rs` | `85` (`85`) | `723cae36d8c1945b472095b4f90b5b546e5d4bc03c5d6bafe8578b3df94627f4` | `test_single_security_rail.py` |

---

## 6. Reproducibility

Run the complete 6-stage SSH-safe gate (with a sibling `../capsem` checkout or `$CAPSEM_ROOT` set):

```bash
./pilots/credential-broker-grants/scripts/check.sh
```

`check.sh` immediately closes stdin (`exec </dev/null` so non-interactive SSH calls never hang) and isolates all Cargo/Kani build artifacts on disk under `~/.cache/fv-pilots/credential-broker-grants/cache` (never touching `/tmp`, the sibling `capsem` working tree, or any shared host Cargo target cache).
