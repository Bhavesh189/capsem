# Z3 Static Policy Linter Pilot (`capsem-config`)

## 1. Scope & Exact Semantics Modeled

This pilot evaluates an offline Z3 (`4.16.0`, `QF_S`) static policy linter over Capsem `upstream-main` (`c1018eacbcfb1d`) without changing `condition.rs` language semantics or adding solver dependencies to Capsem's `Cargo.toml`:

- **`crates/capsem-config/src/condition.rs` (631 LOC)**: Exact 3-state `Option<PolicySubjectValue>` per field `(p_f: Bool, s_f: Bool, v_f: String)` with invariant `s_f => p_f`, where absent (`None`) and `Present` (JSON `null`/array/object) evaluate every leaf predicate (`==`, `!=`, `contains`, `startsWith`, `endsWith`, `matches`, `contains_pii`) to `false` and only `has(f)` observes `p_f`. Enforces no unary `!`, exact `parse_string_literal` escape decoding, the 113-field `SECURITY_EVENT_CEL_FIELDS` contract, `1,024`-clause / `16,384`-atom DNF ceiling, and exact Rust-regex subset lowering to SMT-LIB 2.6 `str.in_re` (plus ASCII non-word boundary `\b` handling for `contains_pii()` SSN matching).
- **`crates/capsem-config/src/security_rule_profile.rs` (940 LOC) & `rule_decision.rs`**: Exact `(priority, rule_id)` sort order, `by_rule_id` layer merging (`BuiltinDefault` -> `User` -> `Corp`), corp (`-1000..-10`) vs. user (`10..1000`) vs. built-in default (`1001`) priority bands, `corp_locked` validation, and the runtime distinction between **single-winner enforcement** (`enforcement_rules()[0]`, first match wins) and **all-match telemetry/pipelines** (`detections()`, `preprocess_rules()`, `postprocess_rules()`).
- **`crates/capsem-config/src/resolver.rs` (121 LOC)**: Settings `corp_locked` dominance (`corp > user > default`) and locked setting conflict reporting.

## 2. Verification Gate (`./scripts/check.sh`)

All 4 stages pass on Linux with **0 skipped tests** and **0 mutations to Capsem**:

| Stage | Check | Measured Result |
| :---: | :--- | :--- |
| **1/4** | Python `py_compile` + `unittest` suite (`20` tests across `test_cel_semantics`, `test_linter_controls`, `test_capsem_profiles`) | **`20/20` passed (`0` skipped, `39.08 s`)** — includes synthetic dead/unsat, multi-rule MUC shadowed, tie-break shadowed, priority-band overlap, `corp_locked` bypass, resolver conflict, and Sigma fail-open negative controls |
| **2/4** | Live Z3 scan across 7 Capsem `upstream-main` (`c1018eacbcfb`) profile configurations | **`0` dead rules** in shipped profiles; **`4` detection-active shadowed rules** in built-in defaults; **`1` real `ERROR` shadowed `block` rule** in `enforcement.toml` fixture; **`1` `ERROR` Sigma fail-open** in `detection.yaml` |
| **3/4** | Rust `capsem-config` differential witness parity (`witness_parity.rs` linked against unmodified `upstream-main`) | **`1/1` passed (`0` skipped, `0.08 s`)** — all `41` Z3 built-in rule witnesses match in live `evaluate_security_event_match`; live `SecurityRuleSet::evaluate` confirms `ai_openai_model_api` (`allow`) beats `ai_openai_rogue_endpoint` (`block`), Sigma witness fails open, and `7/7` parse-parity + `resolver.rs` lock checks pass |
| **4/4** | External-safety hygiene check | **`0` findings** |

## 3. Empirical Findings on Capsem `upstream-main` (`c1018eacbcfb1d`)

| Profile Configuration | Rules (Enf) | Dead | Shadowed | Errors / Warn / Info | Z3 Queries | Total Latency (ms) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `builtin_defaults` (`default_provider_rules.toml`) | 41 (41) | 0 | 4 | 0 / 4 / 0 | 82 | 6,993.92 |
| `shipped_defaults_plus_corp_examples` (`+ config/corp/* + config/settings/settings.toml`) | 43 (43) | 0 | 4 | 0 / 4 / 0 | 87 | 7,287.69 |
| `fixture_enforcement_only` (`tests/fixtures/config/security-rule-profile/enforcement.toml`) | 9 (7) | 0 | 2 | 1 / 1 / 0 | 17 | 1,270.75 |
| `fixture_enforcement_with_defaults` | 48 (46) | 0 | 7 | 1 / 6 / 2 | 101 | 7,827.22 |
| `fixture_detection_yaml` (`tests/fixtures/config/security-rule-profile/detection.yaml`) | 1 (1) | 0 | 0 | 1 / 0 / 0 | 2 | 33.33 |
| `fixture_native_approval_with_defaults` | 44 (44) | 0 | 4 | 0 / 4 / 0 | 86 | 7,222.68 |
| `fixture_integration_merged` (`tests/fixtures/config/integration/{corp,settings}.toml`) | 42 (42) | 0 | 4 | 0 / 4 / 0 | 84 | 7,182.56 |

### Concrete Findings

1. **Built-in defaults (`default_provider_rules.toml`, 41 rules) have `0` dead rules and `0` errors**, establishing a clean enforcement baseline (`corp` separation and priority bands are also clean across `config/corp/*` and `integration/{corp,settings}.toml`).
2. **4 built-in rules have unreachable enforcement (`ENFORCEMENT_SHADOWED_DETECTION_ACTIVE`, warning)**:
   - `profiles.rules.ai_ollama_http_native_api` (`allow`, `1001`) and `profiles.rules.ai_ollama_http_openai_compatible` (`allow`, `1001`) are completely subsumed by `profiles.rules.ai_ollama_http_local_host` (`allow`, `1001`), which sorts earlier by `rule_id`.
   - `profiles.rules.default_unknown_mcp_server` (`allow`, `1001`) is subsumed by `profiles.rules.default_mcp` (`allow`, `1001`).
   - `profiles.rules.default_unknown_model_provider` (`allow`, `1001`) is subsumed by `profiles.rules.default_model` (`allow`, `1001`).
   - All four set `detection_level = "informational"`, so their telemetry still fires in `SecurityRuleEvaluation::detections()`, though their enforcement action is unreachable.
3. **Real shadowed `block` rule bug in `tests/fixtures/config/security-rule-profile/enforcement.toml` (`SHADOWED_ENFORCEMENT_RULE`, error)**:
   - `profiles.rules.ai_openai_rogue_endpoint` (`block`, priority `10`, `model.provider == "openai" && http.host != "api.openai.com"`) is **completely shadowed** by `profiles.rules.ai_openai_model_api` (`allow`, priority `10`, `model.provider == "openai"`) solely because `"profiles.rules.ai_openai_model_api" < "profiles.rules.ai_openai_rogue_endpoint"` lexicographically at equal priority.
   - Verified directly against unmodified `capsem-config` (`SecurityRuleSet::evaluate`): on `{"model": {"provider": "openai"}, "http": {"host": "rogue.example"}}`, `enforcement_rules()[0]` returns `ai_openai_model_api` (`Allow`), silently neutralizing the `Block` rule.
4. **Opt-in `--include-partial` (`14.77 s` on `builtin_defaults`) surfaces 3 partial cross-rule overlaps**, including a subtle interaction where `profiles.rules.ai_openai_http_api` (`allow`, `1001`) precedes `profiles.rules.default_000_local_network` (`ask`, `1001`): Z3 synthesizes `{"http": {"host": "openai.com"}, "ip": {"value": "fd"}}`, showing that an OpenAI hostname resolving to a private/ULA IPv6 address would match `ai_openai_http_api` (`allow`) before `default_000_local_network` (`ask`).
5. **Sigma negation fail-open (`SIGMA_NEGATION_FAIL_OPEN`, error)**: In `detection.yaml`, Z3 synthesizes `{"model": {"provider": "openai"}}` (`http.host` absent) in `16 ms`, confirmed to fail open in unmodified `capsem-config`.

## 4. Solver Engineering Observations & Recommendation on Shipping in `capsem-config`

### Solver Engineering Lessons (`QF_S`)
- **Per-rule `(reset)` vs. shared `push`/`pop`**: Sharing one `push`/`pop` solver context across 43 rules caused `sat` latency on `shipped_defaults_plus_corp_examples` to jump from `3.7 s` to `37.4 s` due to retained string/regex automaton lemmas; isolating each rule with `(reset)` inside one Z3 batch dropped `sat` to `3.50 s` (`>10x` speedup).
- **Witness-guided shadow pre-filtering + coalesced `re.union` lifting**: Lifting top-level `re.union` branches to Boolean `(or (str.in_re ...))`, coalescing character literals into single `str.to_re` strings, and checking each Z3-synthesized SAT witness `ev_k` against `R_0..R_{k-1}` in Python before invoking `(and E_k (not (or ...)))` avoided Z3 regex-complement timeouts (`>30 s` -> `~3.4 s` across all 41 built-in rules).
- **ASCII boundary guard on `\b` in `contains_pii()`**: Z3 synthesized a valid Unicode word character (`\u0840`) next to `203-30-4224`, demonstrating that `\b` in Rust `regex` is Unicode-aware and must be modeled conservatively if Unicode witnesses are unwanted.

### Should Capsem Ship an Optional Check in `capsem-config`?
**Recommendation: Yes — as an opt-in offline CLI / CI check (`capsem-admin` / external `z3` binary), NOT on the VM boot hot path and NOT by adding `z3-sys` to `capsem-config`'s `Cargo.toml`.**

1. **Latency & TCB mismatch for runtime boot**: `capsem-config` parses `default_provider_rules.toml` in `~4 ms` and is deliberately dependency-light (`serde`, `toml`, `regex`, `serde-saphyr`). Even with `(reset)` and witness pre-filtering, Z3 takes `~7.0–7.8 s` for a 41–48 rule profile (`~160 ms/rule`) and pairwise `--include-partial` regex intersection can hit `1 s` per-query timeouts. That fits offline policy authoring (`capsem-admin check-rules --lint`) and CI gates, not VM launch.
2. **High value for policy authors & CI**: Z3 immediately caught a real `Allow`-shadows-`Block` bug in Capsem's own `enforcement.toml` test fixture caused by equal-priority `rule_id` tie-breaking, cleanly separated harmless `detection_level`-active shadowing from dead enforcement, and generated concrete JSON counterexamples (`model_to_policy_event`).
3. **Zero-dep pure-Rust quick win inside `capsem-config`**: Even before invoking Z3, `capsem-config` / `capsem-admin` can ship a cheap warning when two enforcement rules share the exact same `(priority, action-mismatch)` and share a field root, or when a user rule overwrites a built-in `default_*` rule ID with a less-restrictive action, while delegating full satisfiability, multi-rule MUC shadowing, and `corp_locked` overlap proofs to the external Z3 linter.
