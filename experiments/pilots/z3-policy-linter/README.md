# Capsem Z3 Static Policy Linter Pilot

Offline Z3 (`QF_S`) static policy linter modeling Capsem's exact 2-valued CEL subset (`crates/capsem-config/src/condition.rs`), priority-band and `corp_locked` compilation (`crates/capsem-config/src/security_rule_profile.rs`), Sigma YAML compilation (`sigma.rs`), and settings lock resolution (`resolver.rs`) — without modifying `condition.rs` language semantics.

## Checks

1. **`DEAD_RULE`** (`error`): Z3 `QF_S` proves the rule's 2-valued CEL condition is unsatisfiable (`UNSAT`) across all 3-state `Option<PolicySubjectValue>` valuations (`None`, `Present`, `String`/`Bool`).
2. **`SHADOWED_ENFORCEMENT_RULE` / `ENFORCEMENT_SHADOWED_DETECTION_ACTIVE`** (`error` / `warning`): Among enabled enforcement rules (`allow`, `ask`, `block`) sorted in Capsem's `(priority, rule_id)` order, checks whether `R_k && !(R_0 || ... || R_{k-1})` is `UNSAT` and extracts a minimal unsat core (`get-unsat-core`) of shadowing rules. Distinguishes dead enforcement rules (`detection_level = None` or shadowed by a less-restrictive action) from rules whose `detection_level` telemetry still fires.
3. **`CORP_USER_BAND_VIOLATION` & `CORP_LOCKED_BYPASS`** (`error`): Checks corp (`-1000..-10`), user (`10..1000`), and default (`1001`) priority-band separation, user `corp_locked = true` attempts, and synthesizes concrete JSON event witnesses if any non-corp rule precedes a `corp` / `corp_locked` rule with a less-restrictive action, plus `CORP_ACTION_CONFLICT` for conflicting corp rules and `SETTING_CORP_LOCKED_CONFLICT` for `resolver.rs` locked settings.
4. **`SIGMA_NEGATION_FAIL_OPEN`** (`error`): Detects Sigma YAML `not <selection>` rules whose `!=` lowering fails open on absent or `Present` fields and synthesizes a concrete JSON witness.
5. **`PARTIAL_ACTION_CONFLICT`** (`info`, opt-in `--include-partial`): Checks pairwise cross-rule action overlaps (`SAT(R_i && R_j)` with `R_i.action != R_j.action`).

## Usage

```bash
# Run end-to-end verification (unit tests, live upstream-main scan, Rust capsem-config parity, hygiene):
./scripts/check.sh

# Scan a read-only Capsem checkout directly:
PYTHONPATH=. python3 -m z3_policy_linter.cli --capsem-root /path/to/capsem --capsem-ref upstream-main

# Lint custom TOML/YAML files:
PYTHONPATH=. python3 -m z3_policy_linter.cli \
  --builtin-toml /path/to/default_provider_rules.toml \
  --user-toml /path/to/settings.toml \
  --corp-toml /path/to/corp.toml
```
