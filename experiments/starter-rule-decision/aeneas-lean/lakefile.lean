/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Lake
open Lake DSL

def aeneasDir : System.FilePath :=
  match run_io (IO.getEnv "AENEAS_LEAN_DIR") with
  | some dir => System.FilePath.mk dir
  | none => System.FilePath.mk ".lake/aeneas-lean-backend"

require aeneas from aeneasDir

package «aeneas_rule_decision» where
  leanOptions := #[⟨`weak.linter.dupNamespace, false⟩]

@[default_target]
lean_lib «RuleDecisionCore» where
  roots := #[`RuleDecisionCore]

@[default_target]
lean_lib «AeneasRuleDecision» where
  roots := #[`AeneasRuleDecision]
