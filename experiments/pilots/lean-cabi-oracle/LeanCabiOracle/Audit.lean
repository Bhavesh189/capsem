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

module

public import LeanCabiOracle.Proofs

/-!
# Compile-Time `#guard_msgs` Axiom Audit & Non-Vacuity Witnesses

Pins exact axiom sets for every theorem in `LeanCabiOracle.Proofs` and proves
closed `Exists` precondition inhabitation witnesses.
-/

@[expose] public section

namespace Capsem.LeanCabiOracle.Audit

open Capsem.RuleDecision
open Capsem.CelDnfSigma
open Capsem.LeanCabiOracle.Generated
open Capsem.LeanCabiOracle.Ffi
open Capsem.LeanCabiOracle.Proofs

/-- Non-vacuity witness: Tier C generated schema contains a known validity field
    and a default-deny event type (`network.connect`) alongside a default-allow
    event type (`http.request`). -/
theorem cabi_schema_preconditions_inhabited :
    ∃ (f : PolicyCelField) (eDeny eAllow : KnownSecurityEventType),
      f.isValidityField = true ∧
      isKnownPolicyCelField f.asStr = true ∧
      capsemLeanEventTypeIsDefaultDeny eDeny.toTag = 1 ∧
      capsemLeanEventTypeIsDefaultDeny eAllow.toTag = 0 :=
  ⟨.http_valid, .networkConnect, .httpRequest, rfl, rfl, rfl, rfl⟩

/-- Non-vacuity witness: Tier A scalar C-ABI kernels accept a non-trivial
    conjoin complexity bound (`1024` clauses) and reject `2048` clauses,
    and escalate `allow` + `block` -> `block`. -/
theorem cabi_scalar_codec_preconditions_inhabited :
    ∃ (c1 a1 c2 a2 : UInt64),
      capsemLeanCheckConjoinComplexity c1 a1 c2 a2 = 1 ∧
      capsemLeanCheckConjoinComplexity c1 a1 2 2 = 0 ∧
      capsemLeanDecisionMerge (encodeDecisionKind .allow) (encodeDecisionKind .block) =
        encodeDecisionKind .block :=
  ⟨1024, 10240, 1, 6, rfl, rfl, rfl⟩

/-- info: 'Capsem.LeanCabiOracle.Proofs.policyCelField_count_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.policyCelField_count_eq

/--
info: 'Capsem.LeanCabiOracle.Proofs.policyCelField_names_strictly_sorted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.policyCelField_names_strictly_sorted

/-- info: 'Capsem.LeanCabiOracle.Proofs.policyCelField_str_roundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.policyCelField_str_roundtrip

/-- info: 'Capsem.LeanCabiOracle.Proofs.policyCelField_tag_roundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.policyCelField_tag_roundtrip

/-- info: 'Capsem.LeanCabiOracle.Proofs.policyCelField_all_known' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.policyCelField_all_known

/-- info: 'Capsem.LeanCabiOracle.Proofs.knownEventType_count_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.knownEventType_count_eq

/-- info: 'Capsem.LeanCabiOracle.Proofs.knownEventType_str_roundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.knownEventType_str_roundtrip

/-- info: 'Capsem.LeanCabiOracle.Proofs.knownEventType_tag_roundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.knownEventType_tag_roundtrip

/-- info: 'Capsem.LeanCabiOracle.Proofs.knownEventType_bijection_with_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.knownEventType_bijection_with_spec

/-- info: 'Capsem.LeanCabiOracle.Proofs.generatedRuleAction_count_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.generatedRuleAction_count_eq

/-- info: 'Capsem.LeanCabiOracle.Proofs.generatedRuleAction_bijection_with_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.generatedRuleAction_bijection_with_spec

/-- info: 'Capsem.LeanCabiOracle.Proofs.generatedComplexityBounds_match_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.generatedComplexityBounds_match_spec

/-- info: 'Capsem.LeanCabiOracle.Proofs.scalarCodec_decisionKind_roundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.scalarCodec_decisionKind_roundtrip

/-- info: 'Capsem.LeanCabiOracle.Proofs.scalarCodec_enforcementAction_roundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.scalarCodec_enforcementAction_roundtrip

/-- info: 'Capsem.LeanCabiOracle.Proofs.scalarCodec_ruleAction_roundtrip' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.scalarCodec_ruleAction_roundtrip

/-- info: 'Capsem.LeanCabiOracle.Proofs.scalarCabi_decisionMerge_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.scalarCabi_decisionMerge_sound

/-- info: 'Capsem.LeanCabiOracle.Proofs.scalarCabi_requestedDecisionForRule_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.scalarCabi_requestedDecisionForRule_sound

/-- info: 'Capsem.LeanCabiOracle.Proofs.scalarCabi_decisionStageForRule_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.scalarCabi_decisionStageForRule_sound

/-- info: 'Capsem.LeanCabiOracle.Proofs.scalarCabi_applyEventDecision_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.scalarCabi_applyEventDecision_sound

/-- info: 'Capsem.LeanCabiOracle.Proofs.scalarCabi_defaultDenyEventTypes_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.scalarCabi_defaultDenyEventTypes_exact

/-- info: 'Capsem.LeanCabiOracle.Proofs.scalarCabi_conjoinComplexity_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.scalarCabi_conjoinComplexity_sound

/-- info: 'Capsem.LeanCabiOracle.Proofs.scalarCabi_disjoinComplexity_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Proofs.scalarCabi_disjoinComplexity_sound

/-- info: 'Capsem.LeanCabiOracle.Audit.cabi_schema_preconditions_inhabited' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Audit.cabi_schema_preconditions_inhabited

/-- info: 'Capsem.LeanCabiOracle.Audit.cabi_scalar_codec_preconditions_inhabited' does not depend on any axioms -/
#guard_msgs in
#print axioms Capsem.LeanCabiOracle.Audit.cabi_scalar_codec_preconditions_inhabited

end Capsem.LeanCabiOracle.Audit
