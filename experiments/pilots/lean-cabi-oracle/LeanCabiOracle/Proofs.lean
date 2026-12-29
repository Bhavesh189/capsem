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

public import LeanCabiOracle.Generated.PolicyFields
public import LeanCabiOracle.Ffi

/-!
# Kernel-Checked Proofs for Capsem Policy-Field Codegen & Scalar C-ABI Codecs

Proves:
1. Exact schema cardinality (`113` CEL fields, `21` event types, `6` rule actions)
   and strict lexicographical sorting + uniqueness of all 113 generated CEL fields.
2. Exact string & integer-tag round-trip bijections for every generated enum.
3. Exact correspondence between generated `capsem-config` enums/constants and
   the hand-audited `Capsem.RuleDecision` / `Capsem.CelDnfSigma` specifications.
4. Exact soundness of every Tier A unboxed scalar C-ABI entrypoint relative to
   the kernel-checked `Capsem.RuleDecision` and `Capsem.CelDnfSigma` specs.
-/

@[expose] public section

namespace Capsem.LeanCabiOracle.Proofs

open Capsem.RuleDecision
open Capsem.CelDnfSigma
open Capsem.LeanCabiOracle.Generated
open Capsem.LeanCabiOracle.Ffi

/-! ## 1. Tier C Auto-Generated Policy Schema Invariants -/

def lexLtChars : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then true
    else if a.toNat > b.toNat then false
    else lexLtChars as bs

def isStrictlySortedStr : List String → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => lexLtChars a.toList b.toList && isStrictlySortedStr (b :: rest)

theorem policyCelField_count_eq :
    PolicyCelField.all.length = 113 ∧ policyCelFieldCount = 113 := by
  decide

theorem policyCelField_names_strictly_sorted :
    isStrictlySortedStr (PolicyCelField.all.map PolicyCelField.asStr) = true := by
  decide

set_option maxHeartbeats 1600000 in
theorem policyCelField_str_roundtrip :
    ∀ f : PolicyCelField, PolicyCelField.fromStr? f.asStr = some f := by
  intro f
  cases f <;> rfl

theorem policyCelField_tag_roundtrip :
    ∀ f : PolicyCelField, PolicyCelField.ofTag? f.toTag = some f := by
  intro f
  cases f <;> rfl

theorem policyCelField_all_known :
    ∀ f : PolicyCelField, isKnownPolicyCelField f.asStr = true := by
  intro f
  unfold isKnownPolicyCelField
  rw [policyCelField_str_roundtrip f]
  rfl

theorem knownEventType_count_eq :
    KnownSecurityEventType.all.length = 21 ∧ knownSecurityEventTypeCount = 21 := by
  decide

theorem knownEventType_str_roundtrip :
    ∀ e : KnownSecurityEventType, KnownSecurityEventType.fromStr? e.asStr = some e := by
  intro e
  cases e <;> rfl

theorem knownEventType_tag_roundtrip :
    ∀ e : KnownSecurityEventType, KnownSecurityEventType.ofTag? e.toTag = some e := by
  intro e
  cases e <;> rfl

theorem knownEventType_bijection_with_spec :
    (∀ e : KnownSecurityEventType, fromRuntimeEventType (toRuntimeEventType e) = e) ∧
    (∀ r : RuntimeSecurityEventType, toRuntimeEventType (fromRuntimeEventType r) = r) := by
  constructor
  · intro e; cases e <;> rfl
  · intro r; cases r <;> rfl

theorem generatedRuleAction_count_eq :
    GeneratedSecurityRuleAction.all.length = 6 ∧ generatedSecurityRuleActionCount = 6 := by
  decide

theorem generatedRuleAction_bijection_with_spec :
    (∀ a : GeneratedSecurityRuleAction, fromSpecRuleAction (toSpecRuleAction a) = a) ∧
    (∀ a : SecurityRuleAction, toSpecRuleAction (fromSpecRuleAction a) = a) := by
  constructor
  · intro a; cases a <;> rfl
  · intro a; cases a <;> rfl

theorem generatedComplexityBounds_match_spec :
    generatedMaxCompiledClauses = MAX_COMPILED_CLAUSES ∧
    generatedMaxCompiledAtoms = MAX_COMPILED_ATOMS := by
  decide

/-! ## 2. Tier A Scalar C-ABI Codec & Kernel Soundness -/

theorem scalarCodec_decisionKind_roundtrip :
    ∀ d : SecurityDecisionKind, decodeDecisionKind (encodeDecisionKind d) = d := by
  intro d; cases d <;> rfl

theorem scalarCodec_enforcementAction_roundtrip :
    ∀ a : SecurityEnforcementAction, decodeEnforcementAction (encodeEnforcementAction a) = a := by
  intro a; cases a <;> rfl

theorem scalarCodec_ruleAction_roundtrip :
    ∀ a : SecurityRuleAction, decodeRuleAction (encodeRuleAction a) = a := by
  intro a; cases a <;> rfl

theorem scalarCabi_decisionMerge_sound :
    ∀ a b : SecurityDecisionKind,
      capsemLeanDecisionMerge (encodeDecisionKind a) (encodeDecisionKind b) =
      encodeDecisionKind (a.merge b) := by
  intro a b
  cases a <;> cases b <;> rfl

theorem scalarCabi_requestedDecisionForRule_sound :
    ∀ a : SecurityRuleAction,
      capsemLeanRequestedDecisionForRule (encodeRuleAction a) =
      encodeDecisionKind (requestedDecisionForRule a) := by
  intro a
  cases a <;> rfl

theorem scalarCabi_decisionStageForRule_sound :
    ∀ a : SecurityRuleAction,
      capsemLeanDecisionStageForRule (encodeRuleAction a) =
      encodeDecisionStage (decisionStageForRule a) := by
  intro a
  cases a <;> rfl

theorem scalarCabi_applyEventDecision_sound :
    ∀ (eff : SecurityDecisionKind) (enf : SecurityEnforcementAction),
      capsemLeanApplyEventDecision (encodeDecisionKind eff) (encodeEnforcementAction enf) =
      encodeEnforcementAction
        (applyEventDecisionActionOnly
          { eventType := .httpRequest, decision := { effective := eff } }
          { action := enf, ruleId := none, ruleName := none, reason := none, askId := none }).action := by
  intro eff enf
  cases eff <;> cases enf <;> rfl

theorem scalarCabi_defaultDenyEventTypes_exact :
    ∀ e : KnownSecurityEventType,
      capsemLeanEventTypeIsDefaultDeny e.toTag = 1 ↔
      (e = .networkConnect ∨ e = .networkProbe) := by
  intro e
  cases e <;> decide

theorem scalarCabi_conjoinComplexity_sound :
    ∀ c1 a1 c2 a2 : UInt64,
      (capsemLeanCheckConjoinComplexity c1 a1 c2 a2 = 1) ↔
      (checkConjoinComplexity c1 a1 c2 a2).isOk = true := by
  intro c1 a1 c2 a2
  unfold capsemLeanCheckConjoinComplexity
  cases checkConjoinComplexity c1 a1 c2 a2 with
  | ok u =>
    cases u
    simp [Except.isOk, Except.toBool]
  | error e =>
    simp [Except.isOk, Except.toBool]

theorem scalarCabi_disjoinComplexity_sound :
    ∀ c1 a1 c2 a2 : UInt64,
      (capsemLeanCheckDisjoinComplexity c1 a1 c2 a2 = 1) ↔
      (checkDisjoinComplexity c1 a1 c2 a2).isOk = true := by
  intro c1 a1 c2 a2
  unfold capsemLeanCheckDisjoinComplexity
  cases checkDisjoinComplexity c1 a1 c2 a2 with
  | ok u =>
    cases u
    simp [Except.isOk, Except.toBool]
  | error e =>
    simp [Except.isOk, Except.toBool]

end Capsem.LeanCabiOracle.Proofs
