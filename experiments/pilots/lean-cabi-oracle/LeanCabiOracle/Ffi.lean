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

public import RuleDecision.Spec
public import CelDnfSigma.Spec
public import LeanCabiOracle.Generated.PolicyFields

/-!
# Compiled C-ABI Test-Only Lean 4 Verification Kernel & Differential Oracle

Exposes two binary-coupled C-ABI tiers compiled directly from the kernel-checked
`Capsem.RuleDecision`, `Capsem.CelDnfSigma`, and auto-generated
`Capsem.LeanCabiOracle.Generated` specifications:

- **Tier A (`@[export capsem_lean_*]` scalar kernels):** Strictly unboxed C integer
  parameters and return values (`UInt8`, `UInt16`, `UInt32`, `UInt64`). Zero
  `lean_object*` heap allocations, $O(1)$ time, $O(1)$ space.
- **Tier B (`@[export capsem_lean_oracle_*]` in-process differential oracles):**
  Direct in-process C-ABI entrypoints mirroring both the `RuleDecision` boundary /
  merge / ask-resolution oracle and the `CelDnfSigma` CEL / Sigma / complexity
  oracle without spawning subprocesses or serializing through stdio pipes.
- **Tier C (`@[export capsem_lean_*]` generated policy schema queries):**
  Exposes Capsem's 113 `SECURITY_EVENT_CEL_FIELDS`, 21 `KnownSecurityEventType`,
  6 `GeneratedSecurityRuleAction`, and complexity bounds directly from
  `LeanCabiOracle/Generated/PolicyFields.lean`.
-/

@[expose] public section

namespace Capsem.LeanCabiOracle.Ffi

open Capsem.RuleDecision
open Capsem.CelDnfSigma
open Capsem.LeanCabiOracle.Generated

/-! ## Tier A: Unboxed Scalar Codecs & O(1) Kernels -/

def encodeDecisionKind : SecurityDecisionKind → UInt8
  | .allow => 0
  | .ask => 1
  | .block => 2

def decodeDecisionKind : UInt8 → SecurityDecisionKind
  | 1 => .ask
  | 2 => .block
  | _ => .allow

def encodeEnforcementAction : SecurityEnforcementAction → UInt8
  | .allow => 0
  | .ask => 1
  | .block => 2

def decodeEnforcementAction : UInt8 → SecurityEnforcementAction
  | 1 => .ask
  | 2 => .block
  | _ => .allow

def encodeRuleAction : SecurityRuleAction → UInt8
  | .allow => 0
  | .ask => 1
  | .block => 2
  | .preprocess => 3
  | .rewrite => 4
  | .postprocess => 5

def decodeRuleAction : UInt8 → SecurityRuleAction
  | 1 => .ask
  | 2 => .block
  | 3 => .preprocess
  | 4 => .rewrite
  | 5 => .postprocess
  | _ => .allow

def encodeDecisionStage : LoggedSecurityDecisionStage → UInt8
  | .preprocess => 0
  | .rule => 1
  | .rewrite => 2
  | .postprocess => 3
  | .askResolution => 4

def decodeAskStatus : UInt8 → SecurityAskStatus
  | 1 => .approved
  | 2 => .denied
  | _ => .pending

/-- Maps `KnownSecurityEventType` tag (`0..20`) to `RuntimeSecurityEventType`. -/
def toRuntimeEventType : KnownSecurityEventType → RuntimeSecurityEventType
  | .httpRequest => .httpRequest
  | .networkConnect => .networkConnect
  | .networkConnectResult => .networkConnectResult
  | .networkClose => .networkClose
  | .networkLifecycle => .networkLifecycle
  | .networkProbe => .networkProbe
  | .networkProbeResult => .networkProbeResult
  | .modelCall => .modelCall
  | .mcpToolCall => .mcpToolCall
  | .mcpToolList => .mcpToolList
  | .mcpEvent => .mcpEvent
  | .dnsQuery => .dnsQuery
  | .fileEvent => .fileEvent
  | .fileImport => .fileImport
  | .fileExport => .fileExport
  | .processExec => .processExec
  | .processExecComplete => .processExecComplete
  | .processAudit => .processAudit
  | .credentialSubstitution => .credentialSubstitution
  | .securityRule => .securityRule
  | .securityAsk => .securityAsk

/-- Maps `RuntimeSecurityEventType` back to `KnownSecurityEventType`. -/
def fromRuntimeEventType : RuntimeSecurityEventType → KnownSecurityEventType
  | .httpRequest => .httpRequest
  | .networkConnect => .networkConnect
  | .networkConnectResult => .networkConnectResult
  | .networkClose => .networkClose
  | .networkLifecycle => .networkLifecycle
  | .networkProbe => .networkProbe
  | .networkProbeResult => .networkProbeResult
  | .modelCall => .modelCall
  | .mcpToolCall => .mcpToolCall
  | .mcpToolList => .mcpToolList
  | .mcpEvent => .mcpEvent
  | .dnsQuery => .dnsQuery
  | .fileEvent => .fileEvent
  | .fileImport => .fileImport
  | .fileExport => .fileExport
  | .processExec => .processExec
  | .processExecComplete => .processExecComplete
  | .processAudit => .processAudit
  | .credentialSubstitution => .credentialSubstitution
  | .securityRule => .securityRule
  | .securityAsk => .securityAsk

/-- Bijection between generated `GeneratedSecurityRuleAction` and `RuleDecision.SecurityRuleAction`. -/
def toSpecRuleAction : GeneratedSecurityRuleAction → SecurityRuleAction
  | .allow => .allow
  | .ask => .ask
  | .block => .block
  | .preprocess => .preprocess
  | .rewrite => .rewrite
  | .postprocess => .postprocess

def fromSpecRuleAction : SecurityRuleAction → GeneratedSecurityRuleAction
  | .allow => .allow
  | .ask => .ask
  | .block => .block
  | .preprocess => .preprocess
  | .rewrite => .rewrite
  | .postprocess => .postprocess

def decodeRuntimeEventType (raw : UInt8) : RuntimeSecurityEventType :=
  match KnownSecurityEventType.ofTag? raw with
  | some ev => toRuntimeEventType ev
  | none => .httpRequest

@[export capsem_lean_decision_rank]
def capsemLeanDecisionRank (kind : UInt8) : UInt8 :=
  UInt8.ofNat (decodeDecisionKind kind).rank

@[export capsem_lean_decision_merge]
def capsemLeanDecisionMerge (selfKind reqKind : UInt8) : UInt8 :=
  encodeDecisionKind ((decodeDecisionKind selfKind).merge (decodeDecisionKind reqKind))

@[export capsem_lean_requested_decision_for_rule]
def capsemLeanRequestedDecisionForRule (ruleAction : UInt8) : UInt8 :=
  encodeDecisionKind (requestedDecisionForRule (decodeRuleAction ruleAction))

@[export capsem_lean_decision_stage_for_rule]
def capsemLeanDecisionStageForRule (ruleAction : UInt8) : UInt8 :=
  encodeDecisionStage (decisionStageForRule (decodeRuleAction ruleAction))

@[export capsem_lean_requested_boundary_decision]
def capsemLeanRequestedBoundaryDecision (hasRule ruleAction eventTypeTag : UInt8) : UInt8 :=
  let rule? : Option CompiledSecurityRuleView :=
    if hasRule != 0 then
      some { ruleId := "", name := "", action := decodeRuleAction ruleAction, reason := none }
    else
      none
  encodeDecisionKind (requestedBoundaryDecision rule? (decodeRuntimeEventType eventTypeTag))

@[export capsem_lean_apply_event_decision]
def capsemLeanApplyEventDecision (eventEffective enfAction : UInt8) : UInt8 :=
  let ev : SecurityEventView := {
    eventType := .httpRequest
    decision := { effective := decodeDecisionKind eventEffective }
  }
  let enf : SecurityEnforcementDecision := {
    action := decodeEnforcementAction enfAction
    ruleId := none
    ruleName := none
    reason := none
    askId := none
  }
  encodeEnforcementAction (applyEventDecisionActionOnly ev enf).action

/-- Evaluates `SecurityEnforcementDecision::with_ask_resolution` action outcome as a scalar:
    returns `0` (`allow`), `1` (`ask`), `2` (`block`), or `255` (`error`). -/
@[export capsem_lean_ask_resolution_action]
def capsemLeanAskResolutionAction (enfAction askIdMatches status : UInt8) : UInt8 :=
  let enf : SecurityEnforcementDecision := {
    action := decodeEnforcementAction enfAction
    ruleId := none
    ruleName := none
    reason := none
    askId := if askIdMatches != 0 then some "a" else none
  }
  match enf.withAskResolution "a" (decodeAskStatus status) none with
  | .ok resolved => encodeEnforcementAction resolved.action
  | .error _ => 255

/-- Returns `1` iff `checkConjoinComplexity c1 a1 c2 a2` accepts, else `0`. -/
@[export capsem_lean_check_conjoin_complexity]
def capsemLeanCheckConjoinComplexity (c1 a1 c2 a2 : UInt64) : UInt8 :=
  match checkConjoinComplexity c1 a1 c2 a2 with
  | .ok () => 1
  | .error _ => 0

/-- Returns `1` iff `checkDisjoinComplexity c1 a1 c2 a2` accepts, else `0`. -/
@[export capsem_lean_check_disjoin_complexity]
def capsemLeanCheckDisjoinComplexity (c1 a1 c2 a2 : UInt64) : UInt8 :=
  match checkDisjoinComplexity c1 a1 c2 a2 with
  | .ok () => 1
  | .error _ => 0

/-! ## Tier C: Generated Schema Scalar & Lookup Exports -/

@[export capsem_lean_policy_field_count]
def capsemLeanPolicyFieldCount (_unused : UInt8) : UInt32 :=
  UInt32.ofNat policyCelFieldCount

@[export capsem_lean_event_type_count]
def capsemLeanEventTypeCount (_unused : UInt8) : UInt32 :=
  UInt32.ofNat knownSecurityEventTypeCount

@[export capsem_lean_rule_action_count]
def capsemLeanRuleActionCount (_unused : UInt8) : UInt32 :=
  UInt32.ofNat generatedSecurityRuleActionCount

@[export capsem_lean_max_compiled_clauses]
def capsemLeanMaxCompiledClauses (_unused : UInt8) : UInt64 :=
  UInt64.ofNat generatedMaxCompiledClauses

@[export capsem_lean_max_compiled_atoms]
def capsemLeanMaxCompiledAtoms (_unused : UInt8) : UInt64 :=
  UInt64.ofNat generatedMaxCompiledAtoms

@[export capsem_lean_policy_field_is_validity]
def capsemLeanPolicyFieldIsValidity (tag : UInt16) : UInt8 :=
  match PolicyCelField.ofTag? tag with
  | some f => if f.isValidityField then 1 else 0
  | none => 255

@[export capsem_lean_event_type_is_default_deny]
def capsemLeanEventTypeIsDefaultDeny (eventTypeTag : UInt8) : UInt8 :=
  match KnownSecurityEventType.ofTag? eventTypeTag with
  | some ev =>
    if requestedBoundaryDecision none (toRuntimeEventType ev) == .block then 1 else 0
  | none => 255

@[export capsem_lean_is_known_cel_field]
def capsemLeanIsKnownCelField (field : String) : UInt8 :=
  if isKnownPolicyCelField field then 1 else 0

@[export capsem_lean_cel_field_tag]
def capsemLeanCelFieldTag (field : String) : UInt16 :=
  policyCelFieldTagOrInvalid field

@[export capsem_lean_is_known_event_type]
def capsemLeanIsKnownEventType (ev : String) : UInt8 :=
  if isKnownSecurityEventType ev then 1 else 0

/-! ## Tier B: In-Process `RuleDecision` Differential Oracle -/

def parseDecisionKindStr : String → Option SecurityDecisionKind
  | "allow" => some .allow
  | "ask" => some .ask
  | "block" => some .block
  | _ => none

def showDecisionKindStr : SecurityDecisionKind → String
  | .allow => "allow"
  | .ask => "ask"
  | .block => "block"

def showEnforcementActionStr : SecurityEnforcementAction → String
  | .allow => "allow"
  | .ask => "ask"
  | .block => "block"

def parseEnforcementActionStr : String → Option SecurityEnforcementAction
  | "allow" => some .allow
  | "ask" => some .ask
  | "block" => some .block
  | _ => none

def parseRuleActionStr (s : String) : Option SecurityRuleAction :=
  (GeneratedSecurityRuleAction.fromStr? s).map toSpecRuleAction

def parseAskStatusStr : String → Option SecurityAskStatus
  | "pending" => some .pending
  | "approved" => some .approved
  | "denied" => some .denied
  | _ => none

def parseEventTypeStr (s : String) : Option RuntimeSecurityEventType :=
  (KnownSecurityEventType.fromStr? s).map toRuntimeEventType

def parseOptStr (s : String) : Option String :=
  if s == "NONE" then none else some s

def showOptStr : Option String → String
  | none => "NONE"
  | some s => s

def parseDecisionList (s : String) : Option (List SecurityDecisionKind) :=
  if s == "-" || s == "" then
    some []
  else
    (s.splitOn ",").mapM parseDecisionKindStr

def parseRule (s : String) : Option CompiledSecurityRuleView :=
  match s.splitOn ":" with
  | [actStr, rid, rname, rsn] =>
    match parseRuleActionStr actStr with
    | some act =>
      some {
        ruleId := rid
        name := rname
        action := act
        reason := parseOptStr rsn
      }
    | none => none
  | _ => none

def parseRules (s : String) : Option (List CompiledSecurityRuleView) :=
  if s == "-" || s == "" then
    some []
  else
    (s.splitOn ";").mapM parseRule

def runBoundaryQuery (escalated : Bool) (evStr preStr rulesStr postStr : String) : String :=
  match parseEventTypeStr evStr, parseDecisionList preStr, parseRules rulesStr, parseDecisionList postStr with
  | some evType, some preReqs, some rules, some postReqs =>
    let evalView : SecurityRuleEvaluationView := { matchedRules := rules }
    let ev0 : SecurityEventView := { eventType := evType, decision := SecurityDecisionState.init }
    let (enf, evFinal) :=
      if escalated then
        evaluateBoundaryDecision evalView preReqs postReqs ev0
      else
        evaluateBoundaryDecisionUpstream evalView preReqs postReqs ev0
    String.intercalate "\t" [
      "OK",
      showEnforcementActionStr enf.action,
      if enf.isAllowed then "true" else "false",
      showOptStr enf.ruleId,
      showOptStr enf.ruleName,
      showOptStr enf.reason,
      showOptStr enf.askId,
      showDecisionKindStr evFinal.decision.effective
    ]
  | _, _, _, _ => "ERR\tinvalid_eval_boundary_args"

def handleRuleDecisionQuery (line : String) : String :=
  let fields := line.splitOn "\t"
  match fields with
  | ["EVAL_BOUNDARY", evStr, preStr, rulesStr, postStr] =>
    runBoundaryQuery false evStr preStr rulesStr postStr
  | ["EVAL_BOUNDARY_ESCALATED", evStr, preStr, rulesStr, postStr] =>
    runBoundaryQuery true evStr preStr rulesStr postStr
  | ["EVAL_ASK_RES", actStr, ridStr, rnameStr, rsnStr, aidStr, evPostStr, resAid, statusStr, resRsnStr] =>
    match parseEnforcementActionStr actStr, parseDecisionList evPostStr, parseAskStatusStr statusStr with
    | some act, some postReqs, some status =>
      let enf0 : SecurityEnforcementDecision := {
        action := act
        ruleId := parseOptStr ridStr
        ruleName := parseOptStr rnameStr
        reason := parseOptStr rsnStr
        askId := parseOptStr aidStr
      }
      let evPost : SecurityEventView := {
        eventType := .httpRequest
        decision := SecurityDecisionState.init.requestMany postReqs
      }
      let enf1 := applyEventDecisionActionOnly evPost enf0
      match enf1.withAskResolution resAid status (parseOptStr resRsnStr) with
      | .ok resolved =>
        String.intercalate "\t" [
          "OK",
          showEnforcementActionStr resolved.action,
          if resolved.isAllowed then "true" else "false",
          showOptStr resolved.ruleId,
          showOptStr resolved.ruleName,
          showOptStr resolved.reason,
          showOptStr resolved.askId
        ]
      | .error msg => s!"ERR\t{msg}"
    | _, _, _ => "ERR\tinvalid_eval_ask_res_args"
  | ["EVAL_MERGE_SEQ", initStr, reqsStr] =>
    match parseDecisionKindStr initStr, parseDecisionList reqsStr with
    | some initKind, some reqs =>
      let st0 : SecurityDecisionState := { effective := initKind }
      let stFinal := st0.requestMany reqs
      s!"OK\t{showDecisionKindStr stFinal.effective}"
    | _, _ => "ERR\tinvalid_eval_merge_seq_args"
  | _ => "ERR\tunknown_command"

@[export capsem_lean_oracle_rule_decision]
def capsemLeanOracleRuleDecision (req : String) : String :=
  handleRuleDecisionQuery req

/-! ## Tier B: In-Process `CelDnfSigma` Differential Oracle -/

def hexDigit? (c : Char) : Option Nat :=
  let n := c.toNat
  if '0'.toNat ≤ n && n ≤ '9'.toNat then some (n - '0'.toNat)
  else if 'a'.toNat ≤ n && n ≤ 'f'.toNat then some (10 + n - 'a'.toNat)
  else if 'A'.toNat ≤ n && n ≤ 'F'.toNat then some (10 + n - 'A'.toNat)
  else none

def takeHex (count : Nat) (cs : List Char) : Except String (Nat × List Char) :=
  let rec go : Nat → Nat → List Char → Except String (Nat × List Char)
    | 0, acc, rest => .ok (acc, rest)
    | _ + 1, _, [] => .error s!"CEL string literal escape needs {count} hex digits"
    | k + 1, acc, c :: rest =>
      match hexDigit? c with
      | some d => go k (acc * 16 + d) rest
      | none => .error s!"CEL string literal escape needs {count} hex digits"
  go count 0 cs

def charFromCode (code : Nat) : Except String Char :=
  if code < 0xD800 || (0xE000 ≤ code && code ≤ 0x10FFFF) then
    .ok (Char.ofNat code)
  else
    .error "CEL string literal escape is not a character"

def decodeStringLiteralFuel (q : Char) : Nat → List Char → List Char → Except String String
  | 0, _, _ => .error "policy condition has an unterminated string literal"
  | _ + 1, _, [] => .error "policy condition has an unterminated string literal"
  | fuel + 1, accRev, c :: rest =>
    if c == q then
      if (trimChars rest).isEmpty then
        .ok (String.ofList accRev.reverse)
      else
        .error "CEL string literal has trailing content"
    else if c != '\\' then
      decodeStringLiteralFuel q fuel (c :: accRev) rest
    else
      match rest with
      | [] => .error "policy condition has an unterminated string literal"
      | esc :: afterEsc =>
        if esc == '\\' || esc == '"' || esc == '\'' || esc == '/' then
          decodeStringLiteralFuel q fuel (esc :: accRev) afterEsc
        else if esc == 'n' then
          decodeStringLiteralFuel q fuel ('\n' :: accRev) afterEsc
        else if esc == 't' then
          decodeStringLiteralFuel q fuel ('\t' :: accRev) afterEsc
        else if esc == 'r' then
          decodeStringLiteralFuel q fuel ('\r' :: accRev) afterEsc
        else if esc == 'x' then do
          let (code, rem) ← takeHex 2 afterEsc
          let ch ← charFromCode code
          decodeStringLiteralFuel q fuel (ch :: accRev) rem
        else if esc == 'u' then do
          let (code, rem) ← takeHex 4 afterEsc
          if 0xD800 ≤ code && code ≤ 0xDBFF then
            match rem with
            | '\\' :: 'u' :: rem2 => do
              let (low, rem3) ← takeHex 4 rem2
              if 0xDC00 ≤ low && low ≤ 0xDFFF then
                let cp := 0x10000 + ((code - 0xD800) * 1024) + (low - 0xDC00)
                let ch ← charFromCode cp
                decodeStringLiteralFuel q fuel (ch :: accRev) rem3
              else
                .error "CEL string literal has an invalid surrogate pair escape"
            | _ => .error "CEL string literal has a lone high surrogate escape"
          else do
            let ch ← charFromCode code
            decodeStringLiteralFuel q fuel (ch :: accRev) rem
        else if esc == 'U' then do
          let (code, rem) ← takeHex 8 afterEsc
          let ch ← charFromCode code
          decodeStringLiteralFuel q fuel (ch :: accRev) rem
        else
          decodeStringLiteralFuel q fuel (esc :: '\\' :: accRev) afterEsc

def parseStringLiteral (raw : String) : Except String String :=
  match trimChars raw.toList with
  | '"' :: rest => decodeStringLiteralFuel '"' (rest.length + 1) [] rest
  | '\'' :: rest => decodeStringLiteralFuel '\'' (rest.length + 1) [] rest
  | _ => .error "CEL comparison value must be a string literal"

def findOperatorLoop
    (op : List Char)
    (quote : Option Char)
    (escaped : Bool)
    (idx : Nat) : List Char → Except String (Option Nat)
  | [] =>
    if quote.isSome then .error "policy condition has an unterminated string literal"
    else .ok none
  | c :: rest =>
    match quote with
    | some q =>
      let (nq, ne) :=
        if escaped then (some q, false)
        else if c == '\\' then (some q, true)
        else if c == q then (none, false)
        else (some q, false)
      findOperatorLoop op nq ne (idx + 1) rest
    | none =>
      if c == '\'' || c == '"' then
        findOperatorLoop op (some c) false (idx + 1) rest
      else if op.isPrefixOf (c :: rest) then
        .ok (some idx)
      else
        findOperatorLoop op none false (idx + 1) rest

def findSubstringIdx (haystack needle : List Char) : Option Nat :=
  let rec go (idx : Nat) : List Char → Option Nat
    | [] => none
    | xs@(_ :: rest) =>
      if needle.isPrefixOf xs then some idx
      else go (idx + 1) rest
  go 0 haystack

def parseMethodCall (atom method : String) : Except String (Option (String × String)) :=
  let cs := atom.toList
  let needle := (s!".{method}(").toList
  match findSubstringIdx cs needle with
  | none => .ok none
  | some idx =>
    let field := String.ofList (trimChars (cs.take idx))
    let rest := trimChars (cs.drop (idx + needle.length))
    match rest.reverse with
    | ')' :: argRev =>
      if field.isEmpty then .error s!"CEL {method}() call is missing its receiver"
      else .ok (some (field, String.ofList (trimChars argRev.reverse)))
    | _ => .error s!"CEL {method}() call is missing ')'"

def parseZeroArgMethodCall (atom method : String) : Except String (Option String) :=
  let cs := atom.toList
  let needle := (s!".{method}(").toList
  match findSubstringIdx cs needle with
  | none => .ok none
  | some idx =>
    let field := String.ofList (trimChars (cs.take idx))
    let rest := String.ofList (trimChars (cs.drop (idx + needle.length)))
    if rest != ")" then .error s!"CEL {method}() does not accept arguments"
    else if field.isEmpty then .error s!"CEL {method}() call is missing its receiver"
    else .ok (some field)

def isAsciiIdentChar (c : Char) : Bool :=
  let n := c.toNat
  ('a'.toNat ≤ n && n ≤ 'z'.toNat) ||
  ('A'.toNat ≤ n && n ≤ 'Z'.toNat) ||
  ('0'.toNat ≤ n && n ≤ '9'.toNat) ||
  c == '_' || c == '.'

def validateFieldName (field : String) : Except String Unit :=
  if field.isEmpty then
    .error "policy condition names an empty field"
  else if (field.splitOn ".").any (·.isEmpty) || !field.toList.all isAsciiIdentChar then
    .error s!"policy condition field '{field}' is not a dotted identifier"
  else
    .ok ()

def parseAtomBase (atom : String) : Except String ConditionAtom := do
  let cs := trimChars atom.toList
  let trimmed := String.ofList cs
  if "has(".toList.isPrefixOf cs && cs.getLast? == some ')' then
    let inner := String.ofList (trimChars ((cs.drop 4).dropLast))
    validateFieldName inner
    return .has inner
  for method in ["contains", "endsWith", "startsWith"] do
    match ← parseMethodCall trimmed method with
    | some (field, arg) =>
      validateFieldName field
      let expected ← parseStringLiteral arg
      let m :=
        if method == "contains" then StringMethod.contains expected
        else if method == "endsWith" then StringMethod.endsWith expected
        else StringMethod.startsWith expected
      return .stringMethod field m
    | none => pure ()
  match ← parseZeroArgMethodCall trimmed "contains_pii" with
  | some field =>
    validateFieldName field
    return .containsPii field
  | none => pure ()
  match ← findOperatorLoop ['=', '='] none false 0 cs with
  | some idx =>
    let field := String.ofList (trimChars (cs.take idx))
    let rhs := String.ofList (trimChars (cs.drop (idx + 2)))
    validateFieldName field
    let expected ← parseStringLiteral rhs
    return .comparison field .eq expected
  | none => pure ()
  match ← findOperatorLoop ['!', '='] none false 0 cs with
  | some idx =>
    let field := String.ofList (trimChars (cs.take idx))
    let rhs := String.ofList (trimChars (cs.drop (idx + 2)))
    validateFieldName field
    let expected ← parseStringLiteral rhs
    return .comparison field .notEq expected
  | none => pure ()
  .error s!"unsupported CEL condition term: {trimmed}"

def parseAtom (atom : String) : Except String ConditionAtom := do
  let cs := trimChars atom.toList
  match cs with
  | '!' :: rest =>
    let restStr := String.ofList (trimChars rest)
    let inner ← stripOuterGrouping restStr
    let a ← parseAtomBase inner
    return .notAtom a
  | _ => parseAtomBase (String.ofList cs)

def unescapeWire (s : String) : String :=
  let rec go : List Char → List Char → String
    | acc, [] => String.ofList acc.reverse
    | acc, '\\' :: 'n' :: rest => go ('\n' :: acc) rest
    | acc, '\\' :: 't' :: rest => go ('\t' :: acc) rest
    | acc, '\\' :: 'r' :: rest => go ('\r' :: acc) rest
    | acc, '\\' :: '\\' :: rest => go ('\\' :: acc) rest
    | acc, '\\' :: 'p' :: rest => go ('|' :: acc) rest
    | acc, '\\' :: 's' :: rest => go (';' :: acc) rest
    | acc, '\\' :: 'c' :: rest => go (',' :: acc) rest
    | acc, '\\' :: 'e' :: rest => go ('=' :: acc) rest
    | acc, c :: rest => go (c :: acc) rest
  go [] s.toList

def parseSubject (spec : String) : Valuation :=
  if spec == "-" || spec.isEmpty then
    fun _ => none
  else
    let entries := (spec.splitOn ";").filterMap fun item =>
      match item.splitOn "=" with
      | [k, v] =>
        let key := unescapeWire k
        if v == "P" then some (key, PolicyValue.present)
        else if v == "B:true" then some (key, PolicyValue.bool true)
        else if v == "B:false" then some (key, PolicyValue.bool false)
        else if v.startsWith "S:" then some (key, PolicyValue.str (unescapeWire (String.ofList (v.toList.drop 2))))
        else none
      | _ => none
    fun f => (entries.find? (fun p => p.1 == f)).map (·.2)

def defaultOracle : AtomOracle :=
  { regexMatch := fun _ _ => false
    looksLikePii := fun s => strContains s "@" }

def parseSigmaSelection (s : String) : SigmaSelection :=
  (s.splitOn ";").filterMap fun item =>
    match item.splitOn "=" with
    | [k, vs] =>
      let vals := (vs.splitOn ",").map unescapeWire
      some { field := unescapeWire k, values := vals }
    | _ => none

def evalCelDirect (raw subjEnc : String) : String :=
  let σ := parseSubject subjEnc
  match parseExprFuel parseAtom (raw.length + 16) raw with
  | .error e => s!"ERR\t{e}"
  | .ok ast =>
    match compileToDnf ast with
    | .error e => s!"ERR\t{e}"
    | .ok dnf =>
      let astVal := evalAst defaultOracle σ ast
      let dnfVal := evalDnf defaultOracle σ dnf
      if astVal != dnfVal then
        "ERR\tINTERNAL_AST_DNF_MISMATCH"
      else
        let bStr := if dnfVal then "true" else "false"
        s!"OK\t{bStr}\t{dnf.length}\t{totalAtoms dnf}"

def evalSigmaGuardNotDirect (guardEnc selEnc subjEnc : String) : String :=
  let guard := parseSigmaSelection guardEnc
  let sel := parseSigmaSelection selEnc
  let σ := parseSubject subjEnc
  let cond : SigmaCond := .and (.sel guard) (.notSel sel)
  let ideal := evalSigmaCond σ cond
  let buggy :=
    match compileSigmaCondBuggy cond with
    | some e => evalAst defaultOracle σ e
    | none => false
  let fixed :=
    match compileSigmaCondFixed cond with
    | some e => evalAst defaultOracle σ e
    | none => false
  let b := fun x => if x then "true" else "false"
  s!"OK\t{b ideal}\t{b buggy}\t{b fixed}"

def handleCelQuery (line : String) : String :=
  match line.splitOn "\t" with
  | ["EVAL_CEL", rawEnc, subjEnc] =>
    evalCelDirect (unescapeWire rawEnc) subjEnc
  | ["EVAL_SIGMA_GUARD_NOT", guardEnc, selEnc, subjEnc] =>
    evalSigmaGuardNotDirect guardEnc selEnc subjEnc
  | ["CHECK_CONJOIN", c1s, a1s, c2s, a2s] =>
    match c1s.toNat?, a1s.toNat?, c2s.toNat?, a2s.toNat? with
    | some c1, some a1, some c2, some a2 =>
      match checkConjoinComplexity (UInt64.ofNat c1) (UInt64.ofNat a1) (UInt64.ofNat c2) (UInt64.ofNat a2) with
      | .ok () => "OK\taccept"
      | .error e => s!"OK\treject\t{e}"
    | _, _, _, _ => "ERR\tinvalid_nat"
  | _ => "ERR\tunknown_command"

@[export capsem_lean_oracle_cel]
def capsemLeanOracleCel (req : String) : String :=
  handleCelQuery req

/-- Direct zero-escaping CEL evaluation entrypoint (`raw` is unescaped CEL source). -/
@[export capsem_lean_eval_cel_direct]
def capsemLeanEvalCelDirect (raw subjEnc : String) : String :=
  evalCelDirect raw subjEnc

/-- Direct multi-argument Sigma `guard and not selection` evaluation entrypoint. -/
@[export capsem_lean_eval_sigma_direct]
def capsemLeanEvalSigmaDirect (guardEnc selEnc subjEnc : String) : String :=
  evalSigmaGuardNotDirect guardEnc selEnc subjEnc

end Capsem.LeanCabiOracle.Ffi
