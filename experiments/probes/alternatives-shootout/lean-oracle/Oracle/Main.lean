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

/-!
# Streaming Lean 4 Differential Oracle for `Capsem.RuleDecision`

Reads line-delimited queries on `stdin`, evaluates the exact pure Lean 4
definitions from `starter-rule-decision/RuleDecision/Spec.lean`,
and writes compact tab-separated responses on `stdout`.
-/

namespace Capsem.Oracle

open Capsem.RuleDecision

private def parseDecisionKind : String → Option SecurityDecisionKind
  | "allow" => some .allow
  | "ask" => some .ask
  | "block" => some .block
  | _ => none

private def showDecisionKind : SecurityDecisionKind → String
  | .allow => "allow"
  | .ask => "ask"
  | .block => "block"

private def showEnforcementAction : SecurityEnforcementAction → String
  | .allow => "allow"
  | .ask => "ask"
  | .block => "block"

private def parseEnforcementAction : String → Option SecurityEnforcementAction
  | "allow" => some .allow
  | "ask" => some .ask
  | "block" => some .block
  | _ => none

private def parseRuleAction : String → Option SecurityRuleAction
  | "allow" => some .allow
  | "ask" => some .ask
  | "block" => some .block
  | "preprocess" => some .preprocess
  | "rewrite" => some .rewrite
  | "postprocess" => some .postprocess
  | _ => none

private def parseAskStatus : String → Option SecurityAskStatus
  | "pending" => some .pending
  | "approved" => some .approved
  | "denied" => some .denied
  | _ => none

private def parseEventType : String → Option RuntimeSecurityEventType
  | "network.connect" => some .networkConnect
  | "network.connect_result" => some .networkConnectResult
  | "network.close" => some .networkClose
  | "network.lifecycle" => some .networkLifecycle
  | "network.probe" => some .networkProbe
  | "network.probe_result" => some .networkProbeResult
  | "http.request" => some .httpRequest
  | "model.call" => some .modelCall
  | "mcp.tool_call" => some .mcpToolCall
  | "mcp.tool_list" => some .mcpToolList
  | "mcp.event" => some .mcpEvent
  | "dns.query" => some .dnsQuery
  | "file.event" => some .fileEvent
  | "file.import" => some .fileImport
  | "file.export" => some .fileExport
  | "process.exec" => some .processExec
  | "process.exec_complete" => some .processExecComplete
  | "process.audit" => some .processAudit
  | "credential.substitution" => some .credentialSubstitution
  | "security.rule" => some .securityRule
  | "security.ask" => some .securityAsk
  | _ => none

private def parseOptStr (s : String) : Option String :=
  if s == "NONE" then none else some s

private def showOptStr : Option String → String
  | none => "NONE"
  | some s => s

private def parseDecisionList (s : String) : Option (List SecurityDecisionKind) :=
  if s == "-" || s == "" then
    some []
  else
    (s.splitOn ",").mapM parseDecisionKind

private def parseRule (s : String) : Option CompiledSecurityRuleView :=
  match s.splitOn ":" with
  | [actStr, rid, rname, rsn] =>
    match parseRuleAction actStr with
    | some act =>
      some {
        ruleId := rid
        name := rname
        action := act
        reason := parseOptStr rsn
      }
    | none => none
  | _ => none

private def parseRules (s : String) : Option (List CompiledSecurityRuleView) :=
  if s == "-" || s == "" then
    some []
  else
    (s.splitOn ";").mapM parseRule

private def runBoundaryQuery (escalated : Bool) (evStr preStr rulesStr postStr : String) : String :=
  match parseEventType evStr, parseDecisionList preStr, parseRules rulesStr, parseDecisionList postStr with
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
      showEnforcementAction enf.action,
      if enf.isAllowed then "true" else "false",
      showOptStr enf.ruleId,
      showOptStr enf.ruleName,
      showOptStr enf.reason,
      showOptStr enf.askId,
      showDecisionKind evFinal.decision.effective
    ]
  | _, _, _, _ => "ERR\tinvalid_eval_boundary_args"

private def handleLine (line : String) : String :=
  let fields := line.splitOn "\t"
  match fields with
  | ["EVAL_BOUNDARY", evStr, preStr, rulesStr, postStr] =>
    runBoundaryQuery false evStr preStr rulesStr postStr
  | ["EVAL_BOUNDARY_ESCALATED", evStr, preStr, rulesStr, postStr] =>
    runBoundaryQuery true evStr preStr rulesStr postStr
  | ["EVAL_ASK_RES", actStr, ridStr, rnameStr, rsnStr, aidStr, evPostStr, resAid, statusStr, resRsnStr] =>
    match parseEnforcementAction actStr, parseDecisionList evPostStr, parseAskStatus statusStr with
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
          showEnforcementAction resolved.action,
          if resolved.isAllowed then "true" else "false",
          showOptStr resolved.ruleId,
          showOptStr resolved.ruleName,
          showOptStr resolved.reason,
          showOptStr resolved.askId
        ]
      | .error msg => s!"ERR\t{msg}"
    | _, _, _ => "ERR\tinvalid_eval_ask_res_args"
  | ["EVAL_MERGE_SEQ", initStr, reqsStr] =>
    match parseDecisionKind initStr, parseDecisionList reqsStr with
    | some initKind, some reqs =>
      let st0 : SecurityDecisionState := { effective := initKind }
      let stFinal := st0.requestMany reqs
      s!"OK\t{showDecisionKind stFinal.effective}"
    | _, _ => "ERR\tinvalid_eval_merge_seq_args"
  | _ => "ERR\tunknown_command"

end Capsem.Oracle

public def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut done := false
  while !done do
    let line ← stdin.getLine
    if line.isEmpty then
      done := true
    else
      let trimmed := (line.replace "\r" "").replace "\n" ""
      if !trimmed.isEmpty then
        stdout.putStrLn (Capsem.Oracle.handleLine trimmed)
        stdout.flush
