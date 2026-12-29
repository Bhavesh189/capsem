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

public import CelDnfSigma.Spec

/-!
# Streaming Native Lean 4 Differential Oracle (`cel_oracle`)

Executes the exact pure Lean 4 `CelDnfSigma.Spec` functions (`parseExprFuel`,
`compileToDnf`, `evalAst`, `evalDnf`, `compileSigmaCondBuggy`,
`compileSigmaCondFixed`, `evalSigmaCond`, `checkConjoinComplexity`) over
line-delimited `stdin`/`stdout` queries for the >=10,000-case live
`capsem-config` differential `proptest!` harness.
-/

namespace Capsem.CelDnfSigma.Oracle

open Capsem.CelDnfSigma

/-! ### String Literal Decoder (mirrors `condition.rs:561-628`) -/

private def hexDigit? (c : Char) : Option Nat :=
  let n := c.toNat
  if '0'.toNat ≤ n && n ≤ '9'.toNat then some (n - '0'.toNat)
  else if 'a'.toNat ≤ n && n ≤ 'f'.toNat then some (10 + n - 'a'.toNat)
  else if 'A'.toNat ≤ n && n ≤ 'F'.toNat then some (10 + n - 'A'.toNat)
  else none

private def takeHex (count : Nat) (cs : List Char) : Except String (Nat × List Char) :=
  let rec go : Nat → Nat → List Char → Except String (Nat × List Char)
    | 0, acc, rest => .ok (acc, rest)
    | _ + 1, _, [] => .error s!"CEL string literal escape needs {count} hex digits"
    | k + 1, acc, c :: rest =>
      match hexDigit? c with
      | some d => go k (acc * 16 + d) rest
      | none => .error s!"CEL string literal escape needs {count} hex digits"
  go count 0 cs

private def charFromCode (code : Nat) : Except String Char :=
  if code < 0xD800 || (0xE000 ≤ code && code ≤ 0x10FFFF) then
    .ok (Char.ofNat code)
  else
    .error "CEL string literal escape is not a character"

private def decodeStringLiteralFuel (q : Char) : Nat → List Char → List Char → Except String String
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

private def parseStringLiteral (raw : String) : Except String String :=
  match trimChars raw.toList with
  | '"' :: rest => decodeStringLiteralFuel '"' (rest.length + 1) [] rest
  | '\'' :: rest => decodeStringLiteralFuel '\'' (rest.length + 1) [] rest
  | _ => .error "CEL comparison value must be a string literal"

/-! ### Atom Parser (mirrors `condition.rs:178-231` + verified unary `!`) -/

private def findOperatorLoop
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

private def findSubstringIdx (haystack needle : List Char) : Option Nat :=
  let rec go (idx : Nat) : List Char → Option Nat
    | [] => none
    | xs@(_ :: rest) =>
      if needle.isPrefixOf xs then some idx
      else go (idx + 1) rest
  go 0 haystack

private def parseMethodCall (atom method : String) : Except String (Option (String × String)) :=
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

private def parseZeroArgMethodCall (atom method : String) : Except String (Option String) :=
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

private def isAsciiIdentChar (c : Char) : Bool :=
  let n := c.toNat
  ('a'.toNat ≤ n && n ≤ 'z'.toNat) ||
  ('A'.toNat ≤ n && n ≤ 'Z'.toNat) ||
  ('0'.toNat ≤ n && n ≤ '9'.toNat) ||
  c == '_' || c == '.'

private def validateFieldName (field : String) : Except String Unit :=
  if field.isEmpty then
    .error "policy condition names an empty field"
  else if (field.splitOn ".").any (·.isEmpty) || !field.toList.all isAsciiIdentChar then
    .error s!"policy condition field '{field}' is not a dotted identifier"
  else
    .ok ()

private def parseAtomBase (atom : String) : Except String ConditionAtom := do
  let cs := trimChars atom.toList
  let trimmed := String.ofList cs
  -- has(field)
  if "has(".toList.isPrefixOf cs && cs.getLast? == some ')' then
    let inner := String.ofList (trimChars ((cs.drop 4).dropLast))
    validateFieldName inner
    return .has inner
  -- String methods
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
  -- contains_pii()
  match ← parseZeroArgMethodCall trimmed "contains_pii" with
  | some field =>
    validateFieldName field
    return .containsPii field
  | none => pure ()
  -- Comparison == / !=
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

private def parseAtom (atom : String) : Except String ConditionAtom := do
  let cs := trimChars atom.toList
  match cs with
  | '!' :: rest =>
    let restStr := String.ofList (trimChars rest)
    let inner ← stripOuterGrouping restStr
    let a ← parseAtomBase inner
    return .notAtom a
  | _ => parseAtomBase (String.ofList cs)

/-! ### Wire Deserializers for Oracle Protocol -/

private def unescapeWire (s : String) : String :=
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

/-- Subject encoding: semicolon-separated entries `field=S:<val>` | `field=B:true|false` | `field=P`. -/
private def parseSubject (spec : String) : Valuation :=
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

/-- Simple PII oracle matching `condition.rs:469-471` (`@` check; SSN regex covered separately). -/
private def defaultOracle : AtomOracle :=
  { regexMatch := fun _ _ => false
    looksLikePii := fun s => strContains s "@" }

/-- Parse compact Sigma selection: `field1=v1,v2;field2=v3`. -/
private def parseSigmaSelection (s : String) : SigmaSelection :=
  (s.splitOn ";").filterMap fun item =>
    match item.splitOn "=" with
    | [k, vs] =>
      let vals := (vs.splitOn ",").map unescapeWire
      some { field := unescapeWire k, values := vals }
    | _ => none

/-- Handle one tab-delimited oracle request. -/
private def handleLine (line : String) : String :=
  match line.splitOn "\t" with
  | ["EVAL_CEL", rawEnc, subjEnc] =>
    let raw := unescapeWire rawEnc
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
  | ["EVAL_SIGMA_GUARD_NOT", guardEnc, selEnc, subjEnc] =>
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
  | ["CHECK_CONJOIN", c1s, a1s, c2s, a2s] =>
    match c1s.toNat?, a1s.toNat?, c2s.toNat?, a2s.toNat? with
    | some c1, some a1, some c2, some a2 =>
      match checkConjoinComplexity (UInt64.ofNat c1) (UInt64.ofNat a1) (UInt64.ofNat c2) (UInt64.ofNat a2) with
      | .ok () => "OK\taccept"
      | .error e => s!"OK\treject\t{e}"
    | _, _, _, _ => "ERR\tinvalid_nat"
  | _ => "ERR\tunknown_command"

end Capsem.CelDnfSigma.Oracle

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
        stdout.putStrLn (Capsem.CelDnfSigma.Oracle.handleLine trimmed)
        stdout.flush
