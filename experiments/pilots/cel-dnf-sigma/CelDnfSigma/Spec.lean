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

/-!
# Formal Specification of Capsem `capsem-config` CEL-to-DNF Compiler,
# Complexity Bounds, and Sigma Negation Semantics

Mirrors:
- `crates/capsem-config/src/condition.rs` (`MAX_COMPILED_CLAUSES = 1024`,
  `MAX_COMPILED_ATOMS = 16384`, `check_complexity`, `parse_clauses`,
  `ConditionAtom::evaluate`, `split_top_level_operator`)
- `crates/capsem-config/src/security_rule_profile/sigma.rs` (`selection_clauses`,
  `sigma_condition_to_security_event_match`, `sigma_field_clause`)
- `crates/capsem-config/src/types.rs` (`PolicySubjectValue`, `PolicySubject`)

Zero external Lake dependencies (`leanprover/lean4:v4.36.0`, compatible with `v4.33.1`).
-/

@[expose] public section

namespace Capsem.CelDnfSigma

/-! ## 1. Complexity Ceiling Constants & Non-Overflow 64-bit Arithmetic -/

/-- Maximum compiled DNF clauses (`condition.rs:5`). -/
def MAX_COMPILED_CLAUSES : Nat := 1024

/-- Maximum total compiled atoms across all DNF clauses (`condition.rs:6`). -/
def MAX_COMPILED_ATOMS : Nat := 16384

/-- 64-bit `usize::MAX` (`2^64 - 1`). -/
def USIZE_MAX : Nat := 18446744073709551615

/-- Saturating 64-bit addition (`usize::saturating_add`). -/
def satAdd64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat (min USIZE_MAX (a.toNat + b.toNat))

/-- Saturating 64-bit multiplication (`usize::saturating_mul`). -/
def satMul64 (a b : UInt64) : UInt64 :=
  UInt64.ofNat (min USIZE_MAX (a.toNat * b.toNat))

/-- Complexity gate (`condition.rs:8-14`). -/
def checkComplexity (clauses atoms : UInt64) : Except String Unit :=
  if clauses.toNat > MAX_COMPILED_CLAUSES || atoms.toNat > MAX_COMPILED_ATOMS then
    .error "policy condition is too complex after expanding grouped alternatives"
  else
    .ok ()

/-- Pre-allocation disjunction complexity gate (`condition.rs:108-115`). -/
def checkDisjoinComplexity (c1 a1 c2 a2 : UInt64) : Except String Unit :=
  checkComplexity (satAdd64 c1 c2) (satAdd64 a1 a2)

/-- Pre-allocation conjunction cross-product complexity gate (`condition.rs:130-144`). -/
def checkConjoinComplexity (c1 a1 c2 a2 : UInt64) : Except String Unit :=
  let nextClauses := satMul64 c1 c2
  let nextAtoms := satAdd64 (satMul64 a1 c2) (satMul64 a2 c1)
  checkComplexity nextClauses nextAtoms

/-! ## 2. 3-State `PolicySubjectValue` & Valuation Semantics (`types.rs:354-389`) -/

/-- Exact mirror of `capsem_config::types::PolicySubjectValue`.
    - `str s`: JSON string or stringified number (`as_string() = some s`)
    - `bool b`: JSON boolean (`as_string() = some "true" | some "false"`)
    - `present`: JSON `null`, array, or object (`is_some() = true`, `as_string() = none`) -/
inductive PolicyValue where
  | str (value : String)
  | bool (value : Bool)
  | present
  deriving DecidableEq, Repr

/-- Exact mirror of `PolicySubjectValue::as_string` (`types.rs:361-368`). -/
def PolicyValue.asString : PolicyValue → Option String
  | .str s => some s
  | .bool true => some "true"
  | .bool false => some "false"
  | .present => none

/-- Partial field valuation `σ : Field → Option PolicyValue` (`PolicySubject`). -/
abbrev Valuation := String → Option PolicyValue

/-- Uninterpreted pure oracle for regex matching and PII heuristics so the
    compiler theorems are parametric over any regex/PII implementation. -/
structure AtomOracle where
  regexMatch : String → String → Bool
  looksLikePii : String → Bool

/-! ## 3. Pure String Predicates (UTF-8 Char List Semantics) -/

def listStartsWith {α : Type} [BEq α] (xs pref : List α) : Bool :=
  pref.isPrefixOf xs

def listEndsWith {α : Type} [BEq α] (xs suf : List α) : Bool :=
  suf.reverse.isPrefixOf xs.reverse

def listContainsAux {α : Type} [BEq α] (needle : List α) : List α → Bool
  | [] => needle.isEmpty
  | x :: xs =>
    if needle.isPrefixOf (x :: xs) then true
    else listContainsAux needle xs

def strStartsWith (actual expected : String) : Bool :=
  listStartsWith actual.toList expected.toList

def strEndsWith (actual expected : String) : Bool :=
  listEndsWith actual.toList expected.toList

def strContains (actual expected : String) : Bool :=
  listContainsAux expected.toList actual.toList

/-! ## 4. CEL Atom & Boolean AST (`condition.rs:27-51, 233-280`) -/

inductive StringMethod where
  | matches (pattern : String)
  | contains (expected : String)
  | endsWith (expected : String)
  | startsWith (expected : String)
  deriving DecidableEq, Repr

inductive ComparisonOp where
  | eq
  | notEq
  deriving DecidableEq, Repr

/-- CEL leaf atoms. `has`, `stringMethod`, `containsPii`, `comparison` match
    live `condition.rs:27-43`; `notAtom` models the verified B1 repair (`!(atom)`
    / `!has(f)`). -/
inductive ConditionAtom where
  | has (field : String)
  | stringMethod (field : String) (method : StringMethod)
  | containsPii (field : String)
  | comparison (field : String) (op : ComparisonOp) (expected : String)
  | notAtom (inner : ConditionAtom)
  deriving DecidableEq, Repr

/-- Predicate identifying atoms expressible in unmodified `condition.rs` (no unary `!`). -/
def ConditionAtom.isCurrentConditionRs : ConditionAtom → Bool
  | .has _ => true
  | .stringMethod _ _ => true
  | .containsPii _ => true
  | .comparison _ _ _ => true
  | .notAtom _ => false

/-- Exact mirror of `ConditionAtom::evaluate` (`condition.rs:233-280`), plus
    classical negation for `notAtom`. Note that on `none` OR `some .present`,
    `asString` is `none`, so `stringMethod`, `containsPii`, AND BOTH `eq`/`notEq`
    return `false`! -/
def evalAtom (oracle : AtomOracle) (σ : Valuation) : ConditionAtom → Bool
  | .has field => (σ field).isSome
  | .stringMethod field method =>
    match (σ field).bind PolicyValue.asString with
    | none => false
    | some actual =>
      match method with
      | .matches pat => oracle.regexMatch pat actual
      | .contains exp => strContains actual exp
      | .endsWith exp => strEndsWith actual exp
      | .startsWith exp => strStartsWith actual exp
  | .containsPii field =>
    match (σ field).bind PolicyValue.asString with
    | none => false
    | some actual => oracle.looksLikePii actual
  | .comparison field op expected =>
    match (σ field).bind PolicyValue.asString with
    | none => false
    | some actual =>
      let m := actual == expected
      match op with
      | .eq => m
      | .notEq => !m
  | .notAtom inner => !(evalAtom oracle σ inner)

/-- Recursive CEL boolean AST (`&&`, `||`, leaf atoms). -/
inductive CelExpr where
  | atom (a : ConditionAtom)
  | and (l r : CelExpr)
  | or (l r : CelExpr)
  deriving DecidableEq, Repr

/-- Predicate identifying expressions built solely from unmodified `condition.rs` atoms. -/
def CelExpr.isCurrentConditionRs : CelExpr → Bool
  | .atom a => a.isCurrentConditionRs
  | .and l r => l.isCurrentConditionRs && r.isCurrentConditionRs
  | .or l r => l.isCurrentConditionRs && r.isCurrentConditionRs

/-- Direct recursive boolean AST evaluation `⟦e⟧_AST(σ)`. -/
def evalAst (oracle : AtomOracle) (σ : Valuation) : CelExpr → Bool
  | .atom a => evalAtom oracle σ a
  | .and l r => evalAst oracle σ l && evalAst oracle σ r
  | .or l r => evalAst oracle σ l || evalAst oracle σ r

/-! ## 5. DNF Representation, Complexity Accounting & Compiler (`condition.rs:98-166`) -/

abbrev ConditionClause := List ConditionAtom
abbrev CompiledDnf := List ConditionClause

def totalAtoms (dnf : CompiledDnf) : Nat :=
  dnf.foldl (fun acc cl => acc + cl.length) 0

def evalClause (oracle : AtomOracle) (σ : Valuation) (clause : ConditionClause) : Bool :=
  clause.all (evalAtom oracle σ)

def evalDnf (oracle : AtomOracle) (σ : Valuation) (dnf : CompiledDnf) : Bool :=
  dnf.any (evalClause oracle σ)

def dnfDisjoin (lhs rhs : CompiledDnf) : Except String CompiledDnf := do
  checkDisjoinComplexity
    (UInt64.ofNat lhs.length)
    (UInt64.ofNat (totalAtoms lhs))
    (UInt64.ofNat rhs.length)
    (UInt64.ofNat (totalAtoms rhs))
  .ok (lhs ++ rhs)

def dnfConjoin (lhs rhs : CompiledDnf) : Except String CompiledDnf := do
  checkConjoinComplexity
    (UInt64.ofNat lhs.length)
    (UInt64.ofNat (totalAtoms lhs))
    (UInt64.ofNat rhs.length)
    (UInt64.ofNat (totalAtoms rhs))
  .ok (lhs.flatMap fun c1 => rhs.map fun c2 => c1 ++ c2)

/-- AST-to-DNF compiler mirroring `parse_clauses` (`condition.rs:98-166`). -/
def compileToDnf : CelExpr → Except String CompiledDnf
  | .atom a => do
    checkComplexity 1 1
    .ok [[a]]
  | .or l r => do
    let dl ← compileToDnf l
    let dr ← compileToDnf r
    dnfDisjoin dl dr
  | .and l r => do
    let dl ← compileToDnf l
    let dr ← compileToDnf r
    dnfConjoin dl dr

/-! ## 6. Top-Level Operator Scanner (`split_top_level_operator`, `condition.rs:310-374`) -/

def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def trimChars (cs : List Char) : List Char :=
  let dropLead := cs.dropWhile isAsciiSpace
  (dropLead.reverse.dropWhile isAsciiSpace).reverse

def dropPrefixLen {α : Type} (n : Nat) (xs : List α) : List α :=
  xs.drop n

/-- Exact structural model of `split_top_level_operator` (`condition.rs:310-374`),
    respecting single/double quotes, backslash escapes (`escaped`), and nested
    parentheses (`parenDepth`). Structural fuel recursion ensures clean kernel
    reduction with zero well-founded recursion overhead. -/
def splitTopLevelFuel
    (op : List Char)
    : Nat → Option Char → Bool → Nat → List Char → List (List Char) → List Char → Except String (List (List Char))
  | 0, _, _, _, _, _, _ => .error "scanner fuel exhausted"
  | _ + 1, quote, _, parenDepth, curRev, accRev, [] =>
    if quote.isSome then
      .error "policy condition has an unterminated string literal"
    else if parenDepth != 0 then
      .error "policy condition has unmatched '('"
    else
      let atom := trimChars curRev.reverse
      if atom.isEmpty then
        .error "policy condition contains an empty CEL term"
      else
        .ok ((atom :: accRev).reverse)
  | fuel + 1, quote, escaped, parenDepth, curRev, accRev, c :: rest =>
    match quote with
    | some activeQuote =>
      let (nextQuote, nextEscaped) :=
        if escaped then
          (some activeQuote, false)
        else if c == '\\' then
          (some activeQuote, true)
        else if c == activeQuote then
          (none, false)
        else
          (some activeQuote, false)
      splitTopLevelFuel op fuel nextQuote nextEscaped parenDepth (c :: curRev) accRev rest
    | none =>
      if c == '\'' || c == '"' then
        splitTopLevelFuel op fuel (some c) false parenDepth (c :: curRev) accRev rest
      else if c == '(' then
        splitTopLevelFuel op fuel none false (parenDepth + 1) (c :: curRev) accRev rest
      else if c == ')' then
        match parenDepth with
        | 0 => .error "policy condition has unmatched ')'"
        | d + 1 => splitTopLevelFuel op fuel none false d (c :: curRev) accRev rest
      else if parenDepth == 0 && op.isPrefixOf (c :: rest) then
        let atom := trimChars curRev.reverse
        if atom.isEmpty then
          .error "policy condition contains an empty CEL term"
        else
          splitTopLevelFuel op fuel none false 0 [] (atom :: accRev) ((c :: rest).drop op.length)
      else
        splitTopLevelFuel op fuel none false parenDepth (c :: curRev) accRev rest

def splitTopLevel (input op : String) : Except String (List String) :=
  let opList := op.toList
  if opList.isEmpty then
    .error "operator must not be empty"
  else
    let chars := input.toList
    match splitTopLevelFuel opList (chars.length + 1) none false 0 [] [] chars with
    | .ok chunks => .ok (chunks.map String.ofList)
    | .error e => .error e

/-- Check whether outer `(` ... `)` wrap the entire string (`condition.rs:390-430`). -/
def outerParensWrapLoop
    (quote : Option Char)
    (escaped : Bool)
    (depth : Nat)
    (rem : List Char) : Except String Bool :=
  match rem with
  | [] =>
    if quote.isSome then .error "policy condition has an unterminated string literal"
    else if depth != 0 then .error "policy condition has unmatched '('"
    else .ok true
  | c :: rest =>
    match quote with
    | some q =>
      let (nq, ne) :=
        if escaped then (some q, false)
        else if c == '\\' then (some q, true)
        else if c == q then (none, false)
        else (some q, false)
      outerParensWrapLoop nq ne depth rest
    | none =>
      if c == '\'' || c == '"' then outerParensWrapLoop (some c) false depth rest
      else if c == '(' then outerParensWrapLoop none false (depth + 1) rest
      else if c == ')' then
        match depth with
        | 0 => .error "policy condition has unmatched ')'"
        | 1 =>
          if rest.isEmpty then .ok true else .ok false
        | d + 2 => outerParensWrapLoop none false (d + 1) rest
      else outerParensWrapLoop none false depth rest

def stripOuterGroupingFuel : Nat → String → Except String String
  | 0, s => .ok (String.ofList (trimChars s.toList))
  | fuel + 1, s =>
    let trimmedList := trimChars s.toList
    match trimmedList with
    | '(' :: rest =>
      if rest.getLast? == some ')' then do
        let wraps ← outerParensWrapLoop none false 0 trimmedList
        if wraps then
          let inner := String.ofList (rest.dropLast)
          stripOuterGroupingFuel fuel inner
        else
          .ok (String.ofList trimmedList)
      else
        .ok (String.ofList trimmedList)
    | _ => .ok (String.ofList trimmedList)

def stripOuterGrouping (s : String) : Except String String :=
  stripOuterGroupingFuel (s.length + 1) s

/-- Precedence-preserving structural parse from raw string into `CelExpr` given
    an atom parser (`||` has strictly lower precedence than `&&`, matching
    `parse_clauses` lines 103 vs 121). -/
def parseExprFuel
    (parseAtom : String → Except String ConditionAtom)
    : Nat → String → Except String CelExpr
  | 0, _ => .error "expression nesting depth exceeded"
  | fuel + 1, raw => do
    let s ← stripOuterGrouping raw
    let disj ← splitTopLevel s "||"
    match disj with
    | [] => .error "policy condition contains an empty CEL term"
    | [single] =>
      let conj ← splitTopLevel single "&&"
      match conj with
      | [] => .error "policy condition contains an empty CEL term"
      | [term] =>
        let t ← stripOuterGrouping term
        let hasOr := (← splitTopLevel t "||").length > 1
        let hasAnd := (← splitTopLevel t "&&").length > 1
        if hasOr || hasAnd then
          parseExprFuel parseAtom fuel t
        else
          .atom <$> parseAtom t
      | t0 :: ts => do
        let e0 ← parseExprFuel parseAtom fuel t0
        ts.foldlM (fun acc t => do
          let et ← parseExprFuel parseAtom fuel t
          .ok (.and acc et)) e0
    | d0 :: ds => do
      let e0 ← parseExprFuel parseAtom fuel d0
      ds.foldlM (fun acc d => do
        let ed ← parseExprFuel parseAtom fuel d
        .ok (.or acc ed)) e0

/-! ## 7. Sigma Selection Semantics & Negation Compilers (`sigma.rs:87-226`) -/

/-- A Sigma field matcher: field name + non-empty list of allowed scalar string values. -/
structure SigmaFieldRule where
  field : String
  values : List String
  deriving DecidableEq, Repr

/-- A Sigma selection: non-empty conjunction of field matchers. -/
abbrev SigmaSelection := List SigmaFieldRule

/-- Exact 2-valued Sigma semantics for one field matcher: matches iff the field
    has a string representation equal to at least one value in `values`. -/
def evalSigmaField (σ : Valuation) (fr : SigmaFieldRule) : Bool :=
  match (σ fr.field).bind PolicyValue.asString with
  | none => false
  | some actual => fr.values.any (fun v => actual == v)

/-- Exact 2-valued Sigma semantics for a selection (conjunction of all fields). -/
def evalSigmaSelection (σ : Valuation) (sel : SigmaSelection) : Bool :=
  sel.all (evalSigmaField σ)

/-- Sigma condition AST supporting positive/negated selections and `and`/`or`. -/
inductive SigmaCond where
  | sel (s : SigmaSelection)
  | notSel (s : SigmaSelection)
  | and (l r : SigmaCond)
  | or (l r : SigmaCond)
  deriving DecidableEq, Repr

/-- Exact 2-valued Sigma condition evaluation. -/
def evalSigmaCond (σ : Valuation) : SigmaCond → Bool
  | .sel s => evalSigmaSelection σ s
  | .notSel s => !(evalSigmaSelection σ s)
  | .and l r => evalSigmaCond σ l && evalSigmaCond σ r
  | .or l r => evalSigmaCond σ l || evalSigmaCond σ r

/-- Fold a non-empty list of `CelExpr` with a binary combiner. -/
def foldExpr (combine : CelExpr → CelExpr → CelExpr) : List CelExpr → Option CelExpr
  | [] => none
  | [e] => some e
  | e :: es =>
    match foldExpr combine es with
    | some rest => some (combine e rest)
    | none => some e

/-- Positive compilation of a Sigma field rule: `f == v1 || f == v2 || ...` -/
def compileSigmaFieldPos (fr : SigmaFieldRule) : Option CelExpr :=
  foldExpr CelExpr.or (fr.values.map fun v => .atom (.comparison fr.field .eq v))

/-- Positive compilation of a Sigma selection (`sigma.rs:103, 112`). -/
def compileSigmaSelectionPos (sel : SigmaSelection) : Option CelExpr :=
  match sel.mapM compileSigmaFieldPos with
  | none => none
  | some exprs => foldExpr CelExpr.and exprs

/-- **LIVE BUG B1 (`sigma.rs:208-219`)**: compiles `not (f: [v1, v2])` to
    `f != v1 && f != v2`, which returns `false` whenever `σ(f) = none` OR
    `σ(f) = some .present`. -/
def compileSigmaFieldNegBuggy (fr : SigmaFieldRule) : Option CelExpr :=
  foldExpr CelExpr.and (fr.values.map fun v => .atom (.comparison fr.field .notEq v))

def compileSigmaSelectionNegBuggy (sel : SigmaSelection) : Option CelExpr :=
  match sel.mapM compileSigmaFieldNegBuggy with
  | none => none
  | some exprs => foldExpr CelExpr.or exprs

/-- **NAIVE REPAIR (`!has(f) || (f != v1 && ...)`)**: fixes `none` (`B1a`) but
    STILL FAILS on `some .present` (`B1b`: JSON `null`, array, or object)! -/
def compileSigmaFieldNegNotHas (fr : SigmaFieldRule) : Option CelExpr :=
  match compileSigmaFieldNegBuggy fr with
  | none => none
  | some neqs => some (.or (.atom (.notAtom (.has fr.field))) neqs)

def compileSigmaSelectionNegNotHas (sel : SigmaSelection) : Option CelExpr :=
  match sel.mapM compileSigmaFieldNegNotHas with
  | none => none
  | some exprs => foldExpr CelExpr.or exprs

/-- **EXACT REPAIR (`!(f == v1) && !(f == v2) && ...`)**: universally sound
    across ALL 3 states (`none`, `some .present`, `some (.str _)` / `some (.bool _)`),
    with zero extra DNF disjunction blowup! -/
def compileSigmaFieldNegFixed (fr : SigmaFieldRule) : Option CelExpr :=
  foldExpr CelExpr.and
    (fr.values.map fun v => .atom (.notAtom (.comparison fr.field .eq v)))

def compileSigmaSelectionNegFixed (sel : SigmaSelection) : Option CelExpr :=
  match sel.mapM compileSigmaFieldNegFixed with
  | none => none
  | some exprs => foldExpr CelExpr.or exprs

/-- Compile a full Sigma condition using the verified exact repair. -/
def compileSigmaCondFixed : SigmaCond → Option CelExpr
  | .sel s => compileSigmaSelectionPos s
  | .notSel s => compileSigmaSelectionNegFixed s
  | .and l r => do
    let cl ← compileSigmaCondFixed l
    let cr ← compileSigmaCondFixed r
    some (.and cl cr)
  | .or l r => do
    let cl ← compileSigmaCondFixed l
    let cr ← compileSigmaCondFixed r
    some (.or cl cr)

/-- Compile a full Sigma condition using the live buggy `sigma.rs` negation. -/
def compileSigmaCondBuggy : SigmaCond → Option CelExpr
  | .sel s => compileSigmaSelectionPos s
  | .notSel s => compileSigmaSelectionNegBuggy s
  | .and l r => do
    let cl ← compileSigmaCondBuggy l
    let cr ← compileSigmaCondBuggy r
    some (.and cl cr)
  | .or l r => do
    let cl ← compileSigmaCondBuggy l
    let cr ← compileSigmaCondBuggy r
    some (.or cl cr)

/-! ## 8. Top-Level Formal Specification Properties -/

/-- Property 1: CEL AST vs. DNF semantic equivalence + infallibility. -/
def Spec_CelDnfSemanticEquivalence : Prop :=
  ∀ (oracle : AtomOracle) (σ : Valuation) (e : CelExpr) (dnf : CompiledDnf),
    compileToDnf e = .ok dnf →
      evalDnf oracle σ dnf = evalAst oracle σ e ∧ dnf.length ≥ 1

/-- Property 2: Complexity ceiling & non-overflow soundness. -/
def Spec_ComplexityCeilingSoundness : Prop :=
  (∀ (e : CelExpr) (dnf : CompiledDnf),
      compileToDnf e = .ok dnf →
        1 ≤ dnf.length ∧
        dnf.length ≤ MAX_COMPILED_CLAUSES ∧
        totalAtoms dnf ≤ MAX_COMPILED_ATOMS) ∧
  (∀ (c1 a1 c2 a2 : UInt64),
      checkConjoinComplexity c1 a1 c2 a2 = .ok () →
        c1.toNat * c2.toNat ≤ MAX_COMPILED_CLAUSES ∧
        a1.toNat * c2.toNat + a2.toNat * c1.toNat ≤ MAX_COMPILED_ATOMS) ∧
  (∀ (c1 a1 c2 a2 : UInt64),
      checkDisjoinComplexity c1 a1 c2 a2 = .ok () →
        c1.toNat + c2.toNat ≤ MAX_COMPILED_CLAUSES ∧
        a1.toNat + a2.toNat ≤ MAX_COMPILED_ATOMS)

/-- Property 3: Exact Sigma negation soundness (refuting live B1a & naive B1b,
    proving monotone impossibility in current `condition.rs`, and proving the
    repaired compiler universally sound end-to-end through DNF). -/
def Spec_SigmaNegationSoundness : Prop :=
  -- (a) Live B1a refutation on missing field (`none`)
  (¬ ∀ (oracle : AtomOracle) (σ : Valuation) (sel : SigmaSelection) (e : CelExpr),
      compileSigmaSelectionNegBuggy sel = some e →
        evalAst oracle σ e = !(evalSigmaSelection σ sel)) ∧
  -- (b) Monotone impossibility: no current `condition.rs` expression fires on all-none valuation
  (∀ (oracle : AtomOracle) (e : CelExpr),
      e.isCurrentConditionRs = true →
        evalAst oracle (fun _ => none) e = false) ∧
  -- (c) Naive `!has(f) || f != v` refutation on `some .present` (JSON null/array/object)
  (¬ ∀ (oracle : AtomOracle) (σ : Valuation) (sel : SigmaSelection) (e : CelExpr),
      compileSigmaSelectionNegNotHas sel = some e →
        evalAst oracle σ e = !(evalSigmaSelection σ sel)) ∧
  -- (d) Universal end-to-end soundness of repaired Sigma compiler (AST + DNF)
  (∀ (oracle : AtomOracle) (σ : Valuation) (cond : SigmaCond) (e : CelExpr),
      compileSigmaCondFixed cond = some e →
        evalAst oracle σ e = evalSigmaCond σ cond ∧
        (∀ dnf, compileToDnf e = .ok dnf → evalDnf oracle σ dnf = evalSigmaCond σ cond))

end Capsem.CelDnfSigma
