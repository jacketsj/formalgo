import Lean
import Lean.Meta.Match.MatcherApp

/-! Rewrite ordinary constructor matches to observations on the scrutinee.
Each rewrite is justified by the equations for the selected constructor
branches, which are checked by conversion. -/
namespace MachineKit.Control.Quote.MatchViews

universe u v w

private theorem listView {A : Type u} {B : Sort v} (xs : List A) (fallback : A)
    (f : List A → B) (empty : B) (cons : A → List A → B)
    (hnil : f [] = empty) (hcons : ∀ a rest, f (a :: rest) = cons a rest) :
    f xs = if xs.length = 0 then empty else cons (xs.headD fallback) xs.tail := by
  cases xs <;> simp [hnil, hcons]

private theorem optionView {A : Type u} {B : Sort v} (o : Option A) (fallback : A)
    (f : Option A → B) (empty : B) (someCase : A → B)
    (hnone : f none = empty) (hsome : ∀ a, f (some a) = someCase a) :
    f o = if o.isSome = true then someCase (o.getD fallback) else empty := by
  cases o <;> simp [hnone, hsome]

private theorem boolView {B : Sort v} (b : Bool) (f : Bool → B) (yes no : B)
    (htrue : f true = yes) (hfalse : f false = no) :
    f b = if b = true then yes else no := by
  cases b <;> simp [htrue, hfalse]

private theorem prodView {A : Type u} {B : Type v} {C : Sort w} (p : A × B)
    (f : A × B → C) (pairCase : A → B → C)
    (hpair : ∀ a b, f (a, b) = pairCase a b) : f p = pairCase p.1 p.2 := by
  cases p with
  | mk a b => exact hpair a b

open Lean Meta

private def atDiscr (app : MatcherApp) (value : Expr) : Expr :=
  ({app with discrs := #[value]}).toExpr

/-- Abstract only the match's discriminant. Other captured values, including
occurrences of the original scrutinee inside branches, need not change. -/
private def abstractDiscr (app : MatcherApp) (type : Expr) : MetaM Expr := do
  let original ← inferType app.toExpr
  withLocalDeclD `scrutinee type fun x => do
    let body := atDiscr app x
    unless ← isDefEq (← inferType body) original do
      throwError "dependent match result"
    mkLambdaFVars #[x] body

/-- Simplify the immediate applications introduced by choosing a constructor.
This performs only beta and zeta reduction at the head. -/
private partial def immediate (term : Expr) : Expr :=
  let term := term.consumeMData
  match term with
  | .letE _ _ value body _ => immediate (body.instantiate1 value)
  | _ =>
    let reduced := term.headBeta
    if reduced == term then term else immediate reduced

private def selectCasesOn (term : Expr) : MetaM Expr := do
  let some recursor ← reduceRecMatcher? term | throwError "expected a casesOn recursor"
  let some chosen ← reduceRecMatcher? recursor | throwError "constructor recursor did not reduce"
  return immediate chosen

/-- Reduce the matcher at a constructor, stopping before evaluating the
selected alternative's unrelated computations. -/
private def select (app : MatcherApp) (ctor : Expr) : MetaM Expr := do
  let term := atDiscr app ctor
  if isCasesOnRecursor (← getEnv) app.matcherName then
    return ← selectCasesOn term
  let some chosen ← reduceRecMatcher? term | throwError "constructor did not select a branch"
  return immediate chosen

private def defaultValue (type : Expr) : MetaM Expr :=
  mkAppOptM ``Inhabited.default #[some type,none]

private def listProof (app : MatcherApp) (type f : Expr) : MetaM Expr := do
  let A := type.appArg!
  let nil ← mkAppOptM ``List.nil #[some A]
  let empty ← select app nil
  let emptyEq ← mkEqRefl empty
  let fallback ← defaultValue A
  withLocalDeclD `head A fun a =>
  withLocalDeclD `tail type fun rest => do
    let body ← select app (← mkAppM ``List.cons #[a,rest])
    let cons ← mkLambdaFVars #[a,rest] body
    let consEq ← mkLambdaFVars #[a,rest] (← mkEqRefl body)
    mkAppM ``listView #[app.discrs[0]!,fallback,f,empty,cons,emptyEq,consEq]

private def optionProof (app : MatcherApp) (type f : Expr) : MetaM Expr := do
  let A := type.appArg!
  let noneExpr ← mkAppOptM ``Option.none #[some A]
  let empty ← select app noneExpr
  let emptyEq ← mkEqRefl empty
  let fallback ← defaultValue A
  withLocalDeclD `value A fun a => do
    let body ← select app (← mkAppM ``Option.some #[a])
    let someCase ← mkLambdaFVars #[a] body
    let someEq ← mkLambdaFVars #[a] (← mkEqRefl body)
    mkAppM ``optionView #[app.discrs[0]!,fallback,f,empty,someCase,emptyEq,someEq]

private def boolProof (app : MatcherApp) (f : Expr) : MetaM Expr := do
  let yes ← select app (mkConst ``Bool.true)
  let no ← select app (mkConst ``Bool.false)
  mkAppM ``boolView #[app.discrs[0]!,f,yes,no,← mkEqRefl yes,← mkEqRefl no]

private def prodProof (app : MatcherApp) (type f : Expr) : MetaM Expr := do
  withLocalDeclD `left type.appFn!.appArg! fun a =>
  withLocalDeclD `right type.appArg! fun b => do
    let body ← select app (← mkAppM ``Prod.mk #[a,b])
    let pairCase ← mkLambdaFVars #[a,b] body
    let pairEq ← mkLambdaFVars #[a,b] (← mkEqRefl body)
    mkAppM ``prodView #[app.discrs[0]!,f,pairCase,pairEq]

private def proofFor (app : MatcherApp) : MetaM Expr := do
  unless app.discrs.size == 1 do throwError "multiple discriminants"
  let type ← whnf (← inferType app.discrs[0]!)
  let f ← abstractDiscr app type
  if type.isAppOfArity ``List 1 then return ← listProof app type f
  if type.isAppOfArity ``Option 1 then return ← optionProof app type f
  if type.isConstOf ``Bool then return ← boolProof app f
  if type.isAppOfArity ``Prod 2 then return ← prodProof app type f
  throwError "unsupported match discriminant"

/-- Once a constructor is known, even a match on an otherwise unsupported
logical type can reduce through its own selected equation. -/
private def selectedProof (app : MatcherApp) : MetaM Expr := do
  let term := app.toExpr
  let chosen ← if isCasesOnRecursor (← getEnv) app.matcherName then selectCasesOn term
    else do
      let some chosen ← reduceRecMatcher? term | throwError "no selected alternative"
      pure (immediate chosen)
  unless chosen != term do throwError "no selected alternative"
  mkAppM ``Eq.trans #[← mkEqRefl term,← mkEqRefl chosen]

/-- Generated matchers with multiple discriminants or nested constructor
patterns have a case tree rather than a single simple alternative per
constructor. Unfold only the generated matcher, and prove that equation
with Lean's matcher splitter: each fully selected alternative is reflexive.
Abstract the discriminants for the unfolding proof, but select the next
case using the actual inputs, which may already be known constructors. -/
private def caseTreeProof (app : MatcherApp) (knownOnly : Bool := false) : MetaM Expr := do
  unless ← isMatcher app.matcherName do throwError "expected a generated matcher"
  let some unfolded ← delta? app.toExpr (· == app.matcherName) |
    throwError "matcher cannot be unfolded"
  let some outer ← matchMatcherApp? (immediate unfolded) true |
    throwError "expected an outer case split"
  unless isCasesOnRecursor (← getEnv) outer.matcherName do throwError "expected a case recursor"
  let headProof ← match ← observing? (selectedProof outer) with
    | some proof => pure proof
    | none =>
      if knownOnly then throwError "no selected outer constructor" else proofFor outer
  let decls ← app.discrs.mapM fun d => do pure (`scrutinee, ← inferType d)
  let originalType ← inferType app.toExpr
  let unfoldProof ← withLocalDeclsDND decls fun xs => do
    let term := ({app with discrs := xs}).toExpr
    unless ← isDefEq (← inferType term) originalType do throwError "dependent match result"
    let some unfolded ← delta? term (· == app.matcherName) | throwError "matcher cannot be unfolded"
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq term (immediate unfolded))
    for branch in ← Split.splitMatch goal.mvarId! term do
      branch.refl
    let proof ← instantiateMVars goal
    return immediate (mkAppN (← mkLambdaFVars xs proof) app.discrs)
  mkEqTrans unfoldProof headProof

private def matcherProof (app : MatcherApp) (knownOnly : Bool := false) : MetaM Expr := do
  if let some proof ← observing? (selectedProof app) then return proof
  if !knownOnly then
    if let some proof ← observing? (proofFor app) then return proof
  caseTreeProof app knownOnly

/-- A named equation may expose a match with one delta step. Recursive
definitions stay opaque; imported definitions are used only for a fully
selected constructor equation. -/
private def namedMatcher? (e : Expr) : MetaM (Option MatcherApp) := do
  unless e.isApp do return none
  let some name := e.getAppFn.constName? | return none
  if ← isRecursiveDefinition name then return none
  let .defnInfo info ← getConstInfo name | return none
  let body := (info.value.instantiateLevelParams info.levelParams e.getAppFn.constLevels!).beta
    e.getAppArgs
  matchMatcherApp? (immediate body) true

private def rewrite? (e : Expr) : MetaM (Option Expr) := do
  let direct ← matchMatcherApp? e true
  let app ← match direct with
    | some app => pure (some app)
    | none => namedMatcher? e
  let some app := app | return none
  let imported := direct.isNone && (e.getAppFn.constName?.map (← getEnv).isImportedConst).getD false
  observing? <| withTransparency .default do
    let proof ← matcherProof app imported
    let eq ← inferType proof
    unless ← isDefEq eq.appFn!.appArg! e do throwError "match rewrite changed its source"
    mkAppM ``Eq.trans #[← mkEqRefl e,proof]

/-- Resolve just the current pattern match. Its alternatives can contain
arbitrary effectful calls that must be translated in their own scopes. -/
def head? (e : Expr) : MetaM (Option Expr) := do
  let some app ← matchMatcherApp? e true | return none
  observing? <| withTransparency .default do
    let proof ← matcherProof app
    let ty ← inferType proof
    if ty.appArg! == e then failure
    return proof

private def step (e : Expr) : SimpM Simp.Step := do
  let some proof ← (rewrite? e : MetaM _) | return .continue
  let eq ← inferType proof
  return .visit { expr := eq.appArg!, proof? := some proof }

/-- Normalize supported matches in value expressions, including under
applications and binders. Unsupported matches are left in place. -/
def normalize (e : Expr) : MetaM (Expr × Expr) := do
  let ctx ← Simp.mkContext { failIfUnchanged := false, autoUnfold := false }
  let (r, _) ← Simp.main e ctx (methods := { pre := step })
  return (r.expr, ← r.getProof)

end MachineKit.Control.Quote.MatchViews
