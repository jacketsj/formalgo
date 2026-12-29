import Engine.Reusable
import MachineKit.Capture
import Lean.LabelAttribute

/-! An implementation of an ordinary function can be installed by the
build that chooses it. The author and any callers can keep their existing
theorems, even when the chosen implementation uses a different algorithm.
An `Algorithm`, or a `Solves` or `RunsIn` proof of the corresponding
function equation, supplies the implementation and its price. -/
register_label_attr function_plan

/-- A function plan whose pattern contains a callback applied to a
captured parameter. Its type is inferred from the fields actually read. -/
register_label_attr callback_plan

/-- Target-specific function plans for native natural division. -/
register_label_attr word_function_plan

/-- Software division is used by the common-operation targets. -/
register_label_attr software_division_plan

register_option MachineKit.nativeDivision : Bool := {
  defValue := false
  descr := "leave natural division to the word target's primitive arithmetic"
}

namespace MachineKit.Control.Quote.Plans
open Lean Meta Engine

structure Rule where
  head : Name
  arity : Nat
  decl : Name
  whole : Bool

/-- Read the mathematical function directly from a proved result equation.
The proof may specify the equality in either order. -/
private def implementation (decl ty : Expr) : MetaM Expr := do
  if ty.isAppOf ``Algorithm then return decl
  unless ty.isAppOf ``Kernel.Solves || ty.isAppOf ``Kernel.RunsIn do
    throwError "expected an Algorithm or a functional Solves or RunsIn theorem, found {ty}"
  let #[A,B,_,goal,_] := ty.getAppArgs | throwError "expected a binary specification"
  withLocalDeclD `input A fun x =>
  withLocalDeclD `result B fun y => do
    let eq ← whnf (mkApp2 goal x y)
    unless eq.isAppOfArity ``Eq 3 do
      throwError "the result needs an equation for a function, found {eq}. Use .asFunction"
    let left := eq.appFn!.appArg!.consumeMData
    let right := eq.appArg!.consumeMData
    let reversed := right == y
    let value := if reversed then left else right
    unless (reversed || left == y) && !value.containsFVar y.fvarId! do
      throwError "expected an equation determining the result, found {eq}"
    let proof ← withLocalDeclD `answer eq fun h => do
      let e ← if reversed then mkEqSymm h else pure h
      mkLambdaFVars #[x,y,h] e
    let rule := if ty.isAppOf ``Kernel.RunsIn then ``Kernel.RunsIn.asFunction
      else ``Kernel.Solves.asFunction
    let a ← mkAppM rule #[decl,proof]
    let f ← if value.isApp && value.appArg! == x && !value.appFn!.containsFVar x.fvarId!
      then pure value.appFn! else mkLambdaFVars #[x] value
    let t ← mkAppM ``Algorithm #[f]
    unless ← isDefEq (← inferType a) t do throwError "expected a plan for {f}"
    mkExpectedTypeHint a t

/-- A named unary function matches at any argument. A lambda pattern
such as `fun x => operation (size x) (value x)` matches a whole application,
with the functions inferred by elaboration. -/
def rules : MetaM (List Rule) := do
  let mut rs := []
  let callbacks ← labelled `callback_plan
  let ordinary ← labelled `function_plan
  let selected ← if MachineKit.nativeDivision.get (← getOptions) then do
    let software ← labelled `software_division_plan
    -- Expose native quotients in the arithmetic expression itself so that
    -- the scalar bound retains relations between a value and its increment.
    pure (ordinary.filter (fun n => !software.contains n) ++ (← labelled `word_function_plan))
  else pure ordinary
  for name in selected ++ callbacks do
    let decl ← mkConstWithFreshMVarLevels name
    let rule ← forallTelescope (← inferType decl) fun args result => do
      let plan ← implementation (mkAppN decl args) result
      let f := (← inferType plan).appArg!.consumeMData
      let pattern := if f.isLambda then f.bindingBody!.consumeMData else f
      let some key := pattern.getAppFn.constName? |
        throwError "the plan {name} needs a named function or a lambda with a named head"
      return Rule.mk key (pattern.getAppNumArgs + if f.isLambda then 0 else 1) name f.isLambda
    rs := rule :: rs
  return rs

def eligible (rs : List Rule) (t : Expr) : List Rule :=
  rs.filter fun r => t.isAppOfArity r.head r.arity

-- A callback pattern has the form `step (parameters x)`. Neither
-- metavariable can be recovered by ordinary higher-order pattern
-- matching. Abstract fields from the actual argument before matching
-- the rest of the plan by definitional equality.
private partial def closures (x pattern actual : Expr) : MetaM Bool := do
  let p := pattern.consumeMData
  let a := actual.consumeMData
  if p.isApp && p.appFn!.isMVar && p.appArg!.isApp &&
      p.appArg!.appFn!.isMVar && p.appArg!.appArg! == x then
    unless a.containsFVar x.fvarId! && (← whnf (← inferType a)).isForall do return false
    let (closed,fields) ← capture x a
    let pack ← mkLambdaFVars #[x] fields
    unless ← isDefEq (← inferType p.appFn!) (← inferType closed) do return false
    unless ← isDefEq p.appFn! closed do return false
    return ← isDefEq p.appArg!.appFn! pack
  unless p.isApp && p.getAppFn == a.getAppFn && p.getAppNumArgs == a.getAppNumArgs do
    return false
  let mut found := false
  for u in p.getAppArgs, v in a.getAppArgs do
    if u.containsFVar x.fvarId! && (← closures x u v) then found := true
  return found

private def instantiate? (r : Rule) (target : Expr) : MetaM (Option Expr) := withNewMCtxDepth do
  let plan ← mkConstWithFreshMVarLevels r.decl
  let (args, binders, ty) ← forallMetaTelescope (← inferType plan)
  let a ← implementation (mkAppN plan args) ty
  let function := (← inferType a).appArg!
  if (← labelled `callback_plan).contains r.decl then
    unless target.isLambda && function.isLambda do return none
    unless ← isDefEq function.bindingDomain! target.bindingDomain! do return none
    let ok ← withLocalDeclD `input target.bindingDomain! fun x =>
      closures x (function.bindingBody!.instantiate1 x) (target.bindingBody!.instantiate1 x)
    unless ok do return none
  unless ← withReducible (isDefEq function target) do return none
  for arg in args, binder in binders do
    if binder.isInstImplicit && !(← arg.mvarId!.isAssigned) then
      let goal ← instantiateMVars (← inferType arg)
      let some instanceArg ← synthInstance? goal | return none
      arg.mvarId!.assign instanceArg
  let e ← instantiateMVars a
  if e.hasMVar then throwError "some parameters of {r.decl} cannot be inferred from {target}"
  return some e

/-- Neither build order nor definition order breaks a tie. A client may
choose a different implementation explicitly or install one locally. -/
def select? (rs : List Rule) (x t : Expr) : MetaM (Option (Expr × Bool)) := do
  let mut found := #[]
  for r in eligible rs t do
    let target ← if r.whole then mkLambdaFVars #[x] t else pure t.appFn!
    if let some a ← instantiate? r target then
      if a.containsFVar x.fvarId! then
        throwError "the plan {r.decl} depends on a run-time argument. Use a lambda pattern"
      found := found.push (r.decl, a, r.whole)
  if let #[(_, a)] := found then return some a
  unless found.isEmpty do
    throwError "multiple plans for {t}: {found.map Prod.fst}. Choose one in this build"
  return none

-- A named arithmetic formula may contain a call with its own cost. Keep
-- the caller's notation unless a registered operation occurs below it.
-- At that operation expose scalar arguments down to projections, so a
-- call on a dimension does not also capture the caller's entire array.
private partial def arithmetic (rs : List Rule) (stop : List Name)
    (x term : Expr) : MetaM (Expr × Bool) := do
  if term.hasLooseBVars || !term.isApp || !term.containsFVar x.fvarId! then
    return (term, false)
  unless (← whnf (← inferType term)).isConstOf ``Nat do return (term, false)
  let t ← expose term stop
  if (part? t).isSome || t == x then return (t, false)
  let priced := (← select? rs x t).isSome
  let some head := t.getAppFn.constName? | return (term, false)
  unless priced || [``Nat.succ, ``Nat.pred, ``HAdd.hAdd, ``Nat.add,
      ``HSub.hSub, ``Nat.sub, ``HMul.hMul, ``Nat.mul, ``Min.min, ``Max.max,
      ``Nat.min, ``Nat.max].contains head do return (term, false)
  let mut args := #[]
  let mut found := priced
  for a in t.getAppArgs do
    let (v, changed) ← arithmetic rs stop x a
    found := found || changed
    args := args.push v
  return (mkAppN t.getAppFn args, found)

/-- Discover a priced scalar computation through definitions. The two
uses are the computation itself and the independent space estimate. -/
partial def exposeCosts (rs : List Rule) (stop : List Name) (x t : Expr) : MetaM Expr := do
  unless t.containsFVar x.fvarId! do return t
  if t.isAppOfArity ``Prod.mk 4 then
    return mkApp2 t.appFn!.appFn! (← exposeCosts rs stop x t.appFn!.appArg!)
      (← exposeCosts rs stop x t.appArg!)
  if t.isAppOfArity ``Nat.iterate 4 then
    return mkApp2 t.appFn!.appFn! (← exposeCosts rs stop x t.appFn!.appArg!) t.appArg!
  let (v, found) ← arithmetic rs stop x t
  return if found then v else t

end MachineKit.Control.Quote.Plans
