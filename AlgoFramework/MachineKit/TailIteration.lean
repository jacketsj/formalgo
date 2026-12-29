import Engine.BoundedStep
import MachineKit.QuoteValue

/-! Recognize fuel recursion by its equations. In particular no
definition names, syntax of a recursive declaration, or automatically
generated equation lemma names are assumed. -/
namespace MachineKit.Control.Quote.TailIteration
open Lean Meta Engine

private def tail? (f k a : Expr) : MetaM (Option Expr) := do
  let a := a.headBeta.consumeMData
  unless a.isApp && !a.appArg!.containsFVar k.fvarId! do return none
  unless ← isDefEq a.appFn! (mkApp f k) do return none
  return some a.appArg!

private def equation (t : Expr) : MetaM Expr := do
  let f := t.appFn!.appFn!
  let count := t.appFn!.appArg!
  let initial := t.appArg!
  let A ← inferType initial
  unless (← whnf (← inferType count)).isConstOf ``Nat do failure
  unless ← isDefEq (← inferType t) A do failure
  withLocalDeclD `state A fun s =>
  withLocalDeclD `remaining (mkConst ``Nat) fun k => do
    let base := mkApp2 f (mkNatLit 0) s
    unless ← isDefEq base s do failure
    let zero ← mkLambdaFVars #[s] (← mkEqRefl base)
    let jump := mkApp2 f (mkApp (mkConst ``Nat.succ) k) s
    let step ← mkLambdaFVars #[k,s] (← mkEqRefl jump)
    let bind := fun b => mkLambdaFVars #[s] b
    let e ← expose jump (``ite :: primitives)
    let h ← if e.isAppOfArity ``ite 5 then do
      let args := e.getAppArgs
      if args[1]!.containsFVar k.fvarId! then failure
      let op ← if (← tail? f k args[3]!).isSome then pure ``BoundedStep.run
        else pure ``BoundedStep.runElse
      let recur := if op == ``BoundedStep.run then 3 else 4
      let some next ← tail? f k args[recur]! | failure
      let other := args[7-recur]!
      if other.containsFVar k.fvarId! then failure
      let l ← bind (if recur == 3 then next else other)
      let r ← bind (if recur == 3 then other else next)
      mkAppOptM op #[none,some f,some (← bind args[1]!),some (← bind args[2]!),
        some l,some r,some zero,some step,some count,some initial]
    else do
      let some next ← tail? f k e | failure
      mkAppM ``BoundedStep.iterate #[f,← bind next,zero,step,count,initial]
    check h
    return h

/-- Inspect the head after successively removing non-recursive aliases.
Only use the transformation if the complete equation proof checks. -/
partial def translate? (value : Expr) (stop : List Name) : MetaM (Option Expr) := do
  let mut e := value
  let mut seen : List Name := []
  repeat
    e := (← zetaReduce e.headBeta).consumeMData
    let some name := e.getAppFn.constName? | return none
    if stop.contains name || seen.contains name then return none
    if e.getAppNumArgs ≥ 2 then
      if let some h ← observing? (equation e) then return some h
    seen := name :: seen
    let some v ← unfoldDefinition? e true | return none
    e := v
  return none

end MachineKit.Control.Quote.TailIteration
