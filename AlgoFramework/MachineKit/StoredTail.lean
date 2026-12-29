import Engine.RecursiveTail
import Engine.Library.StoredTail
import MachineKit.StoredExpressions
import Lean.Meta.Tactic.Split

/-! Infer an identity return continuation by checking the leaves of
the source expression. Failure leaves the general derivation available. -/

namespace MachineKit.Control.Quote.Stored
open Lean Meta Engine

private partial def proveTail (term : Expr) : MetaM Expr := do
  let e ← expose term
  if e.isAppOf ``Equation.done then
    return ← mkAppOptM ``Equation.tail_done #[some e.getAppArgs[0]!,none,some e.appArg!]
  if e.isAppOf ``Equation.recur then
    let h ← mkAppOptM ``Equation.tail_recur #[none,some e.getAppArgs[1]!,some e.appFn!.appArg!]
    unless ← isDefEq e (← inferType h).appArg! do
      throwError "a recursive branch uses the returned value"
    return h
  if e.isAppOfArity ``ite 5 then
    let a := e.getAppArgs
    return ← mkAppOptM ``Equation.Tail.ite
      #[none,none,none,none,some a[1]!,some a[2]!,some (← proveTail a[3]!),some (← proveTail a[4]!)]
  if e.isAppOfArity ``cond 4 then
    let a := e.getAppArgs
    return ← mkAppM ``Equation.Tail.cond #[a[1]!,← proveTail a[2]!,← proveTail a[3]!]
  if let some r ← reduceRecMatcher? e then
    if r != e then return ← proveTail r
  if (← matchMatcherApp? e).isSome then
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Equation.Tail #[e])
    for child in ← Split.splitMatch g.mvarId! e do
      child.withContext do
        let goal ← child.getType
        unless goal.isAppOf ``Equation.Tail do throwError "expected an equation"
        let hs ← proveTail goal.appArg!
        unless ← isDefEq goal (← inferType hs) do throwError "unproved branch"
        child.assign hs
    return ← instantiateMVars g
  if let some more ← unfoldDefinition? e true then
    if more != e then return ← proveTail more
  throwError "expected a recursive equation"

/-- Obtain a checked identity law or let the general stack compiler take over. -/
def tailProof (q : Expr) : MetaM Expr := do
  let f ← mkAppM ``Recursive.step #[q]
  let T := (← whnf (← inferType f)).bindingDomain!
  let h ← withLocalDeclD `arg T fun a => do
    mkLambdaFVars #[a] (← proveTail (mkApp f a))
  mkAppM ``Recursive.resume_identity #[q,h]

end MachineKit.Control.Quote.Stored
