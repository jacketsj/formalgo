import Engine.Observation
import MachineKit.PlanRules
import MachineKit.Capture
import MachineKit.QuoteWork
import Engine.Library.BitLength

/-! Compile expensive observations in the reserve computation using
registered deterministic plans. Scalar calls capture just their arguments.
Reductions borrow a view of the input and preserve the caller's state. -/

attribute [function_plan] Engine.Library.log2 Engine.Library.logTwo

namespace MachineKit.Control.Quote.Buffers.Costs
open Lean Meta Engine

private def heads (rs : List Plans.Rule) :=
  [``List.sum] ++ primitives ++ rs.map Plans.Rule.head

-- Recognize both forms because arithmetic normalization may already
-- have exposed the right fold in the definition of List.sum.
private def total? (x v : Expr) : MetaM (Option Expr) := do
  if v.isAppOfArity ``List.foldr 5 then
    unless ← isDefEq v.getAppArgs[2]! (mkConst ``Nat.add) do return none
    unless ← isDefEq v.getAppArgs[3]! (mkNatLit 0) do return none
  else unless v.isAppOf ``List.sum && v.isApp do return none
  unless ← isDefEq (← inferType v) (mkConst ``Nat) do return none
  let items ← expose v.appArg! [``List.map]
  let (source,field) ← if items.isAppOfArity ``List.map 4 then
    pure (items.appArg!, items.appFn!.appArg!)
  else pure (items, mkLambda `n .default (mkConst ``Nat) (mkBVar 0))
  let rows ← mkLambdaFVars #[x] source
  let fee ← mkLambdaFVars #[x] field
  let a ← mkAppM ``Algorithm.observeTotal #[rows,fee]
  return some a

private partial def subcall? (rs : List Plans.Rule) (x t : Expr) : MetaM (Option Expr) := do
  if t.hasLooseBVars || !t.containsFVar x.fvarId! || t == x then return none
  let view ← expose t (heads rs)
  if view.isAppOf ``List.sum || view.isAppOfArity ``List.foldr 5 then
    if (← total? x view).isSome then return some t
  if (← Plans.select? rs x view).isSome then return some t
  if view.isAppOfArity ``ite 5 then
    let args := view.getAppArgs
    for arg in #[args[1]!, args[3]!, args[4]!] do
      if (← subcall? rs x arg).isSome then return some t
    return none
  if let .proj _ _ v := t then return ← subcall? rs x v
  for arg in t.getAppArgs do
    if let some v ← subcall? rs x arg then return some v
  return none

private partial def plan (rs : List Plans.Rule) (f : Expr) : MetaM Expr := do
  let A := (← whnf (← inferType f)).bindingDomain!
  withLocalDeclD `input A fun x => do
    let t ← expose (mkApp f x) (heads rs)
    let t ← Plans.exposeCosts rs (heads rs) x t
    if let some (a,whole) ← Plans.select? rs x t then
      if whole || t.appArg! == x then return a
      let early ← plan rs (← mkLambdaFVars #[x] t.appArg!)
      return ← mkAppM ``Algorithm.thenDo #[early,a]
    let continueWith := fun op => do
      let kept ← total? x (← expose op (heads rs))
      let first ← if let some a := kept then pure a else do
        let (producer,input) ← capture x op
        let run ← plan rs producer
        let paired ← mkAppM ``Algorithm.first #[run,A]
        let init ← mkAppM ``Prod.mk #[input,x]
        mkAppM ``Algorithm.prepare #[paired,← mkLambdaFVars #[x] init]
      let result := (← inferType (← inferType first).appArg!).bindingBody!
      withLocalDeclD `computed result fun y => do
        let value ← mkAppM (if kept.isSome then ``Prod.snd else ``Prod.fst) #[y]
        let original ← mkAppM (if kept.isSome then ``Prod.fst else ``Prod.snd) #[y]
        let replaced := t.replace fun e => if e == op then some value else none
        let rest := replaced.replaceFVar x original
        let last ← plan rs (← mkLambdaFVars #[y] rest)
        mkAppM ``Algorithm.thenDo #[first,last]
    if t.isAppOfArity ``ite 5 then
      let args := t.getAppArgs
      if let some op ← subcall? rs x args[1]! then return ← continueWith op
      let yes ← plan rs (← mkLambdaFVars #[x] args[3]!)
      let no ← plan rs (← mkLambdaFVars #[x] args[4]!)
      unless yes.isAppOf ``Algorithm.act && no.isAppOf ``Algorithm.act do
        return ← mkAppOptM ``Algorithm.choose
          #[none,none,none,none,some (← mkLambdaFVars #[x] args[1]!),
            some (← mkLambdaFVars #[x] args[2]!),some yes,some no]
      return ← mkAppM ``Algorithm.act #[f]
    if let some op ← subcall? rs x t then
      if op != t then return ← continueWith op
    mkAppM ``Algorithm.act #[f]

/-- A provision starts by pairing the public input with its reserve.
Normalize only that reserve expression before extracting calls. -/
def prepare? (f : Expr) : MetaM (Option Expr) := do
  let rs ← Plans.rules
  let A := (← whnf (← inferType f)).bindingDomain!
  withLocalDeclD `input A fun x => do
    let t ← expose (mkApp f x) [``Prod.mk]
    unless t.isAppOfArity ``Prod.mk 4 do return none
    unless ← isDefEq t.appFn!.appArg! x do return none
    let size ← publicTimeWith (← mkLambdaFVars #[x] t.appArg!) (rs.map Plans.Rule.head)
    let body ← mkAppM ``Prod.mk #[x,(mkApp size x).headBeta]
    let a ← plan rs (← mkLambdaFVars #[x] body)
    if a.isAppOf ``Algorithm.act then return none
    unless ← isDefEq (← inferType a).appArg! f do
      throwError "reserve computation changed its mathematical value"
    return some a

end MachineKit.Control.Quote.Buffers.Costs
