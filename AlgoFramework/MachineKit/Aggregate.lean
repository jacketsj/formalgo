import Engine.ListWork
import Lean

/-! Normalize the price of a whole traversal using its per-item charge.
Keep this simplifier local to cost comparisons. In particular, splitting
a sum never changes how a term in the algorithm itself is evaluated. -/
namespace MachineKit.Control.Quote.Work
open Lean Meta Engine

private theorem entries (xs : List Nat) : (xs.map (fun x => x)).sum = xs.sum := by simp

-- Replace an index by an item only when the fee depends on the index
-- entirely through the lookup. The theorem also checks list identity,
-- the fallback, and the length of the range.
private def reindex? (xs i fee : Expr) : MetaM (Option Expr) := do
  unless xs.isAppOf ``List.range && xs.appArg!.isAppOf ``List.length do return none
  let data := xs.appArg!.appArg!
  let some get := fee.find? fun e =>
    e.isAppOfArity ``Option.getD 3 && e.appFn!.appArg!.isAppOf ``GetElem?.getElem? &&
      e.appFn!.appArg!.appArg! == i && !e.hasLooseBVars | return none
  let cost := Lean.mkLambda `item .default (← inferType get) (← kabstract fee get)
  if cost.containsFVar i.fvarId! || get.appArg!.containsFVar i.fvarId! then return none
  unless ← isDefEq data get.appFn!.appArg!.appFn!.appArg! do return none
  return some (← mkAppM ``ListWork.indices #[data,get.appArg!,cost])

private def aggregate? (xs f : Expr) : MetaM (Option Expr) := do
  let A := (← whnf (← inferType xs)).appArg!
  withLocalDeclD `item A fun i => do
    let fee := (mkApp f i).headBeta.consumeMData
    let fixed := fun e : Expr => !e.containsFVar i.fvarId!
    let bind := fun e => mkLambdaFVars #[i] e
    if fee == i then return some (← mkAppM ``entries #[xs])
    if fixed fee then return some (← mkAppM ``ListWork.constant #[xs,fee])
    if let some h ← reindex? xs i fee then return some h
    if fee.isAppOf ``HAdd.hAdd || fee.isAppOf ``Nat.add then
      return some (← mkAppM ``ListWork.add #[xs,← bind fee.appFn!.appArg!,← bind fee.appArg!])
    if fee.isAppOf ``HMul.hMul || fee.isAppOf ``Nat.mul then
      let a := fee.appFn!.appArg!
      let b := fee.appArg!
      if fixed a then return some (← mkAppM ``ListWork.scale #[xs,a,← bind b])
      if fixed b then return some (← mkAppM ``ListWork.scaleRight #[xs,b,← bind a])
    return none

simproc_decl aggregate (@List.sum Nat _ _ _) := fun e => do
  let t := e.appArg!
  unless t.isAppOf ``List.map do return .continue
  let some h ← aggregate? t.appArg! t.appFn!.appArg! | return .continue
  let type ← inferType h
  unless ← isDefEq type.appFn!.appArg! e do return .continue
  return .visit { expr := type.appArg!, proof? := some h }

end MachineKit.Control.Quote.Work
