import Engine.Call
import MachineKit.Charges
import Engine.ExpansionControl
import MachineKit.PlanInference
import MachineKit.QuoteEstimate

/-! Resolve abstract calls before representation, ownership, and control
lowering. Every substitution is a proof of a uniform expansion, so an
inner algorithm can be replaced independently of all its callers. -/
namespace MachineKit.Control.Quote.Calls
open Lean Meta Engine

private def heads : List Name :=
  [``Kernel.call, ``Kernel.act, ``Kernel.thenDo, ``Kernel.first, ``Kernel.second,
   ``Kernel.branch, ``Kernel.loop, ``Kernel.localArray, ``Kernel.batch, ``Kernel.fold,
   ``Kernel.scan, ``Kernel.allocate, ``Kernel.allocateRows]

private def identity (p : Expr) (found : Option Expr) : MetaM Expr :=
  found.getDM (mkAppM ``Kernel.Expansion.refl #[p])

private partial def expand? (normalize : Bool) (p : Expr) (active : List Expr) :
    MetaM (Option Expr) := do
  let t ← expose p heads
  if t.isAppOf ``Kernel.call then
    let f := t.appFn!.appArg!
    if normalize then return ← Charges.expand? f t.appArg!
    if active.contains f then throwError "recursive implementation of {f}"
    let a ← plan f
    let actual ← publicTime (← mkAppM ``Algorithm.cost #[a])
    let requested ← publicTime t.appArg!
    let price ← Work.comparison actual requested
    let h ← mkAppM ``Algorithm.expansion #[a, price]
    let q ← mkAppM ``Algorithm.kernel #[a]
    if let some inner ← expand? normalize q (f :: active) then
      return some (← mkAppM ``Kernel.Expansion.trans #[h, inner])
    return some h
  if t.isAppOf ``Kernel.thenDo || t.isAppOf ``Kernel.branch then
    let first := t.appFn!.appArg!
    let last := t.appArg!
    let a ← expand? normalize first active
    let b ← expand? normalize last active
    if a.isNone && b.isNone then return none
    let l ← identity first a
    let r ← identity last b
    if t.isAppOf ``Kernel.thenDo then
      return some (← mkAppM ``Kernel.Expansion.thenDo #[l,r])
    return some (← mkAppM ``Kernel.Expansion.branch #[l,r,t.appFn!.appFn!.appArg!])
  if t.isAppOf ``Kernel.first || t.isAppOf ``Kernel.second then
    let some h ← expand? normalize t.appFn!.appArg! active | return none
    let op :=
      if t.isAppOf ``Kernel.first then ``Kernel.Expansion.first else ``Kernel.Expansion.second
    return some (← mkAppM op #[h,t.appArg!])
  if t.isAppOf ``Kernel.batch || t.isAppOf ``Kernel.loop || t.isAppOf ``Kernel.localArray then
    let some h ← expand? normalize t.appArg! active | return none
    if t.isAppOf ``Kernel.batch then return some (← mkAppM ``Kernel.Expansion.batch #[h])
    if t.isAppOf ``Kernel.loop then
      return some (← mkAppM ``Kernel.Expansion.loop #[h,t.appFn!.appArg!])
    return some (← mkAppM ``Kernel.Expansion.localArray
      #[t.appFn!.appFn!.appArg!, t.appFn!.appArg!, h])
  return none

/-- Absorb the single implementation factor after the actual elaborated
kernel has been certified. Keep the encoding chosen by the caller. -/
def resolve? (proof : Expr) (compile : Expr → MetaM Expr) (normalize := false) :
    MetaM (Option Expr) := do
  let ty ← instantiateMVars (← inferType proof)
  let on := ty.isAppOf ``Kernel.SolvesOn
  let k := if on then ty.appFn! else ty
  let some expansion ← expand? normalize k.appFn!.appFn!.appArg! [] | return none
  let op := if on then ``Kernel.Expansion.solvesOn else ``Kernel.Expansion.solves
  let expanded ← mkAppM op #[expansion, proof]
  let cert ← compile expanded
  let factor := (← inferType expansion).appArg!
  let rate ← mkAppM ``Dominated.scale #[← mkAppM ``Dominated.refl #[← Work.advertised ty],factor]
  return some (← Work.restate cert rate)

end MachineKit.Control.Quote.Calls
