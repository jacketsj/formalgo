import Engine.Pullback
import MachineKit.QuoteValue

/-! Substitute a caller's observations in a recurrence before choosing
a representation for its inputs. In particular a functional argument
describes which fields to read, and is never stored as program data. -/
namespace MachineKit.Control.Quote
open Lean Meta Engine

private partial def hasCallback (A : Expr) : MetaM Bool := do
  let t ← whnf A
  if t.isForall then return true
  unless t.isAppOf ``Prod do return false
  if ← hasCallback t.appFn!.appArg! then return true
  hasCallback t.appArg!

/-- A result of a single uniform proof can be used at an input that
mentions the caller's current state. Pullback preserves every run. -/
def resultUsing? (x value : Expr) : MetaM (Option Expr) := do
  let asymptotic := value.isAppOf ``Kernel.RunsIn.result
  unless asymptotic || value.isAppOf ``Kernel.Solves.result do return none
  if value.appFn!.containsFVar x.fvarId! then return none
  let input := value.appArg!
  unless ← hasCallback (← inferType input) do return none
  let proof := value.appFn!.appArg!
  let p := value.getAppArgs[2]!
  let k ← expose p [``consume,``repeatWhile]
  let view ← mkLambdaFVars #[x] input
  let h ← if k.isAppOf ``consume then
      let #[_,_,_,_,inst,start,step,finish] := k.getAppArgs | return none
      mkAppOptM ``consume.pullback #[none,none,none,none,none,some inst,
        some start,some step,some finish,some view]
    else if k.isAppOf ``repeatWhile then
      let #[_,_,_,start,more,step,finish] := k.getAppArgs | return none
      mkAppM ``repeatWhile.pullback #[start,more,step,finish,view]
    else return none
  let law := if asymptotic then ``Kernel.Pullback.resultPlanIn else ``Kernel.Pullback.resultPlan
  return some (← mkAppM law #[h,proof])

end MachineKit.Control.Quote
