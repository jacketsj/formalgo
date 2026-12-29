import Engine.TripleDomain
import MachineKit.QuoteWork
import MachineKit.QuotedTime

/-! Retain the public estimate and the chosen input and output codes
when a certified implementation changes its internal account. -/
namespace MachineKit.Control.Quote.Work
open Lean Meta Engine

def advertised (type : Expr) : MetaM Expr := do
  let time ← publicTime type.appArg!
  unless type.isAppOf ``Kernel.SolvesOn || type.isAppOf ``Kernel.RunsOn do return time
  let d := type.appFn!.appFn!.appArg!
  let A := (← inferType d).appFn!.appArg!
  withLocalDeclD `x A fun x => do
    mkLambdaFVars #[x] (mkApp time (← mkAppM ``Domain.encode #[d,x]))

def restate (cert price : Expr) : MetaM Expr := do
  -- Check the two new arguments against the certificate's actual
  -- type. Rechecking every inner proof at every interface turns a
  -- sequence of constant-size adapters into repeated whole-proof walks.
  let params := (← inferType cert).getAppArgs.pop
  let t ← inferType price
  mkAppOptM ``Portable.Certificate.estimate
    ((params ++ #[t.appFn!.appArg!,t.appArg!,price,cert]).map some)

private theorem multiple {A : Type} (time : A → Nat) (k : Nat) :
    Dominated (fun x => k * (time x + 1)) time :=
  ⟨k, fun _ => le_rfl⟩

/-- Remove an internal uniform coefficient on a cost plus a constant. -/
def uniform (cert type k : Expr) : MetaM Expr := do
  restate cert (← mkAppM ``multiple #[← advertised type,k])

end MachineKit.Control.Quote.Work
