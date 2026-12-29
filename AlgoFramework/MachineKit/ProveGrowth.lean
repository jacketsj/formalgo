import MachineKit.ShapeGrowth
import MachineKit.ListGrowth
import MachineKit.QuoteWork

/-! Compile the arithmetic of a work estimate compositionally. A closed
coefficient may contain a large implementation proof. It is a single
constant regardless of the internal derivation of its value. -/
namespace MachineKit.Control.Quote
open Lean Meta

private partial def growth (A x term : Expr) : MetaM Expr := do
  profileitM Exception "ProveGrowth.growth" (← getOptions) do
    let atoms := (← labelled `charge_atom).toList
    let t ← expose term (atoms ++ primitives ++
      [``Nat.log, ``Nat.log2, ``Nat.size, ``HPow.hPow, ``List.sum])
    if !t.containsFVar x.fvarId! then
      return ← mkAppOptM ``Growth.constant #[some A,none,some t]
    let add := t.isAppOf ``HAdd.hAdd || t.isAppOf ``Nat.add
    let mul := t.isAppOf ``HMul.hMul || t.isAppOf ``Nat.mul
    let big := t.isAppOf ``Max.max || t.isAppOf ``Nat.max
    if add || mul || big then
      let a ← growth A x t.appFn!.appArg!
      let b ← growth A x t.appArg!
      let op := if add then ``Growth.add else if mul then ``Growth.mul else ``Growth.max
      return ← mkAppOptM op #[some A,none,none,none,some a,some b]
    synthInstance (← mkAppM ``Growth #[← mkLambdaFVars #[x] t])

/-- Supply a growth proof directly at the certificate boundary. Leave
the existing specialized instances available for all leaf estimates. -/
def certify (op : Name) (proof : Expr) (args : Array Expr) : MetaM Expr := do
  profileitM Exception "ProveGrowth.certify" (← getOptions) do
    let price := (← inferType proof).appArg!
    let A := (← whnf (← inferType price)).bindingDomain!
    let some h ← observing? (withLocalDeclD `x A fun x => growth A x (mkApp price x)) |
      return ← mkAppM op args
    let mut signature := (← getConstInfo op).type
    let mut supplied := #[]
    let mut index := 0
    while signature.isForall && index < args.size do
      if signature.binderInfo == .default then
        supplied := supplied.push (some args[index]!)
        index := index + 1
      else if signature.bindingDomain!.isAppOf ``Growth then
        supplied := supplied.push (some h)
      else
        supplied := supplied.push none
      signature := signature.bindingBody!
    mkAppOptM op supplied

end MachineKit.Control.Quote
