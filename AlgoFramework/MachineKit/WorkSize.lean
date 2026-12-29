import Engine.ServiceSize
import Engine.PricedSimulation
import MachineKit.QuoteWork

/-! The compiler can use a coarse mathematical envelope to discharge its
growth condition without changing the work shown in any theorem. -/

attribute [charge_atom] Engine.respond.work Engine.PricedSimulation.work

namespace MachineKit.Control.Growth
open Engine

theorem polynomial {A : Type} [Formalgo.Code A Nat] {size cost : A → Nat}
    [Growth size] (h : PolynomialIn size cost) : Growth cost := by
  obtain ⟨c, d, le⟩ := h.bound
  exact of_le (g := fun x => c * (size x + 1) ^ d) le

instance (priority := low) byLength {I : Type} [Formalgo.Code I Nat] {f : List I → Nat}
    [h : PolynomialIn List.length f] : Growth f :=
  polynomial h

end MachineKit.Control.Growth

namespace MachineKit.Control.Quote
open Lean Meta Engine

/-- Ask about a logical stream price before selecting a representation.
A client who already supplied a simpler time estimate needs no such
declaration. More general growth certificates are also accepted. -/
def checkServiceSize (cost : Expr) : MetaM Unit := do
  let e ← publicTime cost
  lambdaTelescope e fun xs body => do
    unless xs.size == 1 && body.isAppOf ``respond.work && body.appArg! == xs[0]! do
      return ()
    let pol ← mkAppM ``PolynomialIn #[← mkAppOptM ``List.length
      #[some (← whnf (← inferType xs[0]!)).appArg!], e]
    if let .some _ ← trySynthInstance pol then return ()
    let some goal ← observing? (mkAppM ``Growth #[e]) | return ()
    if let .some _ ← trySynthInstance goal then return ()
    throwError "the total of these state-dependent prices needs a size bound\n\
      Give an instance of\n  {pol}\n\
      Use respond.gradual with a per-request increase bound, respond.controlled with \
      an invariant, or .bound to quote a simpler total."

end MachineKit.Control.Quote
