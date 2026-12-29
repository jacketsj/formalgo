import MachineKit.VerifiedRegion
import MachineKit.MovingRegion

/-! A moving primitive action can drop its original array leaves
with the checked handle relocation, while retaining the ordinary
one-event charge for the mathematical action. -/
namespace MachineKit.Control.Quote
open Lean Meta Elab Term Engine

elab "verified_moving_action" "(" f:term ")" : term => do
  let f ← Term.elabTerm f none
  Term.synthesizeSyntheticMVarsNoPostponing
  let f ← instantiateMVars f
  let a ← mkAppM ``Algorithm.act #[f]
  let p ← mkAppM ``Algorithm.kernel #[a]
  let c ← movingRegion p
  let result ← mkAppM ``VerifiedRegion.action #[f,c]
  check result
  return result

end MachineKit.Control.Quote
