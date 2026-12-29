import Engine.Library.StoredDevice
import MachineKit.StoredProcedures
import MachineKit.Linker

/-! Choose a proved implementation for a deterministic stream interface.
Structural recursion uses a represented state and an auxiliary stack.
Other actions are admitted only if the ordinary action compiler can
realize the selected implementation. -/

namespace MachineKit.Control.Quote
open Lean Meta Engine

private def treeProvider (step : Expr) : MetaM Expr := do
  let e ← lambdaTelescope step fun _ e => pure e.headBeta
  if e.isAppOf ``Charged.value then
    let ty ← whnf (← inferType step)
    let S := (← whnf ty.bindingBody!).bindingDomain!
    return ← Stored.procedure (← whnf S).appArg! ty.bindingDomain! step
  unless e.isAppOf ``TreeRecursion.eval do
    throwError "expected a structural tree traversal, found {step}"
  let α := e.getAppArgs[0]!
  let q := e.getAppArgs[4]!
  let (code,combine) ← Stored.treeCodes α q
  mkAppM ``Engine.Stored.DecisionCode.tree_implements #[code,combine]

@[supplier_compiler Engine.Device.Implements]
def device : Frontend := fun P => do
  let args := P.getAppArgs
  let seed := args[3]!
  let step := args[4]!
  let fee := args[5]!
  let T ← whnf (← inferType seed)
  let proof ← if T.isAppOf ``BinaryTree then
      treeProvider step
    else if let some α ← Stored.arenaLabel? T then do
      let e ← lambdaTelescope step fun _ e => pure e.headBeta
      if e.isAppOf ``Charged.value then Stored.fromInitial α seed step
      else mkAppM ``Device.ofAction_implements #[seed,step,fee]
    else mkAppM ``Device.ofAction_implements #[seed,step,fee]
  let d := (← inferType proof).appArg!
  mkAppOptM ``Supplier.mk #[none,some P,some d,some proof]

end MachineKit.Control.Quote
