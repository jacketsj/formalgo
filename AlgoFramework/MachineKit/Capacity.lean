import Engine.Capacity
import MachineKit.ReserveControl

/-! Refine a reserve proof to a fixed capacity per invocation. The
translation reuses exactly the same guarded expressions and representation
choices. A loop is eligible only if its body preserves its full reserve. -/

namespace MachineKit.Control.Quote.Buffers
open Lean Meta Engine

/-- Interpret the existing derivation with a second resource algebra.
Steps add, alternatives take a maximum, and read-only loops need no space. -/
partial def capacity (h : Expr) : MetaM Expr := do
  if h.isAppOf ``Kernel.Buffered.refl then
    return ← mkAppM ``Kernel.Capacity.refl #[h.appArg!]
  if h.isAppOf ``Reserve.Maps.action then
    return ← mkAppM ``Kernel.Capacity.action #[h.appArg!]
  if h.isAppOf ``Kernel.Buffered.thenDo then
    return ← mkAppM ``Kernel.Capacity.thenDo
      #[← capacity h.appFn!.appArg!,← capacity h.appArg!]
  if h.isAppOf ``Kernel.Buffered.first || h.isAppOf ``Kernel.Buffered.second then
    let law := if h.isAppOf ``Kernel.Buffered.first then
        ``Kernel.Capacity.first else ``Kernel.Capacity.second
    return ← mkAppM law #[← capacity h.appFn!.appArg!,h.appArg!]
  if h.isAppOf ``Kernel.Buffered.branch || h.isAppOf ``Kernel.Buffered.loop then
    let tests := h.getAppArgs.extract (h.getAppNumArgs - 3) h.getAppNumArgs
    let op := h.appFn!.appFn!.appFn!
    if h.isAppOf ``Kernel.Buffered.loop then
      let body ← capacity op.appArg!
      unless ← isDefEq (← inferType body).appArg! (mkNatLit 0) do
        throwError "a repeated operation can consume reserve"
      return ← mkAppM ``Kernel.Capacity.loop (#[body] ++ tests)
    return ← mkAppM ``Kernel.Capacity.branch
      (#[← capacity op.appFn!.appArg!,← capacity op.appArg!] ++ tests)
  throwError "no fixed-capacity rule for this operation"

end MachineKit.Control.Quote.Buffers
