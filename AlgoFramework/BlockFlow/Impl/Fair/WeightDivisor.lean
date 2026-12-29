import BlockFlow.Impl.Fair.WeightWord
import MachineKit.MobileFirst

/-!
# Retain the divisor through the entire signed iteration

The countdown overwrites its own counter. Keep one additional scalar
for the arithmetic mean of the completed actions.
-/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine MachineKit.Control

noncomputable def savedTree : InvariantProgram (plan.first Nat).kernel := tree.first Nat

noncomputable def savedCode := code.first Nat

end BlockFlow.Impl.Fair.WeightLoop
