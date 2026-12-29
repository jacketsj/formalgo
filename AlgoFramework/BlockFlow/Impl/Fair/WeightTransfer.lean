import BlockFlow.Impl.Fair.WeightLayout
import BlockFlow.Impl.Fair.UpdateTransfer
import MachineKit.MobileFirst

/-! Retain the running edge sums and graph across record transfer. -/

namespace BlockFlow.Impl.Fair.WeightLoop

open Engine Engine.RationalWords MachineKit.Control

noncomputable def transferTree : InvariantProgram (UpdateWords.pass.first Carry).kernel :=
  UpdateWords.passTree.first Carry

noncomputable def transferCode := UpdateWords.passCode.first Carry

end BlockFlow.Impl.Fair.WeightLoop
