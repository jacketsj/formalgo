import BlockFlow.Impl.Fair.ResidualBoxPlan
import BlockFlow.Impl.Fair.ResidualRowsWord
import MachineKit.Retain

/-! # Physical residual box with retained flow and capacities -/

namespace BlockFlow.Impl.Fair.ResidualBoxWords
open Engine Engine.RationalWords MachineKit.Control

set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 2000000 in
instance : Growth work := by
  unfold work ResidualRows.work RegisterBatch.buildWork Guard.work Guard.cap start size
  dsimp only
  infer_instance

attribute [charge_atom] work

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 6000000

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer initial.kernel)
    (.retain ResidualRows.code ResidualRows.tree Input)) (.infer last.kernel)

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.ResidualBoxWords
