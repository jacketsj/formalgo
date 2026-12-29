import BlockFlow.Impl.Fair.UncrossPlan

/-! Compile both scans and the final mask selection. -/

namespace BlockFlow.Impl.Fair.UncrossWords
open Engine MachineKit.Control

instance : Growth work := by
  letI := Growth.fst (B := Mask) ResidualScan.work
  unfold work size
  infer_instance

attribute [charge_atom] work

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 6000000

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.infer prepPlan.kernel)
    (.retain ResidualScan.code ResidualScan.tree Mask)) (.infer (Kernel.act rotate)))
      (.retain ResidualScan.code ResidualScan.tree Saved)) (.infer choosePlan.kernel)

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.UncrossWords
