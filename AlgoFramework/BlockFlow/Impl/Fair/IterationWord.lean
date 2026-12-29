import BlockFlow.Impl.Fair.IterationController

/-! # One compiled countdown over the complete physical residual step -/

namespace BlockFlow.Impl.Fair.IterationWords
open Engine MachineKit.Control

attribute [charge_atom] work

set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

noncomputable def stepTree : InvariantProgram stepPlan.kernel :=
  .thenDo (.retain StepWords.code StepWords.tree (Nat × Nat)) (.infer (Kernel.act finish))

noncomputable def tree : InvariantProgram controller :=
  .loop (Countdown.more fuel flag) bound
    (.expand (Countdown.expand stepPlan (cost := price) (fun _ => le_rfl)) stepTree)

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Fair.IterationWords
