import Engine.FixedGridTrialProviders
import MachineKit.QuoteInvariantProgram

/-!
# Reusable invariant-guided flat-trial program

Expose the loop independently of its initialization and final
observer so an outer attempt may retain immutable environment
and pass the same dynamic records to the residual scan.
-/

namespace Engine.FixedGrid.Storage
open MachineKit.Control

def flatLoopProgram :
    InvariantProgram (Kernel.loop flatLoopActive flatLoopBody) :=
  .loop flatLoopActive flatLoopBound
    (.expand flatLoopFlagExpansion (.infer flatIterationFlagPlan.kernel))

set_option maxHeartbeats 15000000 in
-- Compile the shared-state numerical trial loop once for reuse across trial, attempt, and retry.
set_option synthInstance.maxHeartbeats 3000000 in
set_option synthInstance.maxSize 4096 in
noncomputable def flatLoopCode := compile_invariant_region(flatLoopProgram)

def flatTrialProgram :
    InvariantProgram (invariantController flatLoopStart flatLoopActive flatLoopBody flatLoopAnswer) :=
  .thenDo (.thenDo (.infer (Kernel.act flatLoopStart)) flatLoopProgram)
    (.infer (Kernel.act flatLoopAnswer))

end Engine.FixedGrid.Storage
