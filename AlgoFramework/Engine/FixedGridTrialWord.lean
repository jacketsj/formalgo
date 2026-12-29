import Engine.FixedGridTrialProgram

/-!
# Compiled uncapped numerical trial on the flat word tape

The mathematical controller executes the actual shared-storage
sampling and local arithmetic transition. The explicit iteration
invariant bounds all live values, including the mutable heap and
cached integer dot products. The machine compiler checks the
temporary allocations and composite scalar routines in the body.
-/

namespace Engine.FixedGrid.Storage
open MachineKit.Control

attribute [charge_atom] flatControllerWork

private noncomputable def fastFlatTrialTree :
    InvariantProgram (invariantController flatLoopStart flatLoopActive flatLoopBody flatLoopAnswer) :=
  .thenDo (.thenDo (.infer (Kernel.act flatLoopStart)) (.cached flatLoopCode flatLoopProgram))
    (.infer (Kernel.act flatLoopAnswer))

set_option maxHeartbeats 8000000 in
-- Compose the cached flat trial loop with its start and answer projections.
set_option synthInstance.maxSize 4096 in
private noncomputable def flatTrialCode := compile_invariant_region(fastFlatTrialTree)

set_option maxHeartbeats 8000000 in
-- Publish the compiled flat trial loop at the word boundary.
set_option synthInstance.maxSize 4096 in
build_word flatTrialCompiled from (Mobile.certificate flatTrialCode flatControllerSolves)

end Engine.FixedGrid.Storage
