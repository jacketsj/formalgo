import Engine.FixedGridRetryProgram
import Engine.FixedGridFlagAttemptWord
import MachineKit.Retain

/-!
# Internal retry region with a certified numerical callback

The complete numerical program is compiled under the size theorem
for a single callback. This is a proof parameter in the region.
The public entry supplies it from the compiled attempt.
-/

namespace Engine.FixedGrid.Storage.Retry

open MachineKit.Control Engine.SlicedRetry Engine.FlagRetry

set_option maxHeartbeats 12000000 in
-- Compile bit decoding in isolation before combining with the cached attempt.
set_option synthInstance.maxSize 4096 in
private noncomputable def decodeCode :=
  compile_invariant_region(
    InvariantProgram.infer ((BitWords.plan.second Begin.Input).first Residual.CheckControls).kernel)

private noncomputable def fastCallTree : InvariantProgram flagCallPlan.kernel :=
  let decode := (BitWords.plan.second Begin.Input).first Residual.CheckControls
  .thenDo (.infer (Kernel.act trial))
    (.thenDo (.cached decodeCode (.infer decode.kernel)) Attempt.cachedFlagTree)

set_option maxHeartbeats 8000000 in
-- Compose the cached bit decoder and cached attempt region once.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
private noncomputable def callCode := compile_invariant_region(fastCallTree)

private noncomputable def fastOwnedNextTree :
    InvariantProgram (FlagRetry.ownedNextPlan copyHeader flagCall flagCallPlan).kernel :=
  let call := InvariantProgram.thenDo
    (.infer (FlagRetry.fetch copyHeader (A := Dynamic)).kernel)
    (InvariantProgram.retain callCode callTree (Saved Header))
  .branch (fun z : State Header Dynamic => z.1.2.2 = 1) (.infer (Kernel.act FlagRetry.preserve))
    (.thenDo call (.infer (Kernel.act FlagRetry.advance)))

private noncomputable def fastRetryTree (h : OutputBound Attempt.flagResult) :
    InvariantProgram ownedPlan.kernel :=
  let enter := InvariantProgram.expand (FlagRetry.seedExpansion initPlan (k := 3) (fun _ => le_rfl))
    (.infer (FlagRetry.seed initPlan).kernel)
  let active := fun z : State Header Dynamic => z.2 < z.1.1.2.1
  let loop := InvariantProgram.loop active
    (FlagRetry.iterationBound (callBound h) (FlagRetry.ownedNextPlan copyHeader flagCall flagCallPlan).cost)
    (.expand (FlagRetry.ownedExpansion copyHeader flagCall flagCallPlan) fastOwnedNextTree)
  .thenDo (.thenDo enter loop) (.infer (Kernel.act (fun z : State Header Dynamic => z.1.2)))

set_option maxHeartbeats 12000000 in
-- Compose the retry loop around the retained compiled attempt region.
set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 8192 in
noncomputable def retryRegion (h : OutputBound Attempt.flagResult) :=
  compile_invariant_region(fastRetryTree h)

end Engine.FixedGrid.Storage.Retry
