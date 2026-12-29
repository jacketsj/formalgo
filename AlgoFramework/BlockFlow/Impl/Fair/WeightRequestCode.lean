import BlockFlow.Impl.Fair.WeightRequest
import MachineKit.Retain

/-! Lower the fresh layout copies and both projections of the signed table. -/

namespace BlockFlow.Impl.Fair.WeightLoop
open Engine MachineKit.Control

noncomputable def copyTree : InvariantProgram copyPlan.kernel := .infer _
noncomputable def recordsTree : InvariantProgram (recordsPlan.first Scratch).kernel := .infer _

set_option maxHeartbeats 25000000 in
-- Each static array leaf has an explicit, separately charged copy pass.
set_option synthInstance.maxHeartbeats 5000000 in
set_option synthInstance.maxSize 32768 in
set_option maxRecDepth 16384 in
noncomputable def copyCode := compile_invariant_region(copyTree)

set_option maxHeartbeats 4000000 in
-- Compile coefficient and sign row fills independently before framing.
set_option synthInstance.maxSize 16384 in
private noncomputable def coeffFillCode :=
  compile_invariant_region(InvariantProgram.infer (Algorithm.fillRows Prod.fst coeff).kernel)

set_option maxHeartbeats 4000000 in
-- Compile sign row fill in isolation before retaining the coefficient rows.
set_option synthInstance.maxSize 16384 in
private noncomputable def signsFillCode :=
  compile_invariant_region(InvariantProgram.infer (Algorithm.fillRows Prod.fst signs).kernel)

private noncomputable def fastRecordsTree : InvariantProgram recordsPlan.kernel :=
  .thenDo
    (.thenDo (.cached coeffFillCode (.infer _))
      (InvariantProgram.retain signsFillCode (.infer _) (List CoeffRows.Row)))
    (.infer _)

set_option maxHeartbeats 4000000 in
-- Compose the two cached row fills with the final projection.
set_option synthInstance.maxSize 16384 in
private noncomputable def recordsBaseCode := compile_invariant_region(fastRecordsTree)

set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def recordsCode := recordsBaseCode.first Scratch

set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 5000000 in
-- The cached region has both the copied layout and the retained carry.
noncomputable def requestTree : InvariantProgram requestPlan.kernel :=
  .thenDo (.thenDo (.cached copyCode copyTree) (.cached recordsCode recordsTree)) (.infer _)

set_option synthInstance.maxSize 32768 in
set_option synthInstance.maxHeartbeats 5000000 in
-- Resolve the two full static layouts in the middle state.
set_option maxHeartbeats 10000000 in
-- Arrange the two retained outputs for the response.
noncomputable def requestCode := compile_invariant_region(requestTree)

end BlockFlow.Impl.Fair.WeightLoop
