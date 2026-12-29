import BlockFlow.Impl.BuildWords.BuilderDenomCode
import BlockFlow.Impl.BuildWords.BuilderCoefficientPrepCode
import MachineKit.Retain

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- The retained raw frame and coefficient tables have concrete nested layouts.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable def retainedCoefficientTree : InvariantProgram coefficientPlan.kernel :=
  .thenDo (.thenDo (.thenDo (.cached denomStageCode retainedDenomTree) (.cached coefficientPrepCode isolatedCoefPrepTree))
    (InvariantProgram.retain CoefficientBatch.code CoefficientBatch.tree CoefSaved)) (.infer _)

set_option maxHeartbeats 4000000 in
-- Reuse the guarded scalar and fixed tape certificates through a retained frame.
noncomputable def coefficientCode := compile_invariant_region(retainedCoefficientTree)
noncomputable def coefficientCached : InvariantProgram coefficientPlan.kernel :=
  .cached coefficientCode retainedCoefficientTree

end BlockFlow.Impl.BuildWords.BuilderFrame
