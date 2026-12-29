import BlockFlow.Impl.BuildWords.BuilderProgram
import BlockFlow.Impl.BuildWords.BuilderResidualCode
import BlockFlow.Impl.BuildWords.BuilderCoefficientsCode
import BlockFlow.Impl.BuildWords.BuilderCutsCode
import BlockFlow.Impl.BuildWords.BuilderColumnsCode
import BlockFlow.Impl.BuildWords.BuilderStorageCode
import MachineKit.Retain

/-! The complete physical builder consists of previously checked
retained regions, linked only by bounded product rearrangements.
Each expensive sparse or rational region has its own cached proof. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine MachineKit.Control

-- The raw frame and live intermediate arrays have wide concrete layouts.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def prepareTree : InvariantProgram preparePlan.kernel :=
  .thenDo (.thenDo residualCached (InvariantProgram.retain coefficientCode retainedCoefficientTree Residuals)) (.infer _)
noncomputable def recordsTree : InvariantProgram recordsPlan.kernel :=
  .thenDo (.thenDo (InvariantProgram.retain cutCode cutCachedTree Coefficients) (InvariantProgram.retain columnCode columnTree Coefficients))
    (InvariantProgram.retain recordCode recordTree Coefficients)
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo prepareTree recordsTree) finishCached

set_option maxHeartbeats 20000000 in
-- Reuse the certificates of all component regions.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

end BlockFlow.Impl.BuildWords.BuilderFrame
