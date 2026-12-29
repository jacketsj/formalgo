import BlockFlow.Impl.BuildWords.BuilderResiduals

/-! Retain the raw frame and earlier value arrays through the three
compiled residual regions. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- The raw frame and local product states have large concrete layouts.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable def residualTree : InvariantProgram residualPlan.kernel :=
  .thenDo (.thenDo (.thenDo balanceTree (capacityTree.first Residual))
    (.thenDo (.infer _) (loadTree.first (Residual × Residual)))) (.infer _)

set_option maxHeartbeats 24000000 in
-- Only local metadata fills and cached batch lifts are new.
noncomputable def residualCode := compile_invariant_region(residualTree)
noncomputable def residualCached : InvariantProgram residualPlan.kernel := .cached residualCode residualTree

end BlockFlow.Impl.BuildWords.BuilderFrame
