import BlockFlow.Impl.BuildWords.BuilderCuts
import MachineKit.MobileGrowth

/-! Checked preparation boundaries for resource propagation. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- Each preparation retains the raw frame or several sparse tables.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

noncomputable def numeratorPrepCode := compile_invariant_region
  (InvariantProgram.infer numeratorPrepare.kernel)
noncomputable def crossingPrepCode := compile_invariant_region
  (InvariantProgram.infer crossingPrepare.kernel)
noncomputable def widthPrepCode := compile_invariant_region
  (InvariantProgram.infer widthPrepare.kernel)

end BlockFlow.Impl.BuildWords.BuilderFrame
