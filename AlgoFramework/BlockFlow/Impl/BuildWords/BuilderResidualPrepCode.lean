import BlockFlow.Impl.BuildWords.BuilderResiduals
import BlockFlow.Impl.BuildWords.BuilderCoefficients
import MachineKit.Retain
import MachineKit.MobileGrowth

/-! Checked preparation boundaries for resource propagation. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords MachineKit.Control

-- Each preparation retains the raw frame or several sparse tables.
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

noncomputable def balancePrepCode := compile_invariant_region
  (InvariantProgram.infer balancePrepare.kernel)
noncomputable def capacityPrepCode := compile_invariant_region
  (InvariantProgram.infer capacityPrepare.kernel)
noncomputable def loadPrepCode := compile_invariant_region
  (InvariantProgram.infer loadPrepare.kernel)
def denomPrepare : Algorithm (fun x : Input => (denomInput x,x)) := Algorithm.act _
noncomputable def denomInputCode := compile_invariant_region
  (InvariantProgram.infer denomPrepare.kernel)

end BlockFlow.Impl.BuildWords.BuilderFrame
