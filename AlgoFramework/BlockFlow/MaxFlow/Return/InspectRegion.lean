import BlockFlow.MaxFlow.Return.Run
import MachineKit.VerifiedMoving
import MachineKit.MobileGrowth
import MachineKit.Retain

/-! # Mobile verification and original-edge restoration -/
namespace BlockFlow.MaxFlow.Return
open Engine Engine.Library MachineKit.Control Check
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 3000000
set_option synthInstance.maxSize 65536

noncomputable def inspectTree : InvariantProgram inspectPlan.kernel := .infer _
noncomputable def inspectCode := compile_invariant_region(inspectTree)

instance : Growth verifyWork := by unfold verifyWork; infer_instance

noncomputable def inspectRegion : VerifiedRegion inspect :=
  VerifiedRegion.ofBound inspectPlan inspectCode verifyWork (fun x => (inspect_cost x).le)

def closeFee (z : Stage) := 3*Pack.count z.2.1+5
instance : Growth closeFee := by unfold closeFee Pack.count; infer_instance
noncomputable def closeCode := compile_moving_region(closePlan.kernel)
noncomputable def closeRegion : VerifiedRegion close :=
  VerifiedRegion.ofBound closePlan closeCode closeFee (fun z => (close_cost z).le)

end BlockFlow.MaxFlow.Return
