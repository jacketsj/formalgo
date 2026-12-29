import BlockFlow.Impl.Finite.StageWords.Controller.StageLoop
import BlockFlow.Impl.Finite.StageWords.Controller.ActionRegion
import MachineKit.VerifiedGuardedBody

/-! The actual ranked stage controller composes the previously
compiled physical actions. Its rollback copy, metric check and
terminal projection have separate charged regions. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.StageLoop
open Engine MachineKit.Control Formalgo.Lib.IR

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

noncomputable def stepPrep := verified_moving_action(fun z : ConfiguredReply => (z.1,z.2.1))
noncomputable def stepRegion (call : ConfiguredRefine) (p : VerifiedRegion call) :
    VerifiedRegion (step call) := stepPrep.thenDo (Controller.region call p)

def copyFee (x : Frame) := ClonePlan.work x.2+1
instance : Growth copyFee := by
  letI : Growth (fun x : Frame=>ClonePlan.work x.2) := Growth.snd (ClonePlan.work (A:=ConfiguredReply))
  unfold copyFee; infer_instance
noncomputable def copyCode := compile_moving_region((GuardedCountdown.prepare (A:=ConfiguredReply)).kernel)
noncomputable def copyRegion : VerifiedRegion (fun x : Frame => (x.2,x)) :=
  VerifiedRegion.ofBound GuardedCountdown.prepare copyCode copyFee (fun _=>le_rfl)
noncomputable def measureCode := compile_invariant_region(InvariantProgram.infer (RawMetricPlan.plan ConfiguredReply).kernel)
noncomputable def measureRegion : VerifiedRegion (fun x : ConfiguredReply => (x,RawMetricPlan.measure x)) :=
  VerifiedRegion.ofBound (RawMetricPlan.plan ConfiguredReply) measureCode RawMetricPlan.work (fun _=>le_rfl)
noncomputable def chooseRegion := verified_moving_action(GuardedCountdown.finish (A:=ConfiguredReply))
noncomputable def guardProbe := compile_checked_probe(Countdown.more GuardedCountdown.remaining (GuardedCountdown.flag flag))

noncomputable def guardRegion (call : ConfiguredRefine) (p : VerifiedRegion call) :
    VerifiedRegion (GuardedCountdown.output (step call) flag) :=
  GuardedCountdown.verified (step call) flag
    (GuardedCountdown.verifiedBody (step call) (stepRegion call p) copyRegion measureRegion chooseRegion) guardProbe

noncomputable def startCode := compile_moving_region(startPlan.kernel)
noncomputable def startRegion : VerifiedRegion start :=
  VerifiedRegion.ofBound startPlan startCode (fun _=>2) (fun _=>le_rfl)
noncomputable def terminalCode := compile_moving_region(terminalPlan.kernel)
noncomputable def terminalRegion : VerifiedRegion terminal :=
  VerifiedRegion.ofBound terminalPlan terminalCode (fun _=>5) (fun _=>by change (4:ℕ) ≤ 5; decide)

/-- The entire actual stage loop, parameterized only by its
independently verified numerical callback. -/
noncomputable def region (call : ConfiguredRefine) (p : VerifiedRegion call) :
    VerifiedRegion (output call) := (startRegion.thenDo (guardRegion call p)).thenDo terminalRegion

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.StageLoop
