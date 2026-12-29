import BlockFlow.Impl.Finite.StageWords.Controller.SearchLoop
import BlockFlow.Impl.Finite.StageWords.Controller.ThresholdRegion

/-! Full physical search assembled through independently
compiled threshold calls. The public search fuel and live
cap bound the actual search's retained state. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.SearchLoop
open Engine MachineKit.Control Formalgo.Lib.IR

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def trialFee (x : State) := ClonePlan.work x.1+1
instance : Growth trialFee := by
  letI : Growth (fun x : State=>ClonePlan.work x.1) := Growth.fst (ClonePlan.work (A:=Search.Shared))
  unfold trialFee; infer_instance
noncomputable def trialPrepCode := compile_moving_region(prepare.kernel)
noncomputable def trialPrepRegion : VerifiedRegion (fun x : State => (request x,x)) :=
  VerifiedRegion.ofBound prepare trialPrepCode trialFee (fun _=>le_rfl)
noncomputable def trialFinish := verified_moving_action(fun z : Decision × State => record z.2 z.1)
noncomputable def trialRegion (call : ThresholdCall) (p : VerifiedRegion call) :
    VerifiedRegion (fun x : State => record x (call (request x))) :=
  (trialPrepRegion.thenDo (p.first State)).thenDo trialFinish
noncomputable def doneRegion := verified_moving_action(done)
noncomputable def activeProbe := compile_checked_probe(active)
noncomputable def stepRegion (call : ThresholdCall) (p : VerifiedRegion call) : VerifiedRegion (step call) :=
  VerifiedRegion.branch active activeProbe (trialRegion call p) doneRegion

def copyFee (x : Frame) := ClonePlan.work x.2+1
instance : Growth copyFee := by
  letI : Growth (fun x : Frame=>ClonePlan.work x.2) := Growth.snd (ClonePlan.work (A:=State))
  unfold copyFee; infer_instance
noncomputable def copyCode := compile_moving_region((GuardedCountdown.prepare (A:=State)).kernel)
noncomputable def copyRegion : VerifiedRegion (fun x : Frame => (x.2,x)) :=
  VerifiedRegion.ofBound GuardedCountdown.prepare copyCode copyFee (fun _=>le_rfl)
noncomputable def measureCode := compile_invariant_region(InvariantProgram.infer (RawMetricPlan.plan State).kernel)
noncomputable def measureRegion : VerifiedRegion (fun x : State => (x,RawMetricPlan.measure x)) :=
  VerifiedRegion.ofBound (RawMetricPlan.plan State) measureCode RawMetricPlan.work (fun _=>le_rfl)
noncomputable def chooseRegion := verified_moving_action(GuardedCountdown.finish (A:=State))
noncomputable def guardProbe := compile_checked_probe(Countdown.more GuardedCountdown.remaining (GuardedCountdown.flag tag))
noncomputable def guardRegion (call : ThresholdCall) (p : VerifiedRegion call) :
    VerifiedRegion (GuardedCountdown.output (step call) tag) :=
  GuardedCountdown.verified (step call) tag
    (GuardedCountdown.verifiedBody (step call) (stepRegion call p) copyRegion measureRegion chooseRegion) guardProbe
noncomputable def startRegion := verified_moving_action(start)
noncomputable def finishCode := compile_moving_region(finishPlan.kernel)
noncomputable def finishRegion : VerifiedRegion finish :=
  VerifiedRegion.ofBound finishPlan finishCode (fun _=>4) (fun _=>by change (3:ℕ) ≤ 4; decide)

/-- Complete actual search compiled from the separately checked
numerical callback and ranked threshold controller. -/
noncomputable def region (call : ThresholdCall) (p : VerifiedRegion call) :
    VerifiedRegion (output call) := (startRegion.thenDo (guardRegion call p)).thenDo finishRegion

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.SearchLoop
