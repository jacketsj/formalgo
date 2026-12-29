import BlockFlow.Impl.Finite.StageWords.Controller.ActionMachine
import MachineKit.VerifiedMoving

/-! Assemble one configured stage action from separately checked
regions. The numerical callback has a generic mobile implementation
and actual path cost, retained without quotation of its internals. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine MachineKit.Control

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable def boundaryRegion : VerifiedRegion Boundary.output :=
  VerifiedRegion.ofBound Boundary.plan Boundary.machineCode Boundary.work Boundary.plan_cost
noncomputable def trimRegion : VerifiedRegion Trim.output :=
  VerifiedRegion.ofBound Trim.plan Trim.code Trim.work Trim.plan_cost

noncomputable def boundaryPrepRegion := verified_moving_action(fun x : Configured =>
  (x.2.1,x.1,x.2.2.1,x.2.2.2))
noncomputable def boundaryFinishRegion := verified_moving_action(fun z : Boundary.Result × (Config × List ℕ × ℕ) =>
  (z.2.1,((z.1.1,z.1.2.2.1),z.2.2.1,z.2.2.2),z.1.2.1,z.1.2.2.2))
noncomputable def boundaryStageRegion : VerifiedRegion (fun x : Configured => (x.1,boundaryReply x.2)) :=
  (boundaryPrepRegion.thenDo (boundaryRegion.first (Config × List ℕ × ℕ))).thenDo boundaryFinishRegion

noncomputable def trimPrepRegion := verified_moving_action(fun x : Configured =>
  (trimInput x.2,x.1,x.2.1.1,x.2.1.2.1,x.2.1.2.2.2,x.2.2.1,x.2.2.2))
noncomputable def trimFinishRegion := verified_moving_action(fun z : Trim.Output × TrimTail =>
  (z.2.1,((z.2.2.1,z.2.2.2.1,z.1.2,z.2.2.2.2.1),z.2.2.2.2.2.1,z.2.2.2.2.2.2),z.1.1))
noncomputable def trimStageRegion : VerifiedRegion (fun x : Configured =>
    let r := Trim.output (trimInput x.2); (x.1,withPoint x.2 r.2,r.1)) :=
  (trimPrepRegion.thenDo (trimRegion.first TrimTail)).thenDo trimFinishRegion

noncomputable def finishCode := compile_moving_region(finishRefine.kernel)
noncomputable def abortCode := compile_moving_region(abortTrim.kernel)
noncomputable def finishRegion : VerifiedRegion (fun z : TrimResult => (z.1,afterRefine z.2)) :=
  VerifiedRegion.ofBound finishRefine finishCode (fun _=>3) (fun x=>by rfl)
noncomputable def abortRegion : VerifiedRegion (fun z : TrimResult => (z.1,z.2.1,1,([]:List ℕ))) :=
  VerifiedRegion.ofBound abortTrim abortCode (fun _=>2) (fun x=>by rfl)

noncomputable def callPrepRegion := verified_moving_action(fun z : TrimResult => ((z.1,z.2.1),z.1))
noncomputable def callFinishRegion := verified_moving_action(fun z : Refined × Config => (z.2,z.1))
noncomputable def callRegion (call : ConfiguredRefine) (p : VerifiedRegion call) :
    VerifiedRegion (fun z : TrimResult => (z.1,afterRefine (call (z.1,z.2.1)))) :=
  ((callPrepRegion.thenDo (p.first Config)).thenDo callFinishRegion).thenDo finishRegion

noncomputable def trimProbe := compile_checked_probe(fun z : TrimResult => z.2.2=1)
noncomputable def boundaryProbe := compile_checked_probe(fun x : Configured => x.2.1.2.1.2.2=0)

/-- Exact physical action with actual selected-path work. -/
noncomputable def region (call : ConfiguredRefine) (p : VerifiedRegion call) : VerifiedRegion (configuredStep call) :=
  let active : VerifiedRegion (fun x : Configured=>(x.1,activeOutput (fun y=>call (x.1,y)) x.2)) :=
    (trimStageRegion.thenDo (VerifiedRegion.branch (fun z : TrimResult=>z.2.2=1) trimProbe (callRegion call p) abortRegion)).congr
    (fun x => by unfold activeOutput; dsimp only; split_ifs <;> rfl)
  (VerifiedRegion.branch (fun x : Configured=>x.2.1.2.1.2.2=0) boundaryProbe boundaryStageRegion active).congr (fun x => by
    unfold configuredStep step
    split_ifs <;> rfl)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller
