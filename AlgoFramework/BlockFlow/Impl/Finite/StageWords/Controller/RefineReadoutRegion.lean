import BlockFlow.Impl.Finite.StageWords.Controller.RefineReadoutView

/-! Compiled accepted readout and its explicit output width
check. A rejected solver result discards its transient arrays
and retains the full already consumed tape offset. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

noncomputable def readoutWidthInput := verified_moving_action(fun x : SolvedView=>
  ((a x.1.1,ell x.1.1,g x.1.1),x))
abbrev ReadoutWidthFrame := ℕ × SolvedView
/-- Discard the finished solver header before copying. The only
shared arrays needed by both the readout and retained state
are precisely the boundary input. -/
abbrev ReadoutSlimTail := Readout.Tail × (List ℕ × ℕ) × ℕ × ℕ
def readoutSlim (z : ReadoutWidthFrame) : Boundary.Input × ReadoutSlimTail :=
  let x := z.2
  let r := viewInput x
  (r.1,r.2,x.1.1.2.2,8*z.1+3,C x.1.1)
noncomputable def readoutSlimRegion := verified_moving_action(readoutSlim)
noncomputable def boundaryCloneCode := compile_moving_region((ClonePlan.plan Boundary.Input).kernel)
noncomputable def boundaryCloneRegion : VerifiedRegion (fun x : Boundary.Input => (x,x)) :=
  VerifiedRegion.ofBound (ClonePlan.plan Boundary.Input) boundaryCloneCode ClonePlan.work (fun _=>le_rfl)
noncomputable def readoutCopyFinish := verified_moving_action(fun z : (Boundary.Input × Boundary.Input) × ReadoutSlimTail =>
  ((z.1.1,z.2.1),(z.1.2,z.2.2.1),z.2.2.2.1,z.2.2.2.2))
noncomputable def readoutCopyRegion : VerifiedRegion (fun z : ReadoutWidthFrame=>
    (viewInput z.2,z.2.1.1.2,8*z.1+3,C z.2.1.1)) :=
  ((readoutSlimRegion.thenDo (boundaryCloneRegion.first ReadoutSlimTail)).thenDo readoutCopyFinish).congr (fun _=>rfl)
noncomputable def readoutPrepareRegion : VerifiedRegion (fun x : SolvedView =>
    (viewInput x,viewTail x)) :=
  ((readoutWidthInput.thenDo (widthRegion.first SolvedView)).thenDo readoutCopyRegion).congr (fun _=>rfl)
noncomputable def observedReadoutRegion := readoutPrepareRegion.thenDo (Readout.region.first ReadoutTail)
noncomputable def outputPowerInput := verified_moving_action(fun z : OutputFrame=>((z.2.2.1,z.2.2.2),z))
noncomputable def guardInputRegion := verified_moving_action(guardInput)
noncomputable def completeGuardRegion := verified_moving_action(completeGuard)
noncomputable def outputGuardRegion :=
  (((outputPowerInput.thenDo (powerRegion.first OutputFrame)).thenDo guardInputRegion).thenDo
    (pointGuardRegion.first State)).thenDo completeGuardRegion
noncomputable def acceptedRegion : VerifiedRegion (fun x : SolvedView =>
    let p := Readout.output (viewInput x)
    if pointFlag p (pointCap x.1.1) then (withPoint x.1.1.2 p,1) else failed x.1.1.2) :=
  (observedReadoutRegion.thenDo outputGuardRegion).congr (fun x=>by
    unfold completeGuard PointGuard.test guardInput viewTail pointCap power
    dsimp only
    split_ifs <;> simp_all)
noncomputable def rejectedRegion := verified_moving_action(fun z : SolvedView=>failed z.1.1.2)
noncomputable def solvedProbe := compile_checked_probe(fun z : SolvedView=>z.2.2=1)
noncomputable def afterViewRegion : VerifiedRegion afterView :=
  (VerifiedRegion.branch (fun z : SolvedView=>z.2.2=1) solvedProbe acceptedRegion rejectedRegion).congr (fun x=>by
    unfold afterView; rfl)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
