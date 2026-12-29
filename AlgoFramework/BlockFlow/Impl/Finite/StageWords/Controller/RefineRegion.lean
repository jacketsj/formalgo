import BlockFlow.Impl.Finite.StageWords.Controller.RefineFamilyRegion

/-! Fully compiled finite numerical refinement, modular only
in its independently compiled hierarchy provider. The initial
point and split guards precede all graph requests. All local
costs charge their actual owned arrays and selected branches. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Finite BlockFlow.Approx.Level

set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

noncomputable def pointWidthInput := verified_moving_action(fun x : Configured=>((a x,ell x,g x),x))
noncomputable def pointPowerInput := verified_moving_action(fun z : ℕ × Configured=>((8*z.1+3,C z.2),z.2))
noncomputable def pointPowerRegion : VerifiedRegion (fun x : Configured=>(pointCap x,x)) :=
  (((pointWidthInput.thenDo (widthRegion.first Configured)).thenDo pointPowerInput).thenDo
    (powerRegion.first Configured)).congr (fun _=>rfl)
/-- The point guard returns the same point. Keep the disjoint
static environment, stage controls and original tape meanwhile. -/
abbrev PointKeep := Config × Boundary.Env × (ℕ × ℕ × ℕ) × StagePairs × (List ℕ × ℕ)
def pointKeep (z : ℕ × Configured) : PointGuard.Input × PointKeep :=
  let x := z.2
  ((x.2.1.2.2.1,z.1),x.1,x.2.1.1,x.2.1.2.1,x.2.1.2.2.2,x.2.2)
noncomputable def pointKeepRegion := verified_moving_action(pointKeep)
noncomputable def pointFinish := verified_moving_action(fun z : (PointGuard.Input × ℕ) × PointKeep=>
  ((z.2.1,(z.2.2.1,z.2.2.2.1,z.1.1.1,z.2.2.2.2.1),z.2.2.2.2.2),z.1.2))
noncomputable def pointStageRegion : VerifiedRegion (fun x : Configured=>(x,PointGuard.test (x.2.1.2.2.1,pointCap x))) :=
  ((pointPowerRegion.thenDo pointKeepRegion).thenDo (pointGuardRegion.first PointKeep)).thenDo pointFinish

/-- The split reads a boundary copy. The full tape is retained
independently without traversing it in the split. -/
abbrev SplitKeep := Config × (List ℕ × ℕ)
noncomputable def splitCopyPrep := verified_moving_action(fun x : Configured=>(x.2.1,x.1,x.2.2))
noncomputable def splitCopyFinish := verified_moving_action(fun z : (Boundary.Input × Boundary.Input) × SplitKeep=>
  (z.1.1,z.2.1,z.1.2,z.2.2))
noncomputable def splitCopyRegion : VerifiedRegion (fun x : Configured=>(x.2.1,x)) :=
  (splitCopyPrep.thenDo (boundaryCloneRegion.first SplitKeep)).thenDo splitCopyFinish
noncomputable def splitStageRegion := splitCopyRegion.thenDo (splitRegion.first Configured)
noncomputable def splitScaledPrep := verified_moving_action(fun z : SplitFrame=>((25*ell z.2,C z.2),z))
noncomputable def splitScaledRegion := splitScaledPrep.thenDo (powerRegion.first SplitFrame)
noncomputable def splitBoundPrep := verified_moving_action(fun z : ScaledFrame=>((35*ell z.2.2,C z.2.2),z))
noncomputable def splitBoundRegion := splitBoundPrep.thenDo (powerRegion.first ScaledFrame)
noncomputable def splitGuardPrep := verified_moving_action(splitGuardPrepare)
noncomputable def splitScanRegion := (((splitStageRegion.thenDo splitScaledRegion).thenDo splitBoundRegion).thenDo
  splitGuardPrep).thenDo (splitGuardRegion.first GraphTail)

/-- The hierarchy owns the computed split arrays. Only its
shared binary tape needs an independent copy. -/
abbrev GraphKeep := (ℕ × ℕ × ℕ × ℕ × ℕ) × Split.Output × Config × Boundary.Input × ℕ
noncomputable def tapeCloneCode := compile_moving_region((ClonePlan.plan (List ℕ)).kernel)
noncomputable def tapeCloneRegion : VerifiedRegion (fun x : List ℕ=>(x,x)) :=
  VerifiedRegion.ofBound (ClonePlan.plan (List ℕ)) tapeCloneCode ClonePlan.work (fun _=>le_rfl)
def graphTapePrep (z : CheckedSplit) : List ℕ × GraphKeep :=
  let p := graphPrepare z
  (p.1.2.2.1,p.1.1,p.1.2.1,p.2.1,p.2.2.1,p.2.2.2.2)
noncomputable def graphTapePrepRegion := verified_moving_action(graphTapePrep)
noncomputable def graphCopyFinish := verified_moving_action(fun z : (List ℕ × List ℕ) × GraphKeep=>
  ((z.2.1,z.2.2.1,z.1.1,z.2.2.2.2.2),(z.2.2.2.1,z.2.2.2.2.1,z.1.2,z.2.2.2.2.2)))
noncomputable def graphCopyRegion : VerifiedRegion graphPrepare :=
  ((graphTapePrepRegion.thenDo (tapeCloneRegion.first GraphKeep)).thenDo graphCopyFinish).congr (fun _=>rfl)
noncomputable def graphSwapRegion := verified_moving_action(fun z : GraphOutput × Configured=>(z.2,z.1))
noncomputable def graphStageRegion (call : GraphCall) (p : VerifiedRegion call) (r : VerifiedRegion Retry.flagResult) :=
  ((graphCopyRegion.thenDo (p.first Configured)).thenDo graphSwapRegion).thenDo (afterGraphRegion r)
noncomputable def splitRejectRegion := verified_moving_action(fun z : CheckedSplit=>failed z.2.2.1.2)
noncomputable def splitProbe := compile_checked_probe(fun z : CheckedSplit=>z.1.2=1)
noncomputable def afterSplitRegion (call : GraphCall) (p : VerifiedRegion call) (r : VerifiedRegion Retry.flagResult) : VerifiedRegion (fun x : Configured =>
    if splitFlag x then afterGraph x (call (graphInput x)) else failed x.2) :=
  (splitScanRegion.thenDo (VerifiedRegion.branch (fun z : CheckedSplit=>z.1.2=1) splitProbe (graphStageRegion call p r) splitRejectRegion)).congr
    (fun x=>by
      change (if SplitGuard.test (Split.nums x.2.1,S x,zPower x,bPower x)=1 then afterGraph x (call (graphInput x)) else failed x.2)=_
      rw [SplitGuard.test_eq]
      change (if (if splitFlag x then 1 else 0)=1 then afterGraph x (call (graphInput x)) else failed x.2)=_
      by_cases h : splitFlag x=true <;> simp [h])
noncomputable def pointAcceptPrep := verified_moving_action(fun z : Configured × ℕ=>z.1)
noncomputable def pointAcceptRegion (call : GraphCall) (p : VerifiedRegion call) (r : VerifiedRegion Retry.flagResult) :=
  pointAcceptPrep.thenDo (afterSplitRegion call p r)
noncomputable def pointRejectRegion := verified_moving_action(fun z : Configured × ℕ=>failed z.1.2)
noncomputable def pointProbe := compile_checked_probe(fun z : Configured × ℕ=>z.2=1)
/-- Complete physical numerical callback from one raw graph
service and its independent verified implementation. -/
noncomputable def region (call : GraphCall) (p : VerifiedRegion call) (r : VerifiedRegion Retry.flagResult) : VerifiedRegion (output call) :=
  (pointStageRegion.thenDo (VerifiedRegion.branch (fun z : Configured × ℕ=>z.2=1) pointProbe (pointAcceptRegion call p r) pointRejectRegion)).congr
    (fun _=>by unfold output PointGuard.test; dsimp only; split_ifs <;> simp_all)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
