import BlockFlow.Impl.Finite.StageWords.Controller.RefineRegion
import BlockFlow.Impl.Finite.StageWords.Controller.RefineFamilyWork

/-! Local physical numerical work before the graph response.
Both guards scan their actual arrays. The graph owns the split
geometry and receives one independent tape copy. All other
shared state remains in its disjoint caller frame. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: Compute the actual public width and cap, scan the
-- retained point, then return it with the scalar result.
theorem pointStageCost (x : Configured) : pointStageRegion.plan.cost x=
    clogFee (a x+1)+2*pointBits (a x) (ell x) (g x)+pointGuardFee (x.2.1.2.2.1,pointCap x)+9 := by
  simp only [pointStageRegion,VerifiedRegion.thenDo_cost,pointPowerRegion,VerifiedRegion.congr_cost,
    pointWidthInput,widthCost,pointPowerInput,powerRegion,pointKeepRegion,pointGuardRegion,pointFinish,
    VerifiedRegion.action_cost,VerifiedRegion.first_cost,VerifiedRegion.ofBound_cost]
  change 1+(clogFee (a x+1)+2)+1+(2*pointBits (a x) (ell x) (g x)+3)+1+
    pointGuardFee (x.2.1.2.2.1,pointCap x)+1=_
  omega

-- Sketch: The only owned copy is that of the boundary data.
-- Both split envelope powers and its actual scan are charged.
theorem splitScanCost (x : Configured) : splitScanRegion.plan.cost x=
    ClonePlan.work x.2.1+Split.work x.2.1+120*ell x+
    splitGuardFee (Split.nums x.2.1,S x,zPower x,bPower x)+11 := by
  simp only [splitScanRegion,splitStageRegion,splitCopyRegion,splitCopyPrep,boundaryCloneRegion,
    splitCopyFinish,splitRegion,splitScaledRegion,splitScaledPrep,powerRegion,splitBoundRegion,splitBoundPrep,
    splitGuardPrep,splitGuardRegion,VerifiedRegion.thenDo_cost,VerifiedRegion.first_cost,
    VerifiedRegion.action_cost,VerifiedRegion.ofBound_cost]
  change 1+ClonePlan.work x.2.1+1+Split.work x.2.1+(1+(2*(25*ell x)+3))+
    (1+(2*(35*ell x)+3))+1+splitGuardFee (Split.nums x.2.1,S x,zPower x,bPower x)=_
  omega

-- Sketch: A passing split guard passes its actual computed
-- geometry and a separate copy of the original binary tape
-- into the verified hierarchy. The graph result is then used
-- by the family stage, independently of the rest of the state.
theorem afterSplitCost (call : GraphCall) (p : VerifiedRegion call) (r : VerifiedRegion Retry.flagResult)
    (x : Configured) : (afterSplitRegion call p r).plan.cost x=
    ClonePlan.work x.2.1+Split.work x.2.1+120*ell x+
    splitGuardFee (Split.nums x.2.1,S x,zPower x,bPower x)+12+
    (if splitFlag x then ClonePlan.work x.2.2.1+p.plan.cost (graphInput x)+3+
      (afterGraphRegion r).plan.cost (x,call (graphInput x)) else 1) := by
  simp only [afterSplitRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,VerifiedRegion.branch_cost,
    splitScanCost,graphStageRegion,graphCopyRegion,graphTapePrepRegion,tapeCloneRegion,graphCopyFinish,
    graphSwapRegion,splitRejectRegion,VerifiedRegion.action_cost,VerifiedRegion.first_cost,
    VerifiedRegion.ofBound_cost]
  change ClonePlan.work x.2.1+Split.work x.2.1+120*ell x+splitGuardFee (Split.nums x.2.1,S x,zPower x,bPower x)+11+
    (1+(if SplitGuard.test (Split.nums x.2.1,S x,zPower x,bPower x)=1 then _ else _))=_
  rw [SplitGuard.test_eq]
  change _+(1+(if (if splitFlag x then 1 else 0)=1 then _ else _))=_
  by_cases h : splitFlag x=true
  · simp only [h,if_true]
    change _+(1+((1+ClonePlan.work x.2.2.1+1)+p.plan.cost (graphInput x)+1+
      (afterGraphRegion r).plan.cost (x,call (graphInput x))))=_
    omega
  · simp only [h,Bool.false_eq_true,if_false,show ¬(0:ℕ)=1 by decide]

-- Sketch: On a failed first guard there is no split or graph
-- work. Its passing path pays the complete checked split stage.
theorem regionCost (call : GraphCall) (p : VerifiedRegion call) (r : VerifiedRegion Retry.flagResult)
    (x : Configured) : (region call p r).plan.cost x=
    clogFee (a x+1)+2*pointBits (a x) (ell x) (g x)+pointGuardFee (x.2.1.2.2.1,pointCap x)+10+
    (if pointFlag x.2.1.2.2.1 (pointCap x) then (afterSplitRegion call p r).plan.cost x+1 else 1) := by
  simp only [region,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,VerifiedRegion.branch_cost,
    pointStageCost,pointAcceptRegion,pointAcceptPrep,pointRejectRegion,VerifiedRegion.action_cost]
  change _+(1+(if PointGuard.test (x.2.1.2.2.1,pointCap x)=1 then _ else _))=_
  unfold PointGuard.test
  by_cases h : pointFlag x.2.1.2.2.1 (pointCap x)=true
  · simp only [h,if_true]; omega
  · simp only [h,Bool.false_eq_true,if_false,show ¬(0:ℕ)=1 by decide]

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
