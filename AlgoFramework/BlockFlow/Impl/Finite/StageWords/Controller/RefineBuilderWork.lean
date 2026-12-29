import BlockFlow.Impl.Finite.StageWords.Controller.RefineBuilderRegion
import BlockFlow.Impl.Finite.StageWords.Controller.BuilderFrameBill
import MachineKit.VerifiedRegionWork

/-! Actual physical sparse builder and ownership preparation.
Only the shared boundary and family arrays are copied before
building, while the original binary tape remains retained. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control BlockFlow.Impl.BuildWords

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: Both actual shared arrays are copied once, with
-- the three fixed ownership changes charged independently.
theorem builderCopyCost (x : SettingsFrame) : builderCopyRegion.plan.cost x=
    ClonePlan.work x.1.1.2.1+ClonePlan.work x.1.2+3 := by
  simp only [builderCopyRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,builderBoundaryPrep,
    boundaryCloneRegion,VerifiedRegion.ofBound_cost,VerifiedRegion.first_cost,VerifiedRegion.action_cost,
    builderCSRPrep,csrCloneRegion,builderCopyFinish]
  change 1+ClonePlan.work x.1.1.2.1+1+ClonePlan.work x.1.2+1=_
  omega

-- Sketch: The normalized raw frame and exact sparse builder
-- are composed after the actual retained ownership copies.
theorem builderStageCost (x : SettingsFrame) : builderRegion.plan.cost x=
    ClonePlan.work x.1.1.2.1+ClonePlan.work x.1.2+3+Frame.region.plan.cost (frameInput x)+
    BuilderFrame.work (Frame.output (frameInput x)) := by
  simp only [builderRegion,VerifiedRegion.thenDo_cost,VerifiedRegion.first_cost,builderCopyCost,
    sparseBuilderRegion,VerifiedRegion.ofBound_cost]

attribute [local irreducible] builderRegion builderCopyRegion Frame.region Frame.output sparseBuilderRegion

-- Sketch: A successful actual sparse result pays the next
-- header dispatch; otherwise its flag returns immediately.
theorem builderCost (r : VerifiedRegion Retry.flagResult) (x : SettingsFrame) :
    (runBuilderRegion r).plan.cost x=
      ClonePlan.work x.1.1.2.1+ClonePlan.work x.1.2+Frame.region.plan.cost (frameInput x)+
      BuilderFrame.work (Frame.output (frameInput x))+4+
      (if (builderOutput x).1=1 then (runHeaderRegion r).plan.cost (x,(builderOutput x).2)+1 else 1) := by
  simp only [runBuilderRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,builderStageCost,
    VerifiedRegion.branch_cost,builderAcceptRegion,builderAcceptPrep,builderRejectRegion,VerifiedRegion.action_cost]
  change ClonePlan.work x.1.1.2.1+ClonePlan.work x.1.2+3+Frame.region.plan.cost (frameInput x)+
    BuilderFrame.work (Frame.output (frameInput x))+(1+(if (builderOutput x).1=1 then 1+(runHeaderRegion r).plan.cost (x,(builderOutput x).2) else 1))=_
  split <;> omega

-- Sketch: The two shared arrays are subcomponents of the
-- assembled actual builder input. Its full charged clone
-- upper bounds the sum of those two ownership copies.
theorem builderCopy_le (x : SettingsFrame) :
    ClonePlan.work x.1.1.2.1+ClonePlan.work x.1.2≤8*Controller.span (frameInput x) := by
  have h := StructuralWordWork.Bounded.clone (frameInput x)
  change ClonePlan.work (frameInput x)+1≤8*Controller.span (frameInput x) at h
  have h' : ClonePlan.work x.1.1.2.1+ClonePlan.work x.1.2≤ ClonePlan.work (frameInput x) := by
    change _≤ ClonePlan.work x.1.1.2.1+(ClonePlan.work (C x.1.1,BlockFlow.Impl.Settings.Words.alpha x.2.1,BlockFlow.Impl.Settings.Words.h x.2.1)+ClonePlan.work x.1.2+1)+1
    omega
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
