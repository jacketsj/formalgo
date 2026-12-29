import BlockFlow.Impl.Finite.StageWords.Controller.RefineBuilderBillCore

/-! Transport the actual sparse builder allowance through the
public scalar controls, before substituting represented
source records or their computed parameter values. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control BlockFlow.Impl.BuildWords

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

-- Sketch: Substitute the three public scalar projections in
-- the independently verified aggregate builder allowance.
theorem builderCost_configured (r : VerifiedRegion Retry.flagResult) (x : SettingsFrame) (A aa ee gg : ℕ)
    (ha : a x.1.1=aa) (he : ell x.1.1=ee) (hg : g x.1.1=gg)
    (hcopy : ClonePlan.work x.1.1.2.1+ClonePlan.work x.1.2≤8*Frame.spanBill P ee)
    (hframe : Frame.region.plan.cost (frameInput x)≤ Frame.frameBill P ee A)
    (hbuild : BuilderFrame.work (Frame.output (frameInput x))≤400000*P.familySourceSpanCap ee*(A+12*ee+1))
    (hheader : (builderOutput x).1=1 → (runHeaderRegion r).plan.cost (x,(builderOutput x).2)≤ headerBill P aa ee gg) :
    (runBuilderRegion r).plan.cost x≤ builderBill P aa ee gg A := by
  subst aa ee gg
  exact builderCost_bound P r x A hcopy hframe hbuild hheader

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
