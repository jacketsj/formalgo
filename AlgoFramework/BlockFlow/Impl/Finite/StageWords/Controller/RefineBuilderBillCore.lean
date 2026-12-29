import BlockFlow.Impl.Finite.StageWords.Controller.RefineBuilderWork
import BlockFlow.Impl.Finite.StageWords.Controller.RefineLocalBill

/-! Compose physical builder ownership, normalized frame,
sparse construction and the selected actual header branch
without expanding the individual numerical subprograms. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control BlockFlow.Impl.BuildWords

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

-- Sketch: The actual frame copies and sparse construction
-- always execute. The header allowance applies only to the
-- successful observed payload used at the selected branch.
theorem builderCost_bound (r : VerifiedRegion Retry.flagResult) (x : SettingsFrame) (A : ℕ)
    (hcopy : ClonePlan.work x.1.1.2.1+ClonePlan.work x.1.2≤8*Frame.spanBill P (ell x.1.1))
    (hframe : Frame.region.plan.cost (frameInput x)≤ Frame.frameBill P (ell x.1.1) A)
    (hbuild : BuilderFrame.work (Frame.output (frameInput x))≤400000*P.familySourceSpanCap (ell x.1.1)*(A+12*ell x.1.1+1))
    (hheader : (builderOutput x).1=1 → (runHeaderRegion r).plan.cost (x,(builderOutput x).2)≤
      headerBill P (a x.1.1) (ell x.1.1) (g x.1.1)) :
    (runBuilderRegion r).plan.cost x≤ builderBill P (a x.1.1) (ell x.1.1) (g x.1.1) A := by
  rw [builderCost]
  by_cases h : (builderOutput x).1=1
  · rw [if_pos h]
    have hh := hheader h
    unfold builderBill
    omega
  · rw [if_neg h]
    unfold builderBill
    omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
