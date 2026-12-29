import BlockFlow.Impl.Finite.StageWords.Controller.RefineWork

/-! Assemble the uniform local physical fee from the actual
point and split guards, one possible graph call, and the
subsequent family-local numerical service. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

/-- The local service bill follows the selected actual branch.
Both expensive callbacks have allowances conditional on the
actual point and split tests, and never run on a rejection. -/
-- Sketch: The initial two scans have the declared point and
-- split geometry. A passing graph request copies only the
-- retained original tape, then invokes the independently
-- bounded graph and actual family-local numerical work.
theorem regionCost_bound (call : GraphCall) (p : VerifiedRegion call) (r : VerifiedRegion Retry.flagResult)
    (x : Configured) (A G : ℕ)
    (hpoint : pointGuardFee (x.2.1.2.2.1,pointCap x)≤4*(P.n+5*P.redEdges)+7)
    (hclone : ClonePlan.work x.2.1≤8*(21+4*P.n+19*P.redEdges))
    (hsplit : Split.work x.2.1≤12*P.redEdges+9)
    (hsplitFee : splitGuardFee (Split.nums x.2.1,S x,zPower x,bPower x)≤8*P.redEdges+5)
    (hgraph : pointFlag x.2.1.2.2.1 (pointCap x)=true → splitFlag x=true → p.plan.cost (graphInput x)≤ G)
    (hfamily : pointFlag x.2.1.2.2.1 (pointCap x)=true → splitFlag x=true →
      (afterGraphRegion r).plan.cost (x,call (graphInput x))≤ settingsBill (a x) (ell x)+countFee+builderBill P (a x) (ell x) (g x) A+8) :
    (region call p r).plan.cost x≤ localBill P (a x) (ell x) (g x) A x.2.2.1.length+G := by
  rw [regionCost]
  by_cases hp : pointFlag x.2.1.2.2.1 (pointCap x)=true
  · rw [if_pos hp,afterSplitCost]
    by_cases hs : splitFlag x=true
    · rw [if_pos hs,ClonePlan.work_list]
      have hg := hgraph hp hs
      have hf := hfamily hp hs
      unfold localBill
      omega
    · rw [if_neg hs]
      unfold localBill
      omega
  · rw [if_neg hp]
    unfold localBill
    omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
