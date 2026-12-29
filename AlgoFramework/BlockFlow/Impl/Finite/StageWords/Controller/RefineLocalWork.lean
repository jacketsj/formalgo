import BlockFlow.Impl.Finite.StageWords.Controller.RefineLocalWorkCore
import BlockFlow.Impl.Finite.StageWords.Controller.RefineGraphFamilyBill

/-! Complete uniform work of the physical numerical callback on
a reached represented stage with its freshly trimmed point.
Only the independently bounded graph work is additive. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Finite BlockFlow.Impl.Settings BlockFlow.Gen BlockFlow.MaxFlow.Input

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

/-- Complete local refinement time under the public magnitude
reserve, for every freshly trimmed point at every represented
physical stage. The graph and the actual owned numerical retry
have their own independently checked allowance contracts. -/
-- Sketch: The point and split scans are bounded by the exact
-- retained geometry. On passage the actual graph and sparse
-- family work receive the uniform allowances, using its exact
-- indexed replay. Every rejected branch is covered by the
-- same additive bound, with its actual completed work.
theorem source_work (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor) (hc : P.PhysicalStage b.ell c)
    (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List ℕ) (i : ℕ)
    (hGlobal : 2^(globalCapBits cfg.1 b.ell cfg.2.1)≤ cfg.2.2) (A : ℕ) (hA : cfg.2.2≤2^A)
    (hS : 0<S) (hgrid : S≤2^(cfg.2.1*b.ell))
    (call : GraphCall) (hcall : GraphCall.RealizesAt P call cfg) (p : VerifiedRegion call)
    (G : ℕ) (hG : (splitGuardPlan q S b.ell).value=true → p.plan.cost (graphInput (sourceConfig P b S c q cfg xs i))≤ G)
    (r : VerifiedRegion Retry.flagResult) (hr : ∀ x,r.plan.cost x≤ Retry.controllerWork x) :
    (region call p r).plan.cost (sourceConfig P b S c q cfg xs i)≤ localBill P cfg.1 b.ell cfg.2.1 A xs.length+G := by
  let x := sourceConfig P b S c q cfg xs i
  have hC := globalCap_numerical hGlobal
  have he : 1≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hpoint : pointGuardFee (x.2.1.2.2.1,pointCap x)≤4*(P.n+5*P.redEdges)+7 := by
    unfold pointGuardFee
    change 4*((encodePoint q).1.length+(encodePoint q).2.length)+7≤ _
    simp only [encodePoint,List.length_ofFn]
    omega
  have hcl := StructuralWordWork.Bounded.clone x.2.1
  change ClonePlan.work x.2.1+1≤8*span (Boundary.sourceInput P b S {c with point:=q}) at hcl
  rw [boundarySpan P] at hcl
  have hclone : ClonePlan.work x.2.1≤8*(21+4*P.n+19*P.redEdges) := by omega
  have hsplit : Split.work x.2.1≤12*P.redEdges+9 := le_rfl
  have hsplitFee : splitGuardFee (Split.nums x.2.1,Refine.S x,zPower x,bPower x)≤8*P.redEdges+5 := by
    unfold splitGuardFee Split.nums
    simp only [List.length_map,List.length_range]
    change 4*(2*P.redEdges)+5≤ _
    omega
  have hp := source_pointFlag P b S c q cfg xs i he hC
  have hs := source_splitFlag P b S c q cfg xs i he hC
  change pointFlag x.2.1.2.2.1 (pointCap x)=(pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value at hp
  change splitFlag x=(splitGuardPlan q S b.ell).value at hs
  have hgraph (_ : pointFlag x.2.1.2.2.1 (pointCap x)=true) (ht : splitFlag x=true) : p.plan.cost (graphInput x)≤ G := by
    apply hG
    exact hs.symm.trans ht
  have hfamily (hu : pointFlag x.2.1.2.2.1 (pointCap x)=true) (ht : splitFlag x=true) :
      (afterGraphRegion r).plan.cost (x,call (graphInput x))≤ settingsBill cfg.1 b.ell+countFee+builderBill P cfg.1 b.ell cfg.2.1 A+8 :=
    graphFamilyCost_source P F hF hcap b hb S c hc q cfg xs i hGlobal A hA hS hgrid (hp.symm.trans hu) (hs.symm.trans ht) call hcall r hr
  exact regionCost_bound P call p r x A G hpoint hclone hsplit hsplitFee hgraph hfamily

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
