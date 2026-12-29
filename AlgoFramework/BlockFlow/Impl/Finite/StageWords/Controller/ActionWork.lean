import BlockFlow.Impl.Finite.StageWords.Controller.ActionRegion
import BlockFlow.Impl.Finite.StageWords.Controller.PhysicalReplay
import BlockFlow.Impl.Finite.StageWords.BoundaryPublicWidth
import MachineKit.VerifiedRegionWork

/-! One physical stage action pays just the selected boundary
or singleton trim and any actual subsequent numerical call. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller
open Engine Engine.Library MachineKit.Control BlockFlow.Gen BlockFlow.MaxFlow.Input
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

-- Sketch: Expand the four fixed ownership transformations and
-- the two independently compiled guards. The numerical subcall
-- sees exactly the trimmed state and is paid only on passage.
theorem region_cost (call : ConfiguredRefine) (p : VerifiedRegion call) (x : Configured) :
    (region call p).plan.cost x=if x.2.1.2.1.2.2=0 then Boundary.work x.2.1+3 else
      let r := Trim.output (trimInput x.2)
      Trim.work (trimInput x.2)+4+(if r.1=1 then p.plan.cost (x.1,withPoint x.2 r.2)+5 else 2) := by
  simp only [region,VerifiedRegion.congr_cost,VerifiedRegion.branch_cost,VerifiedRegion.thenDo_cost,
    boundaryStageRegion,boundaryPrepRegion,boundaryRegion,boundaryFinishRegion,
    VerifiedRegion.action_cost,VerifiedRegion.first_cost,VerifiedRegion.ofBound_cost,
    trimStageRegion,trimPrepRegion,trimRegion,trimFinishRegion,callRegion,callPrepRegion,
    callFinishRegion,finishRegion,abortRegion]
  split
  · omega
  · split <;> omega

variable (P : BlockFlow.MaxFlow.Input)

/-- A complete physical action has a uniform linear boundary
and trim allowance. Any refinement allowance is required only
on the actual successfully trimmed point. -/
-- Sketch: If the stage counter is zero, use the public boundary
-- estimate. Otherwise each singleton trim has one edge row
-- of public precision; on passage invoke the local allowance.
theorem region_source_cost (F S : ℕ) (hF : F≤P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (c : P.FiniteCursor) (cfg : Config)
    (xs : List ℕ) (i : ℕ) (call : ConfiguredRefine) (p : VerifiedRegion call) (B : ℕ)
    (hcall : ∀ q, (singletonTrimPlan c.point S (75*b.ell+3)).value=some q →
      p.plan.cost (cfg,sourceState P b S {c with point:=q} xs i)≤B) :
    (region call p).plan.cost (cfg,sourceState P b S c xs i)≤5000*(b.ell+1)*(P.n+P.redEdges+1)+B := by
  rw [region_cost]
  dsimp only
  by_cases h : c.left=0
  · rw [if_pos (show (sourceState P b S c xs i).1.2.1.2.2=0 from h)]
    have hB := Boundary.source_work_public P F S hF hcap b hb c
    change Boundary.work (Boundary.sourceInput P b S c)+3≤_
    nlinarith
  · rw [if_neg (show (sourceState P b S c xs i).1.2.1.2.2≠0 from h),trim_source P,Trim.work_formula,Trim.source_output]
    change ((75*b.ell+3+1)*(15*P.redEdges)+44*P.redEdges+56)+4+
      (if (Trim.encodeReply c.point (singletonTrimPlan c.point S (75*b.ell+3)).value).1=1 then _ else _)≤_
    cases ht : (singletonTrimPlan c.point S (75*b.ell+3)).value with
    | none =>
      simp only [Trim.encodeReply,show ¬(0:ℕ)=1 by decide,if_false]
      nlinarith
    | some q =>
      simp only [Trim.encodeReply,if_pos rfl]
      have hq := hcall q ht
      change (75*b.ell+3+1)*(15*P.redEdges)+44*P.redEdges+56+4+
        (p.plan.cost (cfg,sourceState P b S {c with point:=q} xs i)+5)≤_
      nlinarith

end BlockFlow.Impl.Finite.Outer.StageWords.Controller
