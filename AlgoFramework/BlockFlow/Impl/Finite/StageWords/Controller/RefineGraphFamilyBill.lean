import BlockFlow.Impl.Finite.StageWords.Controller.RefineFamilyBill
import BlockFlow.Impl.Finite.StageWords.Controller.RefineSource

/-! Actual graph response induces a uniformly bounded sparse
family-local numerical call. This uses the graph's exact
indexed replay and its all-path size/weighted-volume theorem. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Finite BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.Finite.Serialization
open BlockFlow.Gen BinaryReplay BlockFlow.MaxFlow.Input

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

/-- Every observed graph reply has the uniform subsequent
local processing allowance. An absent family simply returns;
a present one is exactly the original ordered sparse family. -/
-- Sketch: The passing split and exact indexed graph replay
-- supply one actual family and read offset. Apply its all-path
-- family-size theorem to the uniform checked numerical call.
theorem graphFamilyCost_source (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor) (hc : P.PhysicalStage b.ell c)
    (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List ℕ) (i : ℕ)
    (hGlobal : 2^(globalCapBits cfg.1 b.ell cfg.2.1)≤ cfg.2.2) (A : ℕ) (hA : cfg.2.2≤2^A)
    (hS : 0<S) (hgrid : S≤2^(cfg.2.1*b.ell)) (hq : (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value=true)
    (hs : (splitGuardPlan q S b.ell).value=true)
    (call : GraphCall) (hcall : GraphCall.RealizesAt P call cfg)
    (r : VerifiedRegion Retry.flagResult) (hr : ∀ x,r.plan.cost x≤ Retry.controllerWork x) :
    (afterGraphRegion r).plan.cost (sourceConfig P b S c q cfg xs i,
      call (graphInput (sourceConfig P b S c q cfg xs i)))≤
      settingsBill cfg.1 b.ell+countFee+builderBill P cfg.1 b.ell cfg.2.1 A+8 := by
  rw [familyCost,hcall F hF hcap b hb S c q xs i hgrid hGlobal hs,run_map]
  generalize h : run xs ((graphMethod P b q S cfg.1).link drawRandom) i=z
  rcases z with ⟨z,j⟩
  cases hz : z.value with
  | none =>
    simp only [hz,graphWords,familyCheck,familyAccepted,show ¬(0:ℕ)=1 by decide,false_and,if_false]
    omega
  | some f =>
    have hval : (run xs ((graphMethod P b q S cfg.1).link drawRandom) i).1.value=some f := by rw [h,hz]
    have hf := graphReply_within P b q S cfg.1 xs i f hval
    simp only [hz,graphWords,familyCheck,familyAccepted,true_and,show (1:ℕ)=1 from rfl]
    change 2+(if c.left≤169*b.ell then (runSettingsRegion r).plan.cost (sourceFamily P b S c q cfg xs j f)+1 else 1)≤ _
    rw [if_pos hc.1]
    have hw := settingsCost_source P F hF hcap b hb S c hc q cfg xs j f hf (globalCap_numerical hGlobal) A hA hS hgrid hq r hr
    omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
