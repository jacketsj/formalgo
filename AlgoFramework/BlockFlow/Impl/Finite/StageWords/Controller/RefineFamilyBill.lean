import BlockFlow.Impl.Finite.StageWords.Controller.RefineFamilyWork
import BlockFlow.Impl.Finite.StageWords.Controller.RefineBuilderBill
import BlockFlow.Impl.Finite.StageWords.Controller.RefineSettingsFee

/-! Uniform work of the physical numerical processing of the
actual sparse family returned by the hierarchy. The represented
shape bounds apply even to an unsuccessful family-local solve. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl BlockFlow.Impl.Finite BlockFlow.Impl.Settings BlockFlow.Impl.Sampling
open BlockFlow.MaxFlow.Input BlockFlow.Gen

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

-- Sketch: The actual shape preparation and fixed count
-- circuit run once. The builder cost may be used only on a
-- passing count check, regardless of the numerical result.
theorem settingsCost_bound (r : VerifiedRegion Retry.flagResult) (x : FamilyFrame) (A : ℕ)
    (hfee : Words.Execution.fee (settingInput x)≤ settingsBill (a x.1) (ell x.1))
    (hbuild : countOK (x,u x) → (runBuilderRegion r).plan.cost (x,u x)≤ builderBill P (a x.1) (ell x.1) (g x.1) A) :
    (runSettingsRegion r).plan.cost x≤ settingsBill (a x.1) (ell x.1)+countFee+builderBill P (a x.1) (ell x.1) (g x.1) A+5 := by
  rw [settingsCost]
  have hh := countCost (countData (x,u x))
  by_cases h : countOK (x,u x)
  · rw [if_pos h]
    have hb := hbuild h
    omega
  · rw [if_neg h]
    omega

/-- Uniform actual family-local numerical time, on the
physically represented point and the all-path sparse family
volume envelope, with the public outer magnitude reserve. -/
-- Sketch: Substitute the exact actual shape settings. Its
-- uniform logarithmic work and count guard have an independent
-- checked proof. On passage apply the complete actual builder,
-- header, retry and readout sparse work allowance.
theorem settingsCost_source (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor) (hc : P.PhysicalStage b.ell c)
    (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List ℕ) (i : ℕ)
    (f : Family (P.n+P.redEdges)) (hf : P.FamilyWithin b f)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤ cfg.2.2) (A : ℕ) (hA : cfg.2.2≤2^A)
    (hS : 0<S) (hgrid : S≤2^(cfg.2.1*b.ell)) (hq : (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value=true)
    (r : VerifiedRegion Retry.flagResult) (hr : ∀ x,r.plan.cost x≤ Retry.controllerWork x) :
    (runSettingsRegion r).plan.cost (sourceFamily P b S c q cfg xs i f)≤
      settingsBill cfg.1 b.ell+countFee+builderBill P cfg.1 b.ell cfg.2.1 A+5 := by
  let x := sourceFamily P b S c q cfg xs i f
  have hAdeq := (settings_bounds P b S c q cfg xs i f F hF hcap hb hc hf hC).1
  have hfee := settingsFee_source P F hF hcap b hb S c hc q cfg xs i f hf hC
  have hset := settings_source_eq P b S c q cfg xs i f hAdeq
  have hbuild (h : countOK (x,u x)) : (runBuilderRegion r).plan.cost (x,u x)≤ builderBill P cfg.1 b.ell cfg.2.1 A := by
    change (x,u x)=sourceSF P b S c q cfg xs i f at hset
    rw [hset] at h ⊢
    exact builderCost_source P F hF hcap b hb S c hc q cfg xs i f hf hC A hA hS hgrid hq h r hr
  exact settingsCost_bound P r x A hfee hbuild

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
