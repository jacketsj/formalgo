import BlockFlow.Impl.Finite.StageWords.Controller.RefineBuilderConfiguredBill
import BlockFlow.Impl.Finite.StageWords.Controller.RefineSourceFields
import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderBill

/-! Uniform work from a passing count guard through actual
sparse builder preparation, builder and checked header. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl BlockFlow.Impl.Hierarchy BlockFlow.Impl.Settings BlockFlow.Impl.Sampling BlockFlow.Impl.BuildWords
open BlockFlow.Impl.Finite.Serialization BlockFlow.MaxFlow.Input BlockFlow.Gen

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

/-- The actual builder succeeds on the represented physical
source data and pays a uniform sparse work allowance even
when a subsequent check rejects a numerical answer. -/
-- Sketch: Its exact source bridge supplies the actually
-- constructed serialized data. Combine normalized raw frame
-- work, all-path measured builder work and the actual
-- guarded header dispatch.
theorem builderCost_source (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor) (hc : P.PhysicalStage b.ell c)
    (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List ℕ) (i : ℕ)
    (f : Family (P.n+P.redEdges)) (hf : P.FamilyWithin b f)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤ cfg.2.2) (A : ℕ) (hA : cfg.2.2≤2^A)
    (hS : 0<S) (hgrid : S≤2^(cfg.2.1*b.ell)) (hq : (pointGuardPlan q (pointBits cfg.1 b.ell cfg.2.1)).value=true)
    (hcount : countOK (sourceSF P b S c q cfg xs i f))
    (r : VerifiedRegion Retry.flagResult) (hr : ∀ x,r.plan.cost x≤ Retry.controllerWork x) :
    (runBuilderRegion r).plan.cost (sourceSF P b S c q cfg xs i f)≤ builderBill P cfg.1 b.ell cfg.2.1 A := by
  let x := sourceSF P b S c q cfg xs i f
  have he : 1≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hCB := (Nat.pow_le_pow_right (by decide) (outerCapBits_bounds cfg.1 b.ell cfg.2.1 he).builder).trans hC
  obtain ⟨z,hz,hout⟩ := builder_output_source P b S c q cfg xs i f F hF hcap hb hc hf hC hS hgrid hq
  have hframe := Frame.sourceWorkBound P F hF hcap b hb S cfg.1 c q f cfg.2.1 cfg.2.2 A hc hgrid hq hf hC hA
  have hframeEq : frameInput x=Frame.sourceInput P b S cfg.1 c q f.rows cfg.2.2 := builder_source P b S c q cfg xs i f
  rw [←hframeEq] at hframe
  have hspan := Frame.sourceSpan_le P b S cfg.1 c q f cfg.2.2
  rw [←hframeEq] at hspan
  obtain ⟨hL,hV⟩ := P.familyWithin_caps b hb.bits f hf
  have hcopy := builderCopy_le x
  have hc' : ClonePlan.work x.1.1.2.1+ClonePlan.work x.1.2≤8*Frame.spanBill P b.ell := by
    unfold Frame.spanBill
    omega
  have hbuild := P.guardedFamily_builderWork F hF hcap b hb S cfg.1 cfg.2.1 c q f hc hS hgrid hq hf hCB hA
  have hwork : BuilderFrame.work (Frame.output (frameInput x))≤400000*P.familySourceSpanCap b.ell*(A+12*b.ell+1) := by
    rw [hframeEq,Frame.source_output]
    unfold MachineKit.Control.total at hbuild
    omega
  have hheader := headerCost_source P F hF hcap b hb S c q cfg xs i f hf hC hcount r hr hz
  change (runHeaderRegion r).plan.cost (x,PayloadWords.pack z.value.1 z.value.2)≤ _ at hheader
  change builderOutput x=_ at hout
  exact builderCost_configured P r x A cfg.1 b.ell cfg.2.1 (sourceSF_a P b S c q cfg xs i f)
    (sourceSF_ell P b S c q cfg xs i f) (sourceSF_g P b S c q cfg xs i f) hc' hframe hwork (fun _=>by
    rw [hout]
    exact hheader)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
