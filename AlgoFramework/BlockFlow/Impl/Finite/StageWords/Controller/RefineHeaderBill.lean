import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderSourcePayload
import BlockFlow.Impl.Finite.StageWords.Controller.RefineFamilyCorrect

/-! Uniform header and retry work at the actual represented
family's successful sparse builder output, even when a later
physical numerical guard rejects the data. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl BlockFlow.Impl.Hierarchy BlockFlow.Impl.Sampling BlockFlow.Impl.Settings
open BlockFlow.Impl.Finite.Serialization BlockFlow.MaxFlow.Input BlockFlow.Gen

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

/-- Complete actual packed header and retry work at a
represented successful rational builder output. -/
-- Sketch: Bound the raw record counts by the actual sparse
-- builder capacity. The width scan always executes, but its
-- successful branch bounds the serializer's logarithmic price.
-- The returned header has the exact original row count.
theorem headerCost_source (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List ℕ) (i : ℕ)
    (f : Family (P.n+P.redEdges)) (hf : P.FamilyWithin b f)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤ cfg.2.2)
    (hc : countOK (sourceSF P b S c q cfg xs i f))
    (r : VerifiedRegion Retry.flagResult) (hr : ∀ x,r.plan.cost x≤ Retry.controllerWork x)
    {z} (hz : BuildRat.build (P.familyInput b S cfg.1 c q f.rows)=some z) :
    (runHeaderRegion r).plan.cost (sourceSF P b S c q cfg xs i f,PayloadWords.pack z.value.1 z.value.2)≤
      headerBill P cfg.1 b.ell cfg.2.1 := by
  have hV := (P.familyWithin_caps b hb.bits f hf).2
  have hcell := (P.familyBuild_records b S cfg.1 c q f.rows hz).trans
    (P.familyInput_capacity b S cfg.1 c q f (112*b.ell) hV)
  exact headerCost_source_payload P F hF hcap b hb S c q cfg xs i f hf hC hc r hr z.value.1 z.value.2 hcell

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
