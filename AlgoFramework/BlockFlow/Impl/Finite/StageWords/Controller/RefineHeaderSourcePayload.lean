import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderConfiguredBill
import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderSourceRetry
import BlockFlow.Impl.Finite.StageWords.Controller.RefineSourceFields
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

attribute [local irreducible] headerScalars PayloadHeader.build

variable (P : BlockFlow.MaxFlow.Input)

/-- Complete actual packed header and retry work at a
represented successful rational builder output. -/
-- Sketch: Bound the raw record counts by the actual sparse
-- builder capacity. The width scan always executes, but its
-- successful branch bounds the serializer's logarithmic price.
-- The returned header has the exact original row count.
theorem headerCost_source_payload (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List ℕ) (i : ℕ)
    (f : Family (P.n+P.redEdges)) (hf : P.FamilyWithin b f)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤ cfg.2.2)
    (hc : countOK (sourceSF P b S c q cfg xs i f))
    (r : VerifiedRegion Retry.flagResult) (hr : ∀ x,r.plan.cost x≤ Retry.controllerWork x)
    {N : ℕ} (d : SysData ℚ N (f.count+P.redEdges) (P.redEdges+(P.redEdges+P.redEdges))) (co : FCoefs ℚ N)
    (hcell : PayloadWords.columnCells d+PayloadWords.rowCells d≤ P.familyCapacity (112*b.ell)) :
    (runHeaderRegion r).plan.cost (sourceSF P b S c q cfg xs i f,PayloadWords.pack d co)≤
      headerBill P cfg.1 b.ell cfg.2.1 := by
  have hE : 1≤ b.ell := by rw [hb.bits]; exact scaleBits_pos P.decisionScale_two_le
  have hL := (P.familyWithin_caps b hb.bits f hf).1
  have hbits : bits (sourceSF P b S c q cfg xs i f)≤ digitCap cfg.1 b.ell := by
    rw [sourceSF_bits]
    exact (count_source P b S c q cfg xs i f).mp hc |>.2
  have hcapEq : headerCap (sourceSF P b S c q cfg xs i f)=2^(serializerWidth cfg.1 b.ell cfg.2.1) := headerCap_source P b S c q cfg xs i f hE hC
  have ha : a (sourceSF P b S c q cfg xs i f).1.1=cfg.1 := sourceSF_a P b S c q cfg xs i f
  have he : ell (sourceSF P b S c q cfg xs i f).1.1=b.ell := sourceSF_ell P b S c q cfg xs i f
  have hg : g (sourceSF P b S c q cfg xs i f).1.1=cfg.2.1 := sourceSF_g P b S c q cfg xs i f
  exact headerCost_configured P r (sourceSF P b S c q cfg xs i f) d co cfg.1 b.ell cfg.2.1 ha he hg hbits hcapEq hL hcell (retryCost_source_payload P F hF hcap b hb S c q cfg xs i f hf hC hc r hr d co (headerScalars (sourceSF P b S c q cfg xs i f)))

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
