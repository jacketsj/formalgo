import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderPackedBill
import BlockFlow.Impl.Finite.StageWords.Controller.RefineRetryPairWork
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
theorem retryCost_source_payload (F : ℕ) (hF : F≤ P.capSum) (hcap : ∀ e,0<P.cap e)
    (b : P.Setup) (hb : Setup.Rep P F b) (S : ℕ) (c : P.FiniteCursor)
    (q : PointData P.n P.redEdges P.redEdges) (cfg : Config) (xs : List ℕ) (i : ℕ)
    (f : Family (P.n+P.redEdges)) (hf : P.FamilyWithin b f)
    (hC : 2^(outerCapBits cfg.1 b.ell cfg.2.1)≤ cfg.2.2)
    (hc : countOK (sourceSF P b S c q cfg xs i f))
    (r : VerifiedRegion Retry.flagResult) (hr : ∀ x,r.plan.cost x≤ Retry.controllerWork x)
    {N : ℕ} (d : SysData ℚ N (f.count+P.redEdges) (P.redEdges+(P.redEdges+P.redEdges))) (co : FCoefs ℚ N)
    (sc : HeaderWords.Scalars) :
    (runRetryRegion r).plan.cost (sourceSF P b S c q cfg xs i f,PayloadHeader.build (sc,PayloadWords.pack d co))≤ retryBill P cfg.1 b.ell cfg.2.1 := by
  have hrows : (PayloadHeader.build (sc,PayloadWords.pack d co)).1.1.2.1.1.length≤3*P.redEdges :=
    (HeaderGuard.packed_retry_rows d co sc).le.trans (by omega)
  exact retryCost_pair P F hF hcap b hb S c q cfg xs i f hf (PayloadHeader.build (sc,PayloadWords.pack d co)) hrows hC hc r hr

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
