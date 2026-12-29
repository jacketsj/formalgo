import BlockFlow.Impl.Finite.StageWords.Controller.HeaderSparseBill

/-! Compose the generic sparse payload allowances with the
actual physical header dispatch, before specializing to a
represented threshold or source builder. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl BlockFlow.Impl.Finite.Serialization BlockFlow.MaxFlow.Input

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input)

-- Sketch: The actual sparse payload is scanned at its exact
-- supplied metric cap. Its declared row count and sparse
-- cell count bound both scan and guarded serializer work.
theorem headerCost_packed (r : VerifiedRegion Retry.flagResult) (sf : SettingsFrame)
    {N L : ℕ} (d : SysData ℚ N (L+P.redEdges) (P.redEdges+(P.redEdges+P.redEdges))) (co : FCoefs ℚ N)
    (hb : bits sf≤ digitCap (a sf.1.1) (ell sf.1.1))
    (hc : headerCap sf=2^(serializerWidth (a sf.1.1) (ell sf.1.1) (g sf.1.1)))
    (hL : L≤ P.familyCountCap (ell sf.1.1))
    (hcell : PayloadWords.columnCells d+PayloadWords.rowCells d≤ P.familyCapacity (112*ell sf.1.1))
    (hret : (runRetryRegion r).plan.cost (sf,PayloadHeader.build (headerScalars sf,PayloadWords.pack d co))≤
      retryBill P (a sf.1.1) (ell sf.1.1) (g sf.1.1)) :
    (runHeaderRegion r).plan.cost (sf,PayloadWords.pack d co)≤ headerBill P (a sf.1.1) (ell sf.1.1) (g sf.1.1) := by
  let x : HeaderFrame := (sf,PayloadWords.pack d co)
  have hscan := HeaderGuard.sparse_scan P d co (headerScalars sf) (ell sf.1.1) hL hcell (headerCap sf)
  have hser (h : HeaderGuard.ok (headerInput x,headerCap x.1)=1) :
      PayloadHeader.work (headerInput x)≤ serializeBill P (a sf.1.1) (ell sf.1.1) (g sf.1.1) := by
    change HeaderGuard.ok (headerInput x,headerCap sf)=1 at h
    rw [hc] at h
    have hm := HeaderGuard.accepted_metric (headerInput x) _ h
    exact HeaderGuard.sparse_serialize P d co (headerScalars sf) (ell sf.1.1) hL hcell (a sf.1.1) (g sf.1.1) hm
  exact headerCost_bound P r x hb hscan hser (fun _=>hret)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
