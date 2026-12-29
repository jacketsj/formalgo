import BlockFlow.Impl.Finite.StageWords.Controller.RefineHeaderBillCore

/-! Specialize the packed serializer's structural count and
arithmetic work to the public cut-family count and weighted
volume bounds, independently of how the payload was produced. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.HeaderGuard
open Engine Engine.Library Engine.FixedGrid.Storage Formalgo.Lib.IR BlockFlow.Impl
open BlockFlow.Impl.Finite.Serialization BlockFlow.MaxFlow.Input MachineKit.Control

set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 4000000

variable (P : BlockFlow.MaxFlow.Input) {N L : ℕ}
variable (d : SysData ℚ N (L+P.redEdges) (P.redEdges+(P.redEdges+P.redEdges))) (f : FCoefs ℚ N)
variable (s : HeaderWords.Scalars) (ell : ℕ)
variable (hL : L≤ P.familyCountCap ell)
    (hcell : PayloadWords.columnCells d+PayloadWords.rowCells d≤ P.familyCapacity (112*ell))

include hL hcell in
-- Sketch: All header words are the fixed scalar block and
-- actual sparse records. Each row/column cell is charged at
-- most seven words in the packed source.
theorem sparse_scan (B : ℕ) : work ((s,PayloadWords.pack d f),B)≤ Refine.headerScanBill P ell := by
  have h := packed_guard_work d f s B
  unfold Refine.headerScanBill
  omega

include hL hcell in
-- Sketch: The successful width scan provides the actual
-- logarithmic serializer price independently of all payload
-- values. Its public sparse count bounds the remaining factor.
theorem sparse_serialize (a g : ℕ) (h : inputMetric (s,PayloadWords.pack d f)≤2^(serializerWidth a ell g)) :
    PayloadHeader.work (s,PayloadWords.pack d f)≤ Refine.serializeBill P a ell g := by
  let W := serializerWidth a ell g
  have hw := packed_serializer_work d f s W h
  have hcount : PayloadWords.columnCells d+(L+P.redEdges)+PayloadWords.rowCells d+(P.redEdges+(P.redEdges+P.redEdges))≤
      P.familyCapacity (112*ell)+P.familyCountCap ell+4*P.redEdges := by omega
  have hmul := Nat.mul_le_mul_right (64*(W+3)+3) hcount
  unfold Refine.serializeBill
  change _≤(P.familyCapacity (112*ell)+P.familyCountCap ell+4*P.redEdges)*(64*(W+3)+3)+2*(W+1)+512*(W+2)+19
  omega

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.HeaderGuard
