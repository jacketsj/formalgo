import BlockFlow.Impl.Fair.ProgressWords
import Engine.Library.PrependSegmentExact

/-! # Insert the selected progress row ahead of both fixed tables

The vertex addresses stay unchanged. Ordinary boundary indices
move by the number of edges into the original capacity column.
-/

namespace BlockFlow.Impl.Fair.ProgressWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open CMGPrep.EndpointCells RoutingWords WeightLoop

variable {n m L : ℕ} (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)

theorem segments (r : Fin L → List (Fin n)) :
    Solve.segments r = PrependSegment.pack (SegmentSums.keys r) := by
  refine Prod.ext rfl (Prod.ext List.length_ofFn.symm ?_)
  unfold Solve.segments
  apply List.ext_getElem
  · simp [PrependSegment.pack,SegmentSums.keys]
  · intro i hi hj
    have h : i < L := by simpa using hi
    simp [PrependSegment.pack,SegmentSums.entry,SegmentSums.data,
      Coordinates.read,SegmentSums.keys,h]

theorem vertex_table :
    PrependSegment.table (0,CutIndices.vertices (input G S),
      Solve.segments (Buckets.row a.vertices)) =
      Solve.segments (Buckets.row (a.extend G S).vertices) := by
  rw [segments,segments,PrependSegment.table_pack,vertices G a S]
  congr 1
  simp [SegmentSums.keys,PrependSegment.relocate,List.ofFn_succ,RowData.extend,Buckets.row,
    Function.comp_def]

theorem edge_table :
    PrependSegment.table (m,CutIndices.boundary (input G S),
      Solve.segments (Buckets.row a.edges)) =
      Solve.segments (addresses (a.extend G S)) := by
  rw [segments,segments,PrependSegment.table_pack,crossings G a S]
  congr 1
  simp [SegmentSums.keys,PrependSegment.relocate,List.ofFn_succ,RowData.extend,Buckets.row,
    addresses,Function.comp_def,Nat.add_comm]

end BlockFlow.Impl.Fair.ProgressWords
