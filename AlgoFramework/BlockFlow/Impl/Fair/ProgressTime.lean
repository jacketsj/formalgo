import BlockFlow.Impl.Fair.ProgressExact
import BlockFlow.Impl.Fair.ProgressCost

/-! # Exact volume of a routing family transpose

The radix passes handle one record per forward membership before
duplicates are coalesced. No dense cut-by-vertex array is charged.
-/

namespace BlockFlow.Impl.Fair.ProgressWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open FamilyTranspose

theorem encoded_length (B i : Nat) (rs : List (List Nat)) :
    (FlatRuns.CSR.encodeRows B i rs).length = rs.flatten.length := by
  induction rs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [FlatRuns.CSR.encodeRows,ih]

theorem volume_source (n : Nat) (rs : List (List Nat)) :
    FamilyTranspose.volume (source n rs) = rs.flatten.length := by
  have he : FlatRuns.Expand.output (expandInput (source n rs)) =
      FlatRuns.CSR.encodeRows (n+1) 0 rs := by
    simpa [expandInput,source,FamilyTranspose.base,table,queries,cutCount,vertexCount,FlatRuns.Expand.rowQueries]
      using FlatRuns.Expand.output_rows (n+1) 0 rs
  rw [← expanded_length,expanded]
  dsimp only
  rw [he,encoded_length]

variable {n m L : ℕ} (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)

theorem volume_eq :
    FamilyTranspose.volume (prepare (raw G a S)).1 = (a.extend G S).vertexSize := by
  let r := Buckets.row (a.extend G S).vertices
  have hs : (prepare (raw G a S)).1 = source n (SegmentSums.keys r) := by
    rw [prepared]
    simp only [segments,SegmentLayout.csr_pack,source,SegmentSums.keys,List.length_ofFn,r]
  rw [hs,volume_source]
  exact (SegmentSums.payload r).trans (UpdateWords.count_eq _)

-- Sketch: Count the original two payloads in the compaction
-- phase and only the extended vertex memberships in the radix pass.
theorem budget_eq :
    let b := n*(L+1+1)+(L+1)
    let v := (a.extend G S).vertexSize
    budget (raw G a S) = (b.log2+1)*(5*v+18)+28*v+
      20*n+15*m+3*(a.vertexSize+a.edgeSize)+26*L+181 := by
  have hd := dims (raw G a S)
  have hn : (raw G a S).1.1.length = n := by simp [raw,input,SweepWords.marks]
  have hm : (raw G a S).1.2.length = m := List.length_ofFn
  have hv : (raw G a S).2.1.1.length = a.vertexSize :=
    (SegmentSums.payload (Buckets.row a.vertices)).trans (UpdateWords.count_eq a)
  have he : (raw G a S).2.2.1.length = a.edgeSize := by
    refine (SegmentSums.payload (Buckets.row a.edges)).trans ?_
    simp only [SegmentSums.count,List.sum_ofFn,RowData.edgeSize]
  have hv' : (raw G a S).2.1.2.1 = L := rfl
  have he' : (raw G a S).2.2.2.1 = L := rfl
  simp only [budget,prepPrice,SegmentTranspose.work,FamilyTranspose.work,keyBound,radix,
    vertexCount,cutCount,volume_eq,hd.1,hd.2.1,hd.2.2.1,hn,hm,hv,he,hv',he']
  ring

end BlockFlow.Impl.Fair.ProgressWords
