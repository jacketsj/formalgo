import BlockFlow.Impl.Fair.ProgressPlan
import BlockFlow.Impl.Fair.ProgressTranspose

/-! # Full physical progress-row construction from the original cut

The cut, endpoints and two source tables come back unchanged,
together with all three extended sparse views used by routing.
-/

namespace BlockFlow.Impl.Fair.ProgressWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open CMGPrep.EndpointCells RoutingWords WeightLoop

variable {n m L : ℕ} (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)

def raw : Raw :=
  (input G S,Solve.segments (Buckets.row a.vertices),Solve.segments (Buckets.row a.edges))

theorem prepared :
    prepare (raw G a S) =
      ((n,L+1,SegmentLayout.csr (Solve.segments (Buckets.row (a.extend G S).vertices))),
        raw G a S,Solve.segments (addresses (a.extend G S))) := by
  have hm : (input G S).2.length = m := List.length_ofFn
  have hn : (input G S).1.length = n := by simp [input,SweepWords.marks]
  have hl (r : Fin (L+1) → List (Fin n)) :
      (SegmentLayout.csr (Solve.segments r)).1.length = L+1 := by
    simp [SegmentLayout.csr,Solve.segments]
  simp only [prepare,organize,position,rearrange,put,extract,raw,hm,hn,vertex_table,edge_table,hl]

theorem output_eq :
    let e := a.extend G S
    output (raw G a S) =
      ((Solve.segments (Buckets.row e.vertices),Solve.segments (Buckets.row e.members)),
        raw G a S,Solve.segments (addresses e)) := by
  simp only [output,prepared,transpose,RowData.members]

end BlockFlow.Impl.Fair.ProgressWords
