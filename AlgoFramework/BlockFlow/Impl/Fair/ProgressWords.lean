import Engine.Library.CutIndices
import BlockFlow.Impl.Fair.RoutingPack

/-! Extract the progress row in exactly the two source enumeration orders. -/

namespace BlockFlow.Impl.Fair.ProgressWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open CMGPrep.EndpointCells RoutingWords

variable {n m L : ℕ} (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)

def input : CutIndices.Input := (SweepWords.marks S,graphEdges G)

theorem mark (i : Fin n) :
    Coordinates.read (SweepWords.marks S) i.val = if S[i.val] then 1 else 0 := by
  simp [Coordinates.read,SweepWords.marks,i.isLt]

theorem vertices :
    CutIndices.vertices (input G S) =
      (Buckets.row (a.extend G S).vertices 0).map Fin.val := by
  have hn : CutIndices.nodeCount (input G S) = n := by
    simp [CutIndices.nodeCount,input,SweepWords.marks]
  rw [CutIndices.vertices,IndexFilter.selected_eq _ _ _ (fun i : Fin n => S[i.val]) hn]
  · simp [RowData.extend,Buckets.row]
  · intro i
    simp only [CutIndices.node,input,mark]
    cases S[i.val] <;> decide

theorem crossings :
    CutIndices.boundary (input G S) =
      (addresses (a.extend G S) 0).map Fin.val := by
  have hm : CutIndices.edgeCount (input G S) = m := List.length_ofFn
  rw [CutIndices.boundary,IndexFilter.selected_eq _ _ _
    (fun i : Fin m => S[(G.tail i).val] != S[(G.head i).val]) hm]
  · simp [addresses,RowData.extend,Buckets.row,Function.comp_def]
  · intro i
    have he : Coordinates.read (graphEdges G) i.val = ((G.tail i).val,(G.head i).val) := by
      simp [Coordinates.read,graphEdges,i.isLt]
    simp only [CutIndices.edge,input,he,mark]
    cases S[(G.tail i).val] <;> cases S[(G.head i).val] <;> decide

theorem work :
    CutIndices.work (input G S) = 12*(n+m)+41 := by
  simp [CutIndices.work,CutIndices.nodeCount,CutIndices.edgeCount,input,graphEdges,SweepWords.marks]

end BlockFlow.Impl.Fair.ProgressWords
