import BlockFlow.Impl.Fair.DynamicExact

/-! # Input length and field bounds for dynamic routing -/

namespace BlockFlow.Impl.Fair.DynamicRoute
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec WeightLoop
open Formalgo Formalgo.Lib.IR MachineKit.Control CMGPrep.EndpointCells
open RoutingWords (extend pairLength)

variable {n m L d l v r : ℕ} (G : Digraph n m) (a : RowData n m L) (S : Vector Bool n)
    (b : Fin n → ℚ) (u : BoxData ℚ m) (c : Fin m → ℚ) (η : ℚ) (D w W k : ℕ)

theorem vertex_count : SegmentSums.count (Buckets.row a.vertices) = a.vertexSize :=
  UpdateWords.count_eq a

theorem edge_count : SegmentSums.count (Buckets.row a.edges) = a.edgeSize := by
  simp only [SegmentSums.count,List.sum_ofFn,RowData.edgeSize]

-- Sketch: The mask has one word per vertex and the two segment
-- headers each carry exactly the original number of rows.
theorem input_length :
    (Code.encode (Value := Nat) (input G a S b u c η D w W k)).length =
      13*m+4*n+4*L+a.vertexSize+a.edgeSize+18 := by
  have hs := ResponseWords.static_length G u b D w W
  have he : (Code.encode (Value := Nat) (encode η)).length = 3 := rfl
  have hn (i : Nat) : (Code.encode (Value := Nat) i).length = 1 := rfl
  have hc := WordMetric.listLength (List.ofFn (encode ∘ c)) (k := 3) (fun _ => rfl)
  have hm := WordMetric.listLength (SweepWords.marks S) (k := 1) (fun _ => rfl)
  have hz : (Code.encode (Value := Nat) ([] : List Nat)).length = 1 := rfl
  rw [List.length_ofFn] at hc
  rw [show (SweepWords.marks S).length = n by simp [SweepWords.marks]] at hm
  simp only [ResponseWords.params,RouteWords.params,pairLength,hz,hn] at hs
  simp only [input,payload,ProgressWords.raw,ProgressWords.input,pairLength,
    Solve.segments_length,vertex_count,edge_count,he,hc,hm,hn]
  omega

theorem mask_fits {B : ℕ} (hn : n ≤ B) (hb : 1 ≤ B) :
    WordMetric.Fits B (SweepWords.marks S) := by
  apply WordMetric.list (by simpa [SweepWords.marks] using hn)
  intro i hi
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
  apply WordMetric.nat
  split <;> omega

theorem tables_fit {B : ℕ} (hn : n ≤ B) (hm : m ≤ B) (hl : L ≤ B)
    (hv : a.vertexSize ≤ B) (he : a.edgeSize ≤ B) :
    WordMetric.Fits B (ProgressWords.raw G a S).2 :=
  WordMetric.prod
    (Solve.segments_fit (Buckets.row a.vertices) hl hn (by rw [vertex_count]; exact hv))
    (Solve.segments_fit (Buckets.row a.edges) hl hm (by rw [edge_count]; exact he))

theorem retained_sizes :
    a.vertexSize ≤ (a.extend G S).vertexSize ∧ a.edgeSize ≤ (a.extend G S).edgeSize := by
  constructor
  · rw [RowData.vertexSize,RowData.vertexSize,Fin.sum_univ_succ]
    apply le_trans _ (Nat.le_add_left _ _)
    simp [RowData.extend,Buckets.row]
  · rw [RowData.edgeSize,RowData.edgeSize,Fin.sum_univ_succ]
    apply le_trans _ (Nat.le_add_left _ _)
    simp [RowData.extend,Buckets.row]

end BlockFlow.Impl.Fair.DynamicRoute
