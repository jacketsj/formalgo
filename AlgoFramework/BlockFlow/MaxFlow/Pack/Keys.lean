import BlockFlow.MaxFlow.Pack.Plan
import BlockFlow.MaxFlow.Check.Spec
import BlockFlow.MaxFlow.Packing

/-!
# The virtual label array contains precisely the active vertices

The universe of possible labels can be much larger than the edge
table. The compression theorem uses only the keys actually supplied.
-/

namespace BlockFlow.MaxFlow.Pack

open Check

variable (P : Input)

-- Sketch: The table is indexed in the public edge order.
theorem count_graph : count (graph P) = P.m := by simp [count, graph]

-- Sketch: Read one bounded entry of the edge table.
theorem edge_graph (e : Fin P.m) :
    edge (graph P) e.val = ((P.G.tail e).val, (P.G.head e).val, P.cap e) :=
  read_ofFn (fun i => ((P.G.tail i).val, (P.G.head i).val, P.cap i)) e (0, 0, 0)

-- Sketch: Subtract the two terminal slots to reach the tail block.
theorem key_tail (e : Fin P.m) : key (graph P) (2 + e.val) = (P.G.tail e).val := by
  rw [key, count_graph, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left, edge_graph]

-- Sketch: The second endpoint block starts after all the tails.
theorem key_head (e : Fin P.m) :
    key (graph P) (P.m + 2 + e.val) = (P.G.head e).val := by
  rw [key, count_graph, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    Nat.add_sub_cancel_left, edge_graph]

-- Sketch: Split any valid position into its terminal or endpoint case.
theorem key_active (i : Nat) (h : i < len (graph P)) :
    ∃ v : P.activeVertices, key (graph P) i = v.val.val := by
  rw [len, count_graph] at h
  by_cases h0 : i = 0
  · subst i
    exact ⟨⟨P.s, P.source_active⟩, rfl⟩
  by_cases h1 : i = 1
  · subst i
    exact ⟨⟨P.t, P.sink_active⟩, rfl⟩
  by_cases ht : i < P.m + 2
  · let e : Fin P.m := ⟨i - 2, by omega⟩
    have he : i = 2 + e.val := by simp only [e]; omega
    exact ⟨⟨P.G.tail e, P.tail_active e⟩,
      (congrArg (key (graph P)) he).trans (key_tail P e)⟩
  · let e : Fin P.m := ⟨i - (P.m + 2), by omega⟩
    have he : i = P.m + 2 + e.val := by simp only [e]; omega
    exact ⟨⟨P.G.head e, P.head_active e⟩,
      (congrArg (key (graph P)) he).trans (key_head P e)⟩

-- Sketch: Select a terminal position or a witnessing original edge
-- from the image defining the set of active labels.
theorem active_key (v : P.activeVertices) :
    ∃ i < len (graph P), key (graph P) i = v.val.val := by
  rw [len, count_graph]
  obtain ⟨a, ha⟩ := v
  simp only [Input.activeVertices, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at ha
  rcases ha with rfl | rfl | ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨2 + e.val, by omega, key_tail P e⟩
  · exact ⟨P.m + 2 + e.val, by omega, key_head P e⟩

end BlockFlow.MaxFlow.Pack
