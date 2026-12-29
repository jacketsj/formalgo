import BlockFlow.Gen.ForestRoute.Words.Consume
import BlockFlow.Gen.ForestRoute.Discovery.Advance

/-! The physical DFS step simulates every represented source
step. The only branching is the same root, exhausted row,
enabled direction and fresh-vertex decision as the source.
The fixed buffers have room by the actual traversal invariant. -/

namespace BlockFlow.Gen.ForestRoute.Words
open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute.Discovery Engine.Library.ForestWords

variable {n m : ℕ} {x : Euler.Input n m} {s : Discovery.State n m} {z : ForestWords.State}

-- Sketch: Match the source root/stack branch with its actual
-- indexed representation. In the row case, the immutable CSR
-- returns exactly the source incidence at the current cursor.
theorem Rep.advance (h : Rep x s z) (hv : Valid x s) :
    Rep x (Discovery.advance x s) (ForestWords.advance (source x) z) := by
  cases hs : s.stack with
  | nil =>
    have he : (stack z).1=0 := by rw [h.stack_count,hs]; rfl
    simp only [ForestWords.advance,Discovery.advance,he,if_pos rfl,hs,source_vertices]
    by_cases hr : s.root < n
    · let v : Fin n := ⟨s.root,hr⟩
      have hroot : root z=v.val := h.root_eq
      have hr' : root z < n := h.root_eq ▸ hr
      rw [if_pos hr',dif_pos hr]
      have hs' := h.seen_eq v
      rw [←hroot] at hs'
      rw [hs']
      cases hb : s.seen v with
      | false =>
        have hroom : (stack z).1 < n := by rw [h.stack_count]; exact unseen_room hv v hb
        simpa [markCode,hb,v] using h.pushRoot v hroot hroom
      | true =>
        simpa [markCode,hb,v] using h.skipRoot
    · have hr' : ¬root z < n := by rwa [h.root_eq]
      rw [if_neg hr',dif_neg hr]
      exact h
  | cons v vs =>
    have hne : (stack z).1≠0 := by rw [h.stack_count,hs]; simp
    obtain ⟨ht,_⟩ := h.stack_top v vs hs
    simp only [ForestWords.advance,Discovery.advance,if_neg hne,hs,ht]
    cases hr : Buckets.row s.remaining v with
    | nil =>
      rw [if_neg (h.cursor_empty v hr)]
      exact h.finish hv v vs hs
    | cons a as =>
      have hk : Coordinates.read (cursors z) v.val < Segments.size (rows (source x)) v.val := by
        rw [source_row_size]
        exact h.cursor_lt v a as hr
      rw [if_pos hk,h.cursor_head v a as hr,source_head,source_enabled]
      have hp := h.popRow v a as hr
      rw [h.seen_eq (x.graph.head a)]
      cases hu : x.use a.1 <;> cases hb : s.seen (x.graph.head a) <;>
        simp only [hu,hb,markCode,Bool.not_false,Bool.not_true,Bool.false_and,
          Bool.true_and,if_false,if_true,not_true_eq_false,false_and,true_and]
      · exact hp
      · exact hp
      · have hroom : (stack (ForestWords.popRow z v.val)).1 < n := by
          change (stack z).1 < n
          rw [h.stack_count]
          exact unseen_room hv (x.graph.head a) hb
        exact hp.descend a hroom
      · exact hp

end BlockFlow.Gen.ForestRoute.Words
