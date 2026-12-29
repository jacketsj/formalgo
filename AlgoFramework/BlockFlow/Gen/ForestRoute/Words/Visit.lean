import BlockFlow.Gen.ForestRoute.Words.Representation

/-! Local simulation for the root and fresh-child visits.
An unseen source vertex guarantees one available stack cell.
The primitive visit and parent patches change only its row. -/

namespace BlockFlow.Gen.ForestRoute.Words
open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute.Discovery Engine.Library.ForestWords

variable {n m : ℕ} {x : Euler.Input n m} {s : Discovery.State n m} {z : ForestWords.State}

/-- The actual stack count is the represented source length. -/
-- Sketch: Use the allocated size and the exact logical view.
theorem Rep.stack_count (h : Rep x s z) : (stack z).1=s.stack.length := by
  have he := BoundedStack.length_view (stack z) (h.stack_len ▸ h.stack_bound)
  rw [h.stack_eq,List.length_map] at he
  exact he.symm

/-- The actual completed-order count is the represented source length. -/
-- Sketch: The same view property applies to the second buffer.
theorem Rep.done_count (h : Rep x s z) : (done z).1=s.doneRev.length := by
  have he := BoundedStack.length_view (done z) (h.done_len ▸ h.done_bound)
  rw [h.done_eq,List.length_map] at he
  exact he.symm

/-- A new unseen vertex provides room for its single stack
entry in the fixed vertex allocation. -/
-- Sketch: Prepend the unseen vertex to the duplicate-free
-- visited order and apply its finite cardinality bound.
theorem unseen_room (h : Valid x s) (v : Fin n) (hv : s.seen v=false) :
    s.stack.length < n := by
  have hn : v∉s.orderList := by
    intro hm
    have := (h.seen_order v).mpr hm
    simp [hv] at this
  have hh := (List.nodup_cons.mpr ⟨hn,h.nodup⟩).length_le_card
  simp only [List.length_cons,Discovery.State.orderList,List.length_append,List.length_reverse,
    Fintype.card_fin] at hh
  omega

-- Sketch: A visited root skip changes only the root index.
theorem Rep.skipRoot (h : Rep x s z) :
    Rep x s.skipRoot (ForestWords.skipRoot z) := by
  exact ⟨by change root z+1=s.root+1; rw [h.root_eq],
    h.cursor_len,h.visited_len,h.parents_len,h.stack_len,h.done_len,h.stack_bound,h.done_bound,
    h.cursor_bound,h.remaining,h.seen_eq,h.parent_eq,h.stack_eq,h.done_eq⟩

-- Sketch: Fresh-root push and mark change exactly the given
-- source vertex; all cursor and parent arrays stay retained.
theorem Rep.pushRoot (h : Rep x s z) (v : Fin n) (hv : root z=v.val)
    (hr : (stack z).1 < n) : Rep x (s.pushRoot v) (ForestWords.pushRoot z) := by
  refine ⟨by change root z+1=s.root+1; rw [h.root_eq],
    h.cursor_len,by change ((visited z).set (root z) 1).length=n; rw [List.length_set,h.visited_len],h.parents_len,
    by change ((stack z).2.set (stack z).1 (root z)).length=n; rw [List.length_set,h.stack_len],h.done_len,
    ?_,h.done_bound,h.cursor_bound,h.remaining,?_,h.parent_eq,?_,h.done_eq⟩
  · change (stack z).1+1≤n
    omega
  · intro u
    change Coordinates.read ((visited z).set (root z) 1) u.val=_
    rw [hv]
    change Coordinates.vector n ((visited z).set v.val 1) u=_
    rw [Coordinates.vector_set h.visited_len]
    by_cases he : u=v
    · subst u
      simp [Discovery.State.seen,Discovery.State.pushRoot,vectorFn,markCode]
    · have hne : v.val≠u.val := fun hh => he (Fin.ext hh.symm)
      simp only [Discovery.State.seen,Discovery.State.pushRoot,vectorFn,Vector.getElem_set,hne,he,if_false]
      exact h.seen_eq u
  · change BoundedStack.view (BoundedStack.push (stack z) (root z))=(v::s.stack).map Fin.val
    rw [BoundedStack.view_push _ _ (by rw [h.stack_len]; exact hr),hv,h.stack_eq]
    rfl

-- Sketch: The newly discovered destination receives the same
-- visited bit and reversed incoming direction in both states.
theorem Rep.descend (h : Rep x s z) (a : Euler.Arc m) (hr : (stack z).1 < n) :
    Rep x (s.descend x a) (ForestWords.descend z (x.graph.head a).val (ArcRowsWords.code a)) := by
  let u := x.graph.head a
  refine ⟨h.root_eq,h.cursor_len,by change ((visited z).set u.val 1).length=n; rw [List.length_set,h.visited_len],
    by change ((parents z).set u.val _).length=n; rw [List.length_set,h.parents_len],
    by change ((stack z).2.set (stack z).1 u.val).length=n; rw [List.length_set,h.stack_len],h.done_len,
    ?_,h.done_bound,h.cursor_bound,h.remaining,?_,?_,?_,h.done_eq⟩
  · change (stack z).1+1≤n
    omega
  · intro v
    change Coordinates.vector n ((visited z).set u.val 1) v=_
    rw [Coordinates.vector_set h.visited_len]
    by_cases he : v=u
    · subst v
      simp [u,Discovery.State.descend,Discovery.State.seen,vectorFn,markCode]
    · have hne : u.val≠v.val := fun hh => he (Fin.ext hh.symm)
      simp only [Discovery.State.descend,Discovery.State.seen,vectorFn,Vector.getElem_set,
        show (x.graph.head a).val≠v.val from hne,if_false,he]
      exact h.seen_eq v
  · intro v
    change Coordinates.vector n ((parents z).set u.val (ArcRowsWords.flip (ArcRowsWords.code a)+1)) v=_
    rw [Coordinates.vector_set h.parents_len,ArcRowsWords.flip_code]
    by_cases he : v=u
    · subst v
      simp [u,Discovery.State.descend,Discovery.State.parent,vectorFn,parentCode]
    · have hne : u.val≠v.val := fun hh => he (Fin.ext hh.symm)
      simp only [Discovery.State.descend,Discovery.State.parent,vectorFn,Vector.getElem_set,
        show (x.graph.head a).val≠v.val from hne,if_false,he]
      exact h.parent_eq v
  · change BoundedStack.view (BoundedStack.push (stack z) u.val)=(u::s.stack).map Fin.val
    rw [BoundedStack.view_push _ _ (by rw [h.stack_len]; exact hr),h.stack_eq]
    rfl

end BlockFlow.Gen.ForestRoute.Words
