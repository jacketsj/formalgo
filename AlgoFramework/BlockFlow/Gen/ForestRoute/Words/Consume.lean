import BlockFlow.Gen.ForestRoute.Words.Visit

/-! Local simulation for consuming a row head and completing a
stack vertex. A row cursor advances exactly one represented
incidence; the fixed completion buffer stores the popped vertex
in increasing postorder position. -/

namespace BlockFlow.Gen.ForestRoute.Words
open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRoute.Discovery Engine.Library.ForestWords

variable {n m : ℕ} {x : Euler.Input n m} {s : Discovery.State n m} {z : ForestWords.State}

/-- If a source row still contains an incidence, its actual
cursor lies strictly inside the original packed row. -/
-- Sketch: Dropping at or beyond its length would leave no row.
theorem Rep.cursor_lt (h : Rep x s z) (v : Fin n) (a : Euler.Arc m) (as : List (Euler.Arc m))
    (hr : Buckets.row s.remaining v=a::as) :
    Coordinates.read (cursors z) v.val < (Buckets.row x.rows v).length := by
  by_contra hn
  have he := h.remaining v
  rw [hr,List.drop_eq_nil_of_le (by omega)] at he
  contradiction

/-- The actual next incidence word equals the source row head. -/
-- Sketch: Read the exact packed row cell at the represented
-- suffix start and compare the first element of that suffix.
theorem Rep.cursor_head (h : Rep x s z) (v : Fin n) (a : Euler.Arc m) (as : List (Euler.Arc m))
    (hr : Buckets.row s.remaining v=a::as) :
    Segments.get (rows (source x)) v.val (Coordinates.read (cursors z) v.val)=ArcRowsWords.code a := by
  have hk := h.cursor_lt v a as hr
  rw [source_row_get x v _ hk]
  have he := h.remaining v
  rw [hr,List.drop_eq_getElem_cons hk,List.cons.injEq] at he
  rw [he.1]

/-- Exhaustion of the represented suffix is exactly exhaustion
of the raw packed row. -/
-- Sketch: The length of the dropped suffix is the original
-- length minus the represented cursor.
theorem Rep.cursor_empty (h : Rep x s z) (v : Fin n) (hr : Buckets.row s.remaining v=[]) :
    ¬Coordinates.read (cursors z) v.val < Segments.size (rows (source x)) v.val := by
  rw [source_row_size]
  have he := congrArg List.length (h.remaining v)
  rw [hr,List.length_nil,List.length_drop] at he
  omega

-- Sketch: One indexed cursor increment deletes exactly the
-- head of one source row; the retained original CSR is immutable.
theorem Rep.popRow (h : Rep x s z) (v : Fin n) (a : Euler.Arc m) (as : List (Euler.Arc m))
    (hr : Buckets.row s.remaining v=a::as) :
    Rep x (s.popRow v as) (ForestWords.popRow z v.val) := by
  have hk := h.cursor_lt v a as hr
  have he := h.remaining v
  rw [hr,List.drop_eq_getElem_cons hk,List.cons.injEq] at he
  refine ⟨h.root_eq,by change ((cursors z).set v.val _).length=n; rw [List.length_set,h.cursor_len],
    h.visited_len,h.parents_len,h.stack_len,h.done_len,h.stack_bound,h.done_bound,?_,?_,
    h.seen_eq,h.parent_eq,h.stack_eq,h.done_eq⟩
  · intro u
    change Coordinates.vector n ((cursors z).set v.val (Coordinates.read (cursors z) v.val+1)) u≤_
    rw [Coordinates.vector_set h.cursor_len]
    by_cases hv : u=v
    · subst u
      simp only [if_true]
      omega
    · simp only [hv,if_false]
      exact h.cursor_bound u
  · intro u
    change Buckets.row (s.remaining.set v.val as) u=
      (Buckets.row x.rows u).drop (Coordinates.vector n
        ((cursors z).set v.val (Coordinates.read (cursors z) v.val+1)) u)
    rw [Coordinates.vector_set h.cursor_len]
    by_cases hv : u=v
    · subst u
      simpa [Buckets.row] using he.2
    · have hn : v.val≠u.val := fun h => hv (Fin.ext h.symm)
      simp only [Buckets.row,Vector.getElem_set,hn,if_false,hv]
      exact h.remaining u

/-- Nonempty source stack gives its exact physical top and
popped-stack view. -/
-- Sketch: Use the fixed-buffer top/tail property on its
-- corresponding list of original vertex words.
theorem Rep.stack_top (h : Rep x s z) (v : Fin n) (vs : List (Fin n)) (hs : s.stack=v::vs) :
    BoundedStack.top (stack z)=v.val ∧ BoundedStack.view (BoundedStack.pop (stack z))=vs.map Fin.val := by
  apply BoundedStack.view_pop_of_cons (stack z) (h.stack_len ▸ h.stack_bound)
  rw [h.stack_eq,hs,List.map_cons]

-- Sketch: The popped vertex has exactly one free completion
-- cell by the total visited-length invariant.
theorem Rep.finish (h : Rep x s z) (hv : Valid x s) (v : Fin n) (vs : List (Fin n))
    (hs : s.stack=v::vs) : Rep x (s.finish v vs) (ForestWords.finish z) := by
  obtain ⟨ht,hpop⟩ := h.stack_top v vs hs
  have hr : (done z).1 < n := by
    rw [h.done_count]
    have hm := hv.visited_length_le
    rw [hs,List.length_cons] at hm
    omega
  refine ⟨h.root_eq,h.cursor_len,h.visited_len,h.parents_len,h.stack_len,
    by change ((done z).2.set (done z).1 _).length=n; rw [List.length_set,h.done_len],
    ?_,?_,h.cursor_bound,h.remaining,h.seen_eq,h.parent_eq,hpop,?_⟩
  · change (stack z).1-1≤n
    have := h.stack_bound
    omega
  · change (done z).1+1≤n
    omega
  · change BoundedStack.view (BoundedStack.push (done z) (BoundedStack.top (stack z)))=
      (v::s.doneRev).map Fin.val
    rw [BoundedStack.view_push _ _ (by rw [h.done_len]; exact hr),ht,h.done_eq]
    rfl

end BlockFlow.Gen.ForestRoute.Words
