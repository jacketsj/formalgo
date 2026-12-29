import BlockFlow.Gen.ForestRoute.Discovery.RootPop

/-!
# Discovering an unvisited child

A fresh enabled destination is inserted immediately before
the active stack's top in the partial postorder. Its reversed
incidence points to that top as parent. Existing parent arcs
never point to an unvisited vertex, so child-before-parent
ordering is preserved. Neither an existing root nor an
existing parent arc is changed.
-/

namespace BlockFlow.Gen.ForestRoute.Discovery

open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

/-- Descending marks only the new child vertex. -/
-- Sketch: One indexed mark replacement.
theorem State.descend_seen (x : Euler.Input n m) (s : State n m) (a : Euler.Arc m)
    (v : Fin n) :
    (s.descend x a).seen v = if v = x.graph.head a then true else s.seen v := by
  simp [State.descend, State.seen, vectorFn, Vector.getElem_set, Fin.val_inj, eq_comm]

/-- Descending preserves every visited mark. -/
-- Sketch: The updated mark is true; all others are unchanged.
theorem State.descend_seen_mono (x : Euler.Input n m) (s : State n m) (a : Euler.Arc m)
    (v : Fin n) (hv : s.seen v = true) : (s.descend x a).seen v = true := by
  simp [State.descend_seen, hv]

/-- Descending sets exactly the child's parent arc. -/
-- Sketch: One indexed parent replacement stores the reversed arc.
theorem State.descend_parent (x : Euler.Input n m) (s : State n m) (a : Euler.Arc m)
    (v : Fin n) :
    (s.descend x a).parent v =
      if v = x.graph.head a then some (Incidence.flip a) else s.parent v := by
  simp [State.descend, State.parent, vectorFn, Vector.getElem_set, Fin.val_inj, eq_comm]

/-- Insertion of a fresh child preserves the parent-arc invariant. -/
-- Sketch: Its reversed edge has child and stack top as distinct
-- endpoints. Existing parents retain all their marked endpoints.
theorem Valid.descend_parent_arc {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) {v : Fin n} {vs : List (Fin n)} (hs : s.stack = v :: vs)
    {a : Euler.Arc m} (ht : x.graph.tail a = v)
    (huse : x.use a.1 = true) (hfresh : s.seen (x.graph.head a) = false) :
    ∀ w b, (s.descend x a).parent w = some b →
      x.graph.tail b = w ∧ x.graph.head b ≠ w ∧
        (s.descend x a).seen w = true ∧ (s.descend x a).seen (x.graph.head b) = true ∧
        x.use b.1 = true := by
  have hv : s.seen v = true := h.seen_stack (by rw [hs]; exact List.mem_cons_self)
  have hne : v ≠ x.graph.head a := by
    intro he
    rw [he, hfresh] at hv
    contradiction
  intro w b hb
  rw [State.descend_parent] at hb
  by_cases he : w = x.graph.head a
  · rw [if_pos he, Option.some.injEq] at hb
    subst b
    refine ⟨by rw [Incidence.tail_flip, he], ?_, ?_, ?_, huse⟩
    · rw [Incidence.head_flip, ht, he]
      exact hne
    · rw [State.descend_seen, if_pos he]
    · rw [Incidence.head_flip, ht]
      exact s.descend_seen_mono x a v hv
  · rw [if_neg he] at hb
    obtain ⟨hbt, hbn, hw, hp, hbuse⟩ := h.parent_arc w b hb
    exact ⟨hbt, hbn, s.descend_seen_mono x a w hw,
      s.descend_seen_mono x a _ hp, hbuse⟩

/-- Inserting the fresh child before the active stack preserves
child-before-parent ordering. -/
-- Sketch: The previous parent relations on old vertices are
-- unchanged. The new child has no old child pointing to it,
-- and its parent is in the active stack rather than the
-- completed prefix.
theorem Valid.descend_order {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    {v : Fin n} {vs : List (Fin n)} (hs : s.stack = v :: vs)
    {a : Euler.Arc m} (ht : x.graph.tail a = v)
    (hfresh : s.seen (x.graph.head a) = false) :
    (s.descend x a).orderList.Pairwise (fun v u =>
      ∀ b, (s.descend x a).parent u = some b → x.graph.head b ≠ v) := by
  let u := x.graph.head a
  have hnot : u ∉ s.orderList := by
    intro hu
    have hh := (h.seen_order u).mpr hu
    change s.seen u = false at hfresh
    rw [hfresh] at hh
    contradiction
  have hold : s.orderList.Pairwise (fun v w =>
      ∀ b, (s.descend x a).parent w = some b → x.graph.head b ≠ v) := by
    apply h.order.imp_of_mem
    intro v' w hv' hw hh b hb
    have hne : w ≠ u := fun he => hnot (he ▸ hw)
    rw [State.descend_parent, if_neg hne] at hb
    exact hh b hb
  obtain ⟨hd, hstack, hcross⟩ := List.pairwise_append.mp hold
  change List.Pairwise _ (s.doneRev.reverse ++ u :: s.stack)
  apply List.pairwise_append.mpr
  refine ⟨hd, List.pairwise_cons.mpr ⟨?_, hstack⟩, ?_⟩
  · intro w hw b hb
    have hne : w ≠ u := by
      intro he
      exact hnot (he ▸ List.mem_append_right _ hw)
    rw [State.descend_parent, if_neg hne] at hb
    exact h.unseen_not_parent hfresh hb
  · intro d hd' w hw b hb
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [State.descend_parent, if_pos rfl, Option.some.injEq] at hb
      subst b
      rw [Incidence.head_flip, ht]
      intro he
      have hv : v ∈ s.stack := by rw [hs]; exact List.mem_cons_self
      exact h.stack_not_done hv (he.symm ▸ List.mem_reverse.mp hd')
    · exact hcross d hd' w hw b hb

/-- Discovering a fresh enabled child preserves all traversal
invariants before the corresponding incidence is consumed. -/
-- Sketch: Insert a new visited vertex, preserving the order and
-- parent contracts. All roots are unchanged, since the new
-- vertex receives a parent arc.
theorem Valid.descend {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    {v : Fin n} {vs : List (Fin n)} (hs : s.stack = v :: vs)
    {a : Euler.Arc m} (ht : x.graph.tail a = v)
    (huse : x.use a.1 = true) (hfresh : s.seen (x.graph.head a) = false) :
    Valid x (s.descend x a) := by
  have hnot : x.graph.head a ∉ s.orderList := by
    intro hh
    have ht' := (h.seen_order _).mpr hh
    rw [hfresh] at ht'
    contradiction
  refine ⟨h.root_le, ?_, order_insert_nodup s h.nodup hnot, ?_, h.row_tail,
    ?_, h.done_empty, h.descend_parent_arc hs ht huse hfresh, h.descend_order hs ht hfresh, ?_⟩
  · intro w
    rw [State.descend_seen]
    change _ ↔ w ∈ s.doneRev.reverse ++ x.graph.head a :: s.stack
    rw [order_insert_mem, ← h.seen_order]
    by_cases he : w = x.graph.head a <;> simp [he]
  · intro w hw
    exact s.descend_seen_mono x a w (h.scanned w hw)
  · intro b hb hbu
    exact s.descend_seen_mono x a _ (h.consumed b hb hbu)
  · intro w q hw hq hpw hpq hne
    have hroot (t : Fin n) (ht' : (s.descend x a).parent t = none) :
        t ≠ x.graph.head a := by
      intro he
      rw [State.descend_parent, if_pos he] at ht'
      contradiction
    have hwd := hroot w hpw
    have hqd := hroot q hpq
    rw [State.descend_seen, if_neg hwd] at hw
    rw [State.descend_seen, if_neg hqd] at hq
    rw [State.descend_parent, if_neg hwd] at hpw
    rw [State.descend_parent, if_neg hqd] at hpq
    exact h.roots_disjoint w q hw hq hpw hpq hne

/-- Popping a row and discovering a child commute as updates
because they change disjoint state fields. -/
-- Sketch: Expand the two constant-size record updates.
theorem descend_popRow (x : Euler.Input n m) (s : State n m) (a : Euler.Arc m)
    (v : Fin n) (rest : List (Euler.Arc m)) :
    (s.popRow v rest).descend x a = (s.descend x a).popRow v rest := rfl

end BlockFlow.Gen.ForestRoute.Discovery
