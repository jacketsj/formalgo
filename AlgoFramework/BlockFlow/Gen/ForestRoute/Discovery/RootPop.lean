import BlockFlow.Gen.ForestRoute.Discovery.Invariant

/-!
# Root, row-pop and completion transitions

The traversal's root scan begins a new tree only after all
previously visited vertices have completed. Its component
is therefore distinct from all previous roots. Popping a
row changes no parent or visited mark, and removing a
consumed incidence preserves the endpoint invariant when
its enabled destination is already visited. Completing an
exhausted vertex leaves the partial postorder unchanged.
-/

namespace BlockFlow.Gen.ForestRoute.Discovery

open Engine Engine.Library BlockFlow.Gen.BinaryRounding
open BlockFlow.Gen.ForestRouting

variable {n m : ℕ}

/-- Insert a fresh vertex at the boundary between completed
vertices and the active stack. -/
-- Sketch: Expand nodup of the append and cons.
theorem order_insert_nodup (s : State n m) {v : Fin n}
    (hnd : s.orderList.Nodup) (hv : v ∉ s.orderList) :
    (s.doneRev.reverse ++ v :: s.stack).Nodup := by
  obtain ⟨hd, hs, hds⟩ := List.nodup_append.mp hnd
  have hnot : v ∉ s.doneRev.reverse ∧ v ∉ s.stack := by
    simpa [State.orderList, not_or] using hv
  refine List.nodup_append.mpr ⟨hd, List.nodup_cons.mpr ⟨hnot.2, hs⟩, ?_⟩
  intro u hu w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact fun he => hnot.1 (he ▸ hu)
  · exact hds u hu w hw

/-- Membership after a fresh-stack insertion. -/
-- Sketch: Rearrange the append and cons membership disjunction.
theorem order_insert_mem (s : State n m) (v u : Fin n) :
    u ∈ s.doneRev.reverse ++ v :: s.stack ↔ u = v ∨ u ∈ s.orderList := by
  simp [State.orderList, or_left_comm]

/-- Beginning a tree marks just its root. -/
-- Sketch: It changes one indexed Boolean entry.
theorem State.pushRoot_seen (s : State n m) (v u : Fin n) :
    (s.pushRoot v).seen u = if u = v then true else s.seen u := by
  simp [State.pushRoot, State.seen, vectorFn, Vector.getElem_set, Fin.val_inj, eq_comm]

/-- Root insertion preserves all old visit marks. -/
-- Sketch: Either the mark is replaced by true or it is left untouched.
theorem State.pushRoot_seen_mono (s : State n m) (v u : Fin n) (hu : s.seen u = true) :
    (s.pushRoot v).seen u = true := by
  simp [State.pushRoot_seen, hu]

/-- Scanning an already visited root preserves validity. -/
-- Sketch: Only the root index increases; the new scanned vertex
-- is already marked.
theorem Valid.skipRoot {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) (hr : s.root < n) (hv : s.seen ⟨s.root, hr⟩ = true) :
    Valid x s.skipRoot := by
  refine ⟨by simp [State.skipRoot]; omega, h.seen_order, h.nodup, ?_,
    h.row_tail, h.consumed, h.done_empty, h.parent_arc, h.order, h.roots_disjoint⟩
  intro v hlt
  change v.val < s.root + 1 at hlt
  change s.seen v = true
  by_cases h' : v.val < s.root
  · exact h.scanned v h'
  · have he : v = (⟨s.root, hr⟩ : Fin n) := Fin.ext (by
      change v.val = s.root
      omega)
    rwa [he]

/-- Beginning a fresh root from an empty stack preserves validity. -/
-- Sketch: The new root had no parent. Its component is disjoint
-- from all old roots because the old visited set was closed
-- under reachability when the stack was empty.
theorem Valid.pushRoot {x : Euler.Input n m} {s : State n m}
    (h : Valid x s) (hr : s.root < n) (hs : s.stack = [])
    (hv : s.seen ⟨s.root, hr⟩ = false) :
    Valid x (s.pushRoot ⟨s.root, hr⟩) := by
  let v : Fin n := ⟨s.root, hr⟩
  change s.seen v = false at hv
  change Valid x (s.pushRoot v)
  have hnone := h.unseen_parent_none hv
  have hnot : v ∉ s.orderList := by
    intro hd
    have hh := (h.seen_order v).mpr hd
    simp [hv] at hh
  refine ⟨by simp [State.pushRoot]; omega, ?_, order_insert_nodup s h.nodup hnot, ?_,
    h.row_tail, ?_, h.done_empty, ?_, ?_, ?_⟩
  · intro u
    rw [State.pushRoot_seen]
    change _ ↔ u ∈ s.doneRev.reverse ++ v :: s.stack
    rw [order_insert_mem, ← h.seen_order]
    by_cases he : u = v <;> simp [he]
  · intro u hlt
    change u.val < s.root + 1 at hlt
    by_cases h' : u.val < s.root
    · exact s.pushRoot_seen_mono v u (h.scanned u h')
    · have he : u = v := Fin.ext (by
        change u.val = s.root
        omega)
      simp [State.pushRoot_seen, he]
  · intro a ha huse
    exact s.pushRoot_seen_mono v _ (h.consumed a ha huse)
  · intro u a ha
    obtain ⟨ht, hn, hu, hw, he⟩ := h.parent_arc u a ha
    exact ⟨ht, hn, s.pushRoot_seen_mono v u hu, s.pushRoot_seen_mono v _ hw, he⟩
  · change (s.doneRev.reverse ++ v :: s.stack).Pairwise _
    rw [hs]
    have ho := h.order
    simp only [State.orderList, hs, List.append_nil] at ho
    apply List.pairwise_append.mpr
    refine ⟨ho, by simp, ?_⟩
    intro u hu w hw a ha
    have he : w = v := by simpa using hw
    subst w
    change s.parent v = some a at ha
    rw [hnone] at ha
    contradiction
  · intro u w hu hw hpu hpw hne
    change s.parent u = none at hpu
    change s.parent w = none at hpw
    by_cases hu' : u = v
    · subst u
      have hw' : w ≠ v := Ne.symm hne
      have hwold : s.seen w = true := by simpa [State.pushRoot_seen, hw'] using hw
      intro hreach
      have hh := h.seen_reach_of_stack_empty hs hwold (reach_symm hreach)
      simp [hv] at hh
    · have huold : s.seen u = true := by simpa [State.pushRoot_seen, hu'] using hu
      by_cases hw' : w = v
      · subst w
        intro hreach
        have hh := h.seen_reach_of_stack_empty hs huold hreach
        simp [hv] at hh
      · have hwold : s.seen w = true := by simpa [State.pushRoot_seen, hw'] using hw
        exact h.roots_disjoint u w huold hwold hpu hpw hne

/-- A popped incidence is the only row record that may have
ceased to be present. -/
-- Sketch: Compare the chosen row to its old head-plus-tail list.
theorem State.popRow_removed (s : State n m) {v : Fin n} {a : Euler.Arc m}
    {rest : List (Euler.Arc m)} (hrow : Buckets.row s.remaining v = a :: rest)
    (u : Fin n) (b : Euler.Arc m)
    (hb : b ∉ Buckets.row (s.popRow v rest).remaining u) :
    b = a ∨ b ∉ Buckets.row s.remaining u := by
  rw [State.popRow_read] at hb
  by_cases he : v = u
  · subst u
    rw [if_pos rfl] at hb
    rw [hrow]
    by_cases h' : b = a
    · exact Or.inl h'
    · exact Or.inr (by simp [h', hb])
  · exact Or.inr (by simpa [he] using hb)

/-- Consume an incidence whose enabled destination is already
visited. The row operation preserves the traversal invariant. -/
-- Sketch: Only the selected row loses a record, and a completed
-- vertex cannot be that nonempty row.
theorem Valid.popRow {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    {v : Fin n} {a : Euler.Arc m} {rest : List (Euler.Arc m)}
    (hrow : Buckets.row s.remaining v = a :: rest)
    (hskip : x.use a.1 = true → s.seen (x.graph.head a) = true) :
    Valid x (s.popRow v rest) := by
  refine ⟨h.root_le, h.seen_order, h.nodup, h.scanned, ?_, ?_, ?_,
    h.parent_arc, h.order, h.roots_disjoint⟩
  · intro u b hb
    rw [State.popRow_read] at hb
    by_cases he : v = u
    · subst u
      rw [if_pos rfl] at hb
      apply h.row_tail v b
      rw [hrow]
      exact List.mem_cons_of_mem _ hb
    · exact h.row_tail u b (by simpa [he] using hb)
  · intro b hb huse
    rcases s.popRow_removed hrow (x.graph.tail b) b hb with rfl | hb'
    · exact hskip huse
    · exact h.consumed b hb' huse
  · intro u hu
    rw [State.popRow_read]
    have he : v ≠ u := by
      intro he
      subst u
      have hh := h.done_empty v hu
      rw [hrow] at hh
      contradiction
    rw [if_neg he]
    exact h.done_empty u hu

/-- Complete the top vertex after its row is exhausted. -/
-- Sketch: The partial order list is unchanged, and the newly
-- completed vertex's row is empty by the step guard.
theorem Valid.finish {x : Euler.Input n m} {s : State n m} (h : Valid x s)
    {v : Fin n} {vs : List (Fin n)} (hs : s.stack = v :: vs)
    (hrow : Buckets.row s.remaining v = []) :
    Valid x (s.finish v vs) := by
  have he := s.finish_orderList hs
  refine ⟨h.root_le, fun u => ?_, by rw [he]; exact h.nodup, h.scanned,
    h.row_tail, h.consumed, ?_, h.parent_arc, ?_, h.roots_disjoint⟩
  · rw [he]
    exact h.seen_order u
  · intro u hu
    change u ∈ v :: s.doneRev at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hrow
    · exact h.done_empty u hu
  · rw [he]
    exact h.order

end BlockFlow.Gen.ForestRoute.Discovery
