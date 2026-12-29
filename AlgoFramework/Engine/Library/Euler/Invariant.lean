import Engine.Library.Euler.State

/-!
# Euler orientation: row and signed-net invariants

Every incidence still pending lies in its correct row; every
enabled incidence already consumed has a marked edge. The
signed net of the marks telescopes to the unit transfer from
the current root to the current endpoint. Marking a fresh
edge extends the open trail; discarding a consumed incidence
preserves the invariant when that edge is disabled or marked.
-/

namespace Engine.Library.Euler

open Engine Finset

variable {n m : ℕ}

/-- Unit net transfer of the currently open trail. The root and
endpoint indices may both equal the finished sentinel n. -/
def State.endpointNet (z : State n m) (v : Fin n) : ℤ :=
  (if z.root = v.val then 1 else 0) - (if z.current = v.val then 1 else 0)

/-- The semantic invariant of the executable vector traversal. -/
structure Valid (x : Input n m) (z : State n m) : Prop where
  root_le : z.root ≤ n
  current_lt : z.root < n → z.current < n
  finished : z.root = n → z.current = n
  earlier_empty : ∀ v : Fin n, v.val < z.root → Buckets.row z.remaining v = []
  row_tail : ∀ (v : Fin n) (a : Arc m), a ∈ Buckets.row z.remaining v → x.graph.tail a = v
  consumed : ∀ a : Arc m, a ∉ Buckets.row z.remaining (x.graph.tail a) →
    x.use a.1 = true → z.marks[a.1.val] ≠ none
  marked_enabled : ∀ e : Fin m, z.marks[e.val] ≠ none → x.use e = true
  balance : ∀ v : Fin n, x.graph.net (signed z.marks) v = z.endpointNet v

/-- The blank orientation and complete rows satisfy the invariant. -/
-- Sketch: All incidences are still pending, and the signed net is zero.
theorem start_valid (x : Input n m) : Valid x (start x) := by
  refine ⟨by simp [start], by simp [start], by simp [start], ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    simp [start] at hv
  · intro v a ha
    exact (x.row_mem v a).mp ha
  · intro a ha huse
    exact False.elim (ha ((x.row_mem (x.graph.tail a) a).mpr rfl))
  · intro e he
    simp [start] at he
  · intro v
    simp [start, signed, markSign, State.endpointNet, Incidence.net, Incidence.transfer]
    omega

/-- Popping changes only the selected bucket. -/
-- Sketch: Vector.getElem_set is exactly indexed replacement.
theorem State.pop_row (z : State n m) (v u : Fin n) (rest : List (Arc m)) :
    Buckets.row (z.pop v rest).remaining u =
      if v = u then rest else Buckets.row z.remaining u := by
  simp only [State.pop, Buckets.row, Vector.getElem_set, Fin.val_inj]

/-- Marking changes only the selected edge's mark. -/
-- Sketch: Vector.getElem_set.
theorem State.mark_read (x : Input n m) (z : State n m) (a : Arc m) (e : Fin m) :
    (z.mark x a).marks[e.val] = if a.1 = e then some a.2 else z.marks[e.val] := by
  simp only [State.mark, Vector.getElem_set, Fin.val_inj]

/-- Once an edge is marked it stays marked under another mark update. -/
-- Sketch: It either receives the new mark or retains its old mark.
theorem State.mark_preserves (x : Input n m) (z : State n m) (a : Arc m) (e : Fin m)
    (he : z.marks[e.val] ≠ none) : (z.mark x a).marks[e.val] ≠ none := by
  rw [State.mark_read]
  split <;> simp_all

/-- A pop of a nonempty row retains the old tail invariant, and
only its first incidence may have just ceased to be present. -/
-- Sketch: Substitute the indexed replacement and use cons membership.
theorem State.pop_removed (z : State n m) {v : Fin n} {a : Arc m} {rest : List (Arc m)}
    (hrow : Buckets.row z.remaining v = a :: rest) (u : Fin n) (b : Arc m)
    (h : b ∉ Buckets.row (z.pop v rest).remaining u) :
    b = a ∨ b ∉ Buckets.row z.remaining u := by
  rw [State.pop_row] at h
  by_cases heq : v = u
  · subst u
    rw [if_pos rfl] at h
    rw [hrow]
    by_cases hb : b = a
    · exact Or.inl hb
    · right
      simp [hb, h]
  · rw [if_neg heq] at h
    exact Or.inr h

/-- Popping an incidence whose edge is disabled or marked preserves Valid. -/
-- Sketch: The row invariants use pop_row and pop_removed; the marked
-- edges, position and signed-net invariant are unchanged.
theorem Valid.pop_marked {x : Input n m} {z : State n m} (hz : Valid x z)
    {v : Fin n} {a : Arc m} {rest : List (Arc m)}
    (hrow : Buckets.row z.remaining v = a :: rest)
    (hskip : x.use a.1 = true → z.marks[a.1.val] ≠ none) :
    Valid x (z.pop v rest) := by
  refine ⟨hz.root_le, hz.current_lt, hz.finished, ?_, ?_, ?_, hz.marked_enabled, hz.balance⟩
  · intro u hu
    have h := hz.earlier_empty u hu
    rw [State.pop_row]
    by_cases heq : v = u
    · subst u
      rw [hrow] at h
      contradiction
    · simpa [heq] using h
  · intro u b hb
    rw [State.pop_row] at hb
    by_cases heq : v = u
    · subst u
      rw [if_pos rfl] at hb
      apply hz.row_tail v b
      rw [hrow]
      exact List.mem_cons_of_mem _ hb
    · rw [if_neg heq] at hb
      exact hz.row_tail u b hb
  · intro b hb huse
    rcases z.pop_removed hrow (x.graph.tail b) b hb with h | h
    · subst b
      exact hskip huse
    · exact hz.consumed b h huse

/-- The signed vector of a mark update is the update of the old
signed vector at that edge. -/
-- Sketch: Check the selected edge and all other indices.
theorem signed_mark (x : Input n m) (z : State n m) (a : Arc m) :
    signed (z.mark x a).marks =
      Function.update (signed z.marks) a.1 (if a.2 then 1 else -1) := by
  funext e
  by_cases he : a.1 = e
  · subst e
    rw [signed, State.mark_read, if_pos rfl, Function.update_self]
    cases a.2 <;> rfl
  · rw [signed, State.mark_read, if_neg he, Function.update_of_ne (Ne.symm he)]
    rfl

/-- Marking an unmarked edge adds the unit incidence transfer from
its oriented tail to its oriented head. -/
-- Sketch: Apply Incidence.net_update to the signed update, then
-- split the two orientations.
theorem mark_net (x : Input n m) (z : State n m) (a : Arc m)
    (hfresh : z.marks[a.1.val] = none) (v : Fin n) :
    x.graph.net (signed (z.mark x a).marks) v =
      x.graph.net (signed z.marks) v + Incidence.transfer (x.graph.tail a) (x.graph.head a) (1 : ℤ) v := by
  rw [signed_mark, x.graph.net_update]
  have hz : signed z.marks a.1 = 0 := by simp [signed, hfresh, markSign]
  rw [hz, sub_zero]
  rcases a with ⟨e, b⟩
  cases b
  · simp [Incidence.tail, Incidence.head, Incidence.transfer]
    split <;> split <;> omega
  · rfl

/-- Marking a fresh enabled incidence from the current endpoint
extends the trail and preserves the invariant. -/
-- Sketch: The mark is never overwritten. The local incidence
-- transfer telescopes with the current root-to-endpoint balance.
theorem Valid.mark_fresh {x : Input n m} {z : State n m} (hz : Valid x z)
    (a : Arc m) (hcur : (x.graph.tail a).val = z.current)
    (huse : x.use a.1 = true) (hfresh : z.marks[a.1.val] = none) :
    Valid x (z.mark x a) := by
  have hroot : z.root < n := by
    have hc : z.current < n := by rw [← hcur]; exact (x.graph.tail a).isLt
    by_contra hn
    have heq : z.root = n := by have := hz.root_le; omega
    have := hz.finished heq
    omega
  refine ⟨hz.root_le, fun _ => (x.graph.head a).isLt, ?_,
    hz.earlier_empty, hz.row_tail, ?_, ?_, ?_⟩
  · intro he
    change z.root = n at he
    omega
  · intro b hb hbe
    exact z.mark_preserves x a b.1 (hz.consumed b hb hbe)
  · intro e he
    rw [State.mark_read] at he
    by_cases h : a.1 = e
    · subst e
      exact huse
    · exact hz.marked_enabled e (by simpa [h] using he)
  · intro v
    rw [mark_net x z a hfresh v, hz.balance]
    unfold State.endpointNet Incidence.transfer
    have ht : (x.graph.tail a = v) ↔ z.current = v.val := by
      rw [← hcur, Fin.val_inj]
    have hh : (x.graph.head a = v) ↔ (x.graph.head a).val = v.val :=
      (Fin.val_inj).symm
    simp only [ht, hh, State.mark]
    abel

/-- Marking a row's head and popping it commute: they change
different vectors and the mark determines the current endpoint. -/
-- Sketch: Expand the two record updates.
theorem State.pop_mark_comm (x : Input n m) (z : State n m) (v : Fin n)
    (a : Arc m) (rest : List (Arc m)) :
    (z.pop v rest).mark x a = (z.mark x a).pop v rest := rfl

end Engine.Library.Euler
