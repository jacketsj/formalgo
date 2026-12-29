import Engine.Library.ShortcutControlWords

/-! Every controller phase retains the original sparse
slot arena and vertex count. A splice is attempted only
with room for two new handles, so the occupied cursor
remains within the preallocated arena on every path. -/

namespace Engine.Library.ShortcutControlWords

open Engine Engine.Library.ShortcutStoreWords

-- Sketch: Join insertion either retains the original arena
-- or writes one fresh row into it. Neither grows its length.
theorem join_slots (s : Store) (a b : Record) (q : Nat) : (slots (insertJoin s a b q)).length = (slots s).length := by
  unfold insertJoin; split; rfl; exact (insert_lengths _ _).1

theorem splice_slots (s : Store) (i j : Nat) : (slots (splice s i j)).length = (slots s).length := by
  unfold splice
  dsimp only
  split_ifs <;> (try rw [(insert_lengths _ _).1]) <;> rw [join_slots,(erase_lengths _ _).1,(erase_lengths _ _).1]

-- Sketch: Heap and notification operations leave slot
-- storage alone; the local pairing either skips one pointer
-- or installs a bounded splice in the same arena.
theorem step_shape (x : State) (h : used (store x) ≤ (slots (store x)).length) :
    vertices (step x) = vertices x ∧ (slots (store (step x))).length = (slots (store x)).length ∧
      used (store (step x)) ≤ (slots (store (step x))).length := by
  unfold step
  split
  · exact ⟨rfl,rfl,h⟩
  · split
    · exact ⟨rfl,rfl,h⟩
    · unfold plainStep
      split_ifs <;> try exact ⟨rfl,rfl,h⟩
      unfold pairStep
      dsimp only
      split_ifs with hdeg hi hdead_i hj hdead_j hroom <;> try exact ⟨rfl,rfl,h⟩
      refine ⟨rfl,splice_slots _ _ _,?_⟩
      change used (splice (store x) (inHead (store x) (vertex x)) (outHead (store x) (vertex x))) ≤ (slots (splice _ _ _)).length
      rw [splice_slots]
      exact (splice_used _ _ _).trans hroom.1

-- Sketch: Induct over the public countdown. Its early stop
-- keeps the current state verbatim; otherwise the physical
-- arena and its occupied prefix satisfy the same invariant.
theorem result_shape (x : State) (h : used (store x) ≤ (slots (store x)).length) :
    vertices (result x) = vertices x ∧ (slots (store (result x))).length = (slots (store x)).length ∧
      used (store (result x)) ≤ (slots (store (result x))).length := by
  have hrun (j : Nat) (x : State) (h : used (store x) ≤ (slots (store x)).length) :
      vertices (Countdown.run flag step j x) = vertices x ∧
      (slots (store (Countdown.run flag step j x))).length = (slots (store x)).length ∧
      used (store (Countdown.run flag step j x)) ≤ (slots (store (Countdown.run flag step j x))).length := by
    induction j generalizing x with
    | zero => exact ⟨rfl,rfl,h⟩
    | succ j ih =>
      unfold Countdown.run
      split
      · obtain ⟨hv,hl,hu⟩ := step_shape x h
        obtain ⟨hv',hl',hu'⟩ := ih (step x) hu
        exact ⟨hv'.trans hv,hl'.trans hl,hu'⟩
      · exact ⟨rfl,rfl,h⟩
  exact hrun _ _ h

end Engine.Library.ShortcutControlWords
