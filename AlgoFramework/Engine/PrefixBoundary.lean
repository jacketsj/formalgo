import Engine.PrefixEdit

/-! When the continuation test depends only on the original element,
a prefix editor changes exactly the active prefix and may examine one
additional, unchanged element. -/

namespace Engine.editPrefix

variable {A S : Type}

/-- Describe the edited prefix, unedited suffix and exact charge. -/
theorem boundary (visit : S → A → A × S × Bool) (active : A → Prop) (changeValue : A → A)
    (go : ∀ s a, active a → (visit s a).2.2 = true ∧ (visit s a).1 = changeValue a)
    (stop : ∀ s a, ¬ active a → (visit s a).2.2 = false ∧ (visit s a).1 = a)
    (seed : S) (xs : List A) :
    ∃ front rest, xs = front ++ rest ∧ (∀ a ∈ front, active a) ∧
      (∀ a ∈ rest.head?, ¬ active a) ∧
      (editPrefix visit seed xs).value.1 = front.map changeValue ++ rest ∧
      (editPrefix visit seed xs).cost = front.length + (if rest.isEmpty then 0 else 1) := by
  classical
  induction xs generalizing seed with
  | nil => exact ⟨[], [], by simp⟩
  | cons a xs ih =>
    by_cases ha : active a
    · obtain ⟨flag, value⟩ := go seed a ha
      obtain ⟨front, rest, he, hfront, hrest, hval, hcost⟩ := ih (visit seed a).2.1
      refine ⟨a :: front, rest, by simp [he], ?_, hrest, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hfront b hb
      · simp [cons, flag, value, hval]
      · simp [cons, flag, hcost, Nat.add_comm, Nat.add_left_comm]
    · obtain ⟨flag, value⟩ := stop seed a ha
      exact ⟨[], a :: xs, by simp, by simp, by simpa using ha,
        by simp [cons, flag, value], by simp [cons, flag]⟩

/-- For a Boolean predicate the boundary is the ordinary take/drop split. -/
theorem boundary_bool (visit : S → A → A × S × Bool) (active : A → Bool)
    (changeValue : A → A)
    (go : ∀ s a, active a → (visit s a).2.2 = true ∧ (visit s a).1 = changeValue a)
    (stop : ∀ s a, ¬ active a → (visit s a).2.2 = false ∧ (visit s a).1 = a)
    (seed : S) (xs : List A) :
    (editPrefix visit seed xs).value.1 =
        (xs.takeWhile active).map changeValue ++ xs.dropWhile active ∧
      (editPrefix visit seed xs).cost = (xs.takeWhile active).length +
        (if (xs.dropWhile active).isEmpty then 0 else 1) := by
  induction xs generalizing seed with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : active a
    · obtain ⟨flag, value⟩ := go seed a ha
      obtain ⟨hval, hcost⟩ := ih (visit seed a).2.1
      simp [cons, ha, flag, value, hval, hcost, Nat.add_comm, Nat.add_left_comm]
    · obtain ⟨flag, value⟩ := stop seed a ha
      simp [cons, ha, flag, value]

end Engine.editPrefix
