import Engine.NaturalMassTreeUpdate

/-!
# Raw heap word growth under a point replacement

The update path is capped by the previous root total plus the
new weight. Even on malformed heaps, a point replacement increases
the bound on every stored word by at most the new leaf weight.
This statement requires neither a valid tree nor distinct path
addresses.
-/

namespace Engine.NaturalMassTree

theorem read_word_le {t : List Nat} {C : Nat} (h : ∀ v∈t, v ≤ C) (i : Nat) :
    read t i ≤ C := by
  unfold read
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i<t.length
  · rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega : t.length ≤ i)]
    exact Nat.zero_le _

private theorem fold_bounded (is : List Nat) (t : List Nat) (old new cap C : Nat)
    (hc : cap ≤ C) (ht : ∀ v∈t, v ≤ C) :
    ∀ v∈is.foldl (changeNode old new cap) t, v ≤ C := by
  induction is generalizing t with
  | nil => exact ht
  | cons i is ih =>
    rw [List.foldl_cons]
    apply ih
    intro v hv
    unfold changeNode at hv
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hv
    rw [List.getElem_set] at he
    split at he
    · rw [← he]
      exact (min_le_right _ _).trans hc
    · exact ht _ (he ▸ List.getElem_mem _)

theorem replace_word_le (x : ReplaceInput) {C : Nat}
    (ht : ∀ v∈x.2.2.1, v ≤ C) :
    ∀ v∈replace x, v ≤ C+x.2.2.2.2 := by
  unfold replace
  rw [refresh_fold]
  exact fold_bounded _ _ _ _ _
    (C+x.2.2.2.2) (Nat.add_le_add_right (read_word_le ht 1) _)
    (fun v hv => (ht v hv).trans (Nat.le_add_right _ _))

end Engine.NaturalMassTree
