import Engine.FinitePairing

/-! Finite sums over disjoint lists and changes of coordinate values. -/

namespace Engine.Grouped

open scoped BigOperators

variable {A I : Type*}

/-- The sum over a list of lists can be taken over their concatenation. -/
theorem sum_flatMap (xs : List A) (uses : A → List I) (price : I → Nat) :
    (xs.map (fun a => ((uses a).map price).sum)).sum =
      ((xs.flatMap uses).map price).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, ih]

/-- A duplicate-free list of finite coordinates accounts for at most the
sum of the entire family. -/
theorem sum_le_total [Fintype I] (is : List I) (price : I → Nat)
    (h : is.Nodup) :
    (is.map price).sum ≤ ∑ i, price i := by
  classical
  rw [← List.sum_toFinset price h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Local scaled bounds on disjoint lists give the corresponding global
bound. The concatenation being duplicate-free suffices. -/
theorem disjoint_charge [Fintype I] (xs : List A)
    (uses : A → List I) (weight : A → Nat) (price : I → Nat) (b c : Nat)
    (hdisjoint : (xs.flatMap uses).Nodup)
    (hbound : ∀ a ∈ xs, b * weight a ≤ c * ((uses a).map price).sum) :
    b * (xs.map weight).sum ≤ c * ∑ i, price i := by
  have hs := List.sum_le_sum hbound
  rw [List.sum_map_mul_left, List.sum_map_mul_left, sum_flatMap] at hs
  exact hs.trans (Nat.mul_le_mul_left c (sum_le_total _ _ hdisjoint))

section Updates

variable [DecidableEq I]

/-- Replacing a coordinate outside a list leaves its sum unchanged. -/
theorem sum_update_of_notMem (is : List I) (price : I → Nat) (i : I) (v : Nat)
    (hi : i ∉ is) :
    (is.map (Function.update price i v)).sum = (is.map price).sum := by
  congr 1
  apply List.map_congr_left
  intro j hj
  have hne : j ≠ i := fun h => hi (h ▸ hj)
  exact Function.update_of_ne hne v price

/-- Replacing one included coordinate changes just its contribution.
The balanced equality also applies when the new value is smaller. -/
theorem sum_update_of_mem (is : List I) (price : I → Nat) (i : I) (v : Nat)
    (hn : is.Nodup) (hi : i ∈ is) :
    (is.map (Function.update price i v)).sum + price i = (is.map price).sum + v := by
  rw [← List.sum_toFinset _ hn, ← List.sum_toFinset _ hn]
  have hm : i ∈ is.toFinset := List.mem_toFinset.mpr hi
  rw [Finset.sum_update_of_mem hm]
  have hs := Finset.sum_erase_add is.toFinset price hm
  simpa [Finset.sdiff_singleton_eq_erase, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    congrArg (fun n : Nat => n + v) hs

/-- A coordinate replacement affects the sum according to membership. -/
theorem sum_update (is : List I) (price : I → Nat) (i : I) (v : Nat)
    (hn : is.Nodup) :
    (is.map (Function.update price i v)).sum + (if i ∈ is then price i else 0) =
      (is.map price).sum + (if i ∈ is then v else 0) := by
  by_cases hi : i ∈ is
  · simpa [hi] using sum_update_of_mem is price i v hn hi
  · simp [hi, sum_update_of_notMem is price i v hi]

/-- Increasing one coordinate contributes the increment precisely when it
belongs to the list. -/
theorem sum_update_add (is : List I) (price : I → Nat) (i : I) (d : Nat)
    (hn : is.Nodup) :
    (is.map (Function.update price i (price i + d))).sum =
      (is.map price).sum + if i ∈ is then d else 0 := by
  by_cases hi : i ∈ is
  · have h := sum_update_of_mem is price i (price i + d) hn hi
    simp only [if_pos hi]
    omega
  · rw [sum_update_of_notMem is price i _ hi, if_neg hi, Nat.add_zero]

/-- Replacing each listed coordinate with its specified value. -/
def updateMany (coordinates : List I) (price values : I → Nat) : I → Nat :=
  coordinates.foldr (fun i f => Function.update f i (values i)) price

theorem updateMany_apply (coordinates : List I) (price values : I → Nat) (i : I) :
    updateMany coordinates price values i = if i ∈ coordinates then values i else price i := by
  induction coordinates with
  | nil => simp [updateMany]
  | cons j js ih =>
    change Function.update (updateMany js price values) j (values j) i = _
    by_cases h : i = j
    · subst j
      simp
    · simp [ih, h]

/-- Replacing every coordinate in a list changes exactly the terms lying
in its intersection with the summation list. -/
theorem sum_updateMany (is coordinates : List I) (price values : I → Nat) :
    (is.map (updateMany coordinates price values)).sum +
      (is.map (fun i => if i ∈ coordinates then price i else 0)).sum =
    (is.map price).sum +
      (is.map (fun i => if i ∈ coordinates then values i else 0)).sum := by
  rw [← List.sum_map_add, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : i ∈ coordinates <;> simp [updateMany_apply, hi, Nat.add_comm]

/-- For coordinate increases, the total added contribution has no
subtraction. -/
theorem sum_updateMany_add (is coordinates : List I) (price delta : I → Nat) :
    (is.map (updateMany coordinates price (fun i => price i + delta i))).sum =
      (is.map price).sum + (is.map (fun i => if i ∈ coordinates then delta i else 0)).sum := by
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : i ∈ coordinates <;> simp [updateMany_apply, hi]

/-- An increase on any common coordinate gives at least that much
increase in the sum. -/
theorem sum_updateMany_add_ge (is coordinates : List I) (price delta : I → Nat)
    (i : I) (hi : i ∈ is) (hc : i ∈ coordinates) :
    (is.map price).sum + delta i ≤
      (is.map (updateMany coordinates price (fun j => price j + delta j))).sum := by
  rw [sum_updateMany_add]
  apply Nat.add_le_add_left
  have hm : delta i ∈ (is.map (fun j => if j ∈ coordinates then delta j else 0)) :=
    List.mem_map.mpr ⟨i, hi, by simp [hc]⟩
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm

/-- The total cannot decrease when every replaced coordinate increases. -/
theorem sum_updateMany_add_mono (is coordinates : List I) (price delta : I → Nat) :
    (is.map price).sum ≤
      (is.map (updateMany coordinates price (fun j => price j + delta j))).sum := by
  rw [sum_updateMany_add]
  exact Nat.le_add_right _ _

/-- When none of the replaced coordinate values decrease, neither does
the sum. -/
theorem sum_updateMany_mono (is coordinates : List I) (price values : I → Nat)
    (h : ∀ i ∈ coordinates, price i ≤ values i) :
    (is.map price).sum ≤ (is.map (updateMany coordinates price values)).sum := by
  apply List.sum_le_sum
  intro i _
  by_cases hi : i ∈ coordinates
  · simpa [updateMany_apply, hi] using h i hi
  · simp [updateMany_apply, hi]

/-- A common coordinate with an increase of at least the given amount
forces at least that much increase in the sum, provided the other
coordinate values do not decrease. -/
theorem sum_updateMany_ge_of_mem (is coordinates : List I) (price values : I → Nat)
    (h : ∀ j ∈ coordinates, price j ≤ values j)
    (i : I) (hi : i ∈ is) (hc : i ∈ coordinates) (d : Nat)
    (hd : price i + d ≤ values i) :
    (is.map price).sum + d ≤ (is.map (updateMany coordinates price values)).sum := by
  let delta : I → Nat := fun j => values j - price j
  have hd' : d ≤ delta i := by
    dsimp [delta]
    omega
  have heq : updateMany coordinates price (fun j => price j + delta j) =
      updateMany coordinates price values := by
    funext j
    by_cases hj : j ∈ coordinates
    · have hj' := h j hj
      simp only [updateMany_apply, if_pos hj, delta]
      omega
    · simp [updateMany_apply, hj]
  have hge := sum_updateMany_add_ge is coordinates price delta i hi hc
  rw [heq] at hge
  exact (Nat.add_le_add_left hd' _).trans hge

/-- A single-coordinate replacement in the full finite family changes
just that coordinate's contribution. -/
theorem total_update [Fintype I] (price : I → Nat) (i : I) (v : Nat) :
    (∑ j, Function.update price i v j) + price i = (∑ j, price j) + v := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  have hs := Finset.sum_erase_add Finset.univ price (Finset.mem_univ i)
  rw [Finset.sdiff_singleton_eq_erase]
  omega

/-- A single-coordinate increase in the full finite family has exactly
the stated effect. -/
theorem total_update_add [Fintype I] (price : I → Nat) (i : I) (d : Nat) :
    (∑ j, Function.update price i (price i + d) j) = (∑ j, price j) + d := by
  have h := total_update price i (price i + d)
  omega

/-- The total of the increases is the sum of the increments at the
selected coordinates. -/
theorem total_updateMany_add [Fintype I] (coordinates : List I) (price delta : I → Nat) :
    (∑ j, updateMany coordinates price (fun i => price i + delta i) j) =
      (∑ j, price j) + ∑ j ∈ coordinates.toFinset, delta j := by
  have hfilter : coordinates.toFinset = Finset.univ.filter (fun j => j ∈ coordinates) := by
    ext j
    simp
  rw [hfilter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ coordinates <;> simp [updateMany_apply, hj]

/-- Arbitrary replacements in a finite family change exactly the
contribution from the chosen coordinates. -/
theorem total_updateMany [Fintype I] (coordinates : List I) (price values : I → Nat) :
    (∑ j, updateMany coordinates price values j) + (∑ j ∈ coordinates.toFinset, price j) =
      (∑ j, price j) + (∑ j ∈ coordinates.toFinset, values j) := by
  have hfilter : coordinates.toFinset = Finset.univ.filter (fun j => j ∈ coordinates) := by
    ext j
    simp
  rw [hfilter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ coordinates <;> simp [updateMany_apply, hj, Nat.add_comm]

/-- Increasing two different coordinates accumulates the independent
increments for whichever of the two belong to the list. -/
theorem sum_update_pair_add (is : List I) (price : I → Nat) (i j : I) (di dj : Nat)
    (hn : is.Nodup) (hij : i ≠ j) :
    (is.map (Function.update (Function.update price i (price i + di)) j (price j + dj))).sum =
      (is.map price).sum + (if i ∈ is then di else 0) + (if j ∈ is then dj else 0) := by
  have hj := Function.update_of_ne (Ne.symm hij) (price i + di) price
  have h := sum_update_add is (Function.update price i (price i + di)) j dj hn
  rw [hj, sum_update_add is price i di hn] at h
  exact h

/-- Two different coordinate increases in the full finite family
contribute the sum of their increments. -/
theorem total_update_pair_add [Fintype I] (price : I → Nat) (i j : I) (di dj : Nat)
    (hij : i ≠ j) :
    (∑ k, Function.update (Function.update price i (price i + di)) j (price j + dj) k) =
      (∑ k, price k) + di + dj := by
  have hj := Function.update_of_ne (Ne.symm hij) (price i + di) price
  have h := total_update_add (Function.update price i (price i + di)) j dj
  rw [hj, total_update_add price i di] at h
  exact h

end Updates

end Engine.Grouped
