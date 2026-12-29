import BlockFlow.Approx.Fair.Residual

/-!
# Uncrossing residual cuts

Li and Li, *A Simple and Fast Algorithm for Fair Cuts*, §2. Directed residual
capacity is submodular. When the residual primitive finds a cut of capacity
at most half that of the current cut, either the intersection or union has
capacity at most three quarters. Both still separate the terminals.
-/

namespace BlockFlow.Approx.Fair

open Finset

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: Check the submodular inequality for each directed edge separately,
-- according to which of the two cuts contain its endpoints. The only positive
-- discrepancy in the inequality is a sum of nonnegative residual arm capacities.
theorem residual_submodular {u : Box m} {c : Fin m → ℝ} (hu : u.Valid c)
    (S X : Finset (Fin n)) : residual G u (S ∩ X) + residual G u (S ∪ X) ≤
      residual G u S + residual G u X := by
  unfold residual
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have hf := hu.fwd e
  have hb := hu.back e
  by_cases htS : G.tail e ∈ S <;> by_cases htX : G.tail e ∈ X <;>
    by_cases hhS : G.head e ∈ S <;> by_cases hhX : G.head e ∈ X <;>
    simp [htS, htX, hhS, hhX] <;> linarith

/-- Select the smaller of the two uncrossed residual cuts. -/
noncomputable def uncross (u : Box m) (S X : Finset (Fin n)) : Finset (Fin n) :=
  if residual G u (S ∩ X) ≤ residual G u (S ∪ X) then S ∩ X else S ∪ X

-- Sketch: The conditional chooses exactly one of the two sets.
theorem uncross_choice (u : Box m) (S X : Finset (Fin n)) :
    uncross G u S X = S ∩ X ∨ uncross G u S X = S ∪ X := by
  unfold uncross
  split_ifs <;> simp

-- Sketch: Intersection and union of two s–t cuts both contain s and omit t.
theorem uncross_separates (u : Box m) {S X : Finset (Fin n)} {s t : Fin n}
    (hsS : s ∈ S) (htS : t ∉ S) (hsX : s ∈ X) (htX : t ∉ X) :
    s ∈ uncross G u S X ∧ t ∉ uncross G u S X := by
  rcases uncross_choice G u S X with h | h <;> rw [h] <;> simp [hsS, htS, hsX, htX]

-- Sketch: The total capacity of the two candidates is at most R+R/2 by
-- submodularity. Their cheaper member has at most half the total.
theorem residual_uncross_le {u : Box m} {c : Fin m → ℝ} (hu : u.Valid c)
    {S X : Finset (Fin n)} (hX : residual G u X ≤ residual G u S / 2) :
    residual G u (uncross G u S X) ≤ 3 / 4 * residual G u S := by
  have hsub := residual_submodular G hu S X
  unfold uncross
  split_ifs with h <;> linarith

end BlockFlow.Approx.Fair
