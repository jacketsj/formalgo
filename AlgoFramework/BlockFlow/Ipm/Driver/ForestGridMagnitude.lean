import BlockFlow.Ipm.Driver.ForestGrid

/-!
# L6: exact grid-repair accumulator sizes

The integer inflow at a vertex is bounded by the sum of absolute
edge numerators. Hence any sum of residual-demand numerators
over a set of vertices has magnitude at most n(D+mC), if C bounds
the edge numerators and D the demand numerators. This includes
every subtree accumulator of a postorder tree repair.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen.ForestRouting Finset

variable {n m : ℕ}

/-- Bound a vertex inflow by the number of edges times a uniform
edge magnitude bound. -/
-- Sketch: Each edge contributes at most its absolute value, including
-- loops which cancel.
theorem abs_inflow_bound (G : Digraph n m) (f : Fin m → ℝ) (v : Fin n)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ e, |f e| ≤ C) :
    |G.inflow f v| ≤ (m : ℝ) * C := by
  unfold Digraph.inflow
  calc
    _ ≤ ∑ e, |(if G.head e = v then f e else 0) -
        (if G.tail e = v then f e else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Fin m, C := by
      apply sum_le_sum
      intro e _
      by_cases hh : G.head e = v <;> by_cases ht : G.tail e = v <;>
        simp [hh, ht, hf e, hC]
    _ = _ := by simp

/-- Every partial sum of the integer residual demands fits the same
polynomial bound, independent of the forest or traversal order. -/
-- Sketch: The residual numerator at each vertex has magnitude ≤D+mC.
-- Sum the absolute values over at most n vertices.
theorem forestResidualSum_bound (G : Digraph n m) (M : Fin m → ℤ) (D : Fin n → ℤ)
    {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hM : ∀ e, |(M e : ℝ)| ≤ C) (hD : ∀ v, |(D v : ℝ)| ≤ H)
    (S : Finset (Fin n)) :
    |((∑ v ∈ S, (D v - G.inflow M v) : ℤ) : ℝ)| ≤ (n : ℝ) * (H + (m : ℝ) * C) := by
  have hin (v : Fin n) : |((G.inflow M v : ℤ) : ℝ)| ≤ (m : ℝ) * C := by
    have heq := inflow_grid G M 1 v
    simp only [div_one] at heq
    rw [← heq]
    exact abs_inflow_bound G _ v hC hM
  push_cast
  calc
    _ ≤ ∑ v ∈ S, |(D v : ℝ) - ((G.inflow M v : ℤ) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ S, (H + (m : ℝ) * C) := by
      apply sum_le_sum
      intro v _
      exact (abs_sub _ _).trans (add_le_add (hD v) (hin v))
    _ ≤ ∑ _v : Fin n, (H + (m : ℝ) * C) := by
      apply sum_le_univ_sum_of_nonneg
      intro _
      positivity
    _ = _ := by simp; ring

/-- The intermediate repaired numerator has magnitude at most
one blend numerator plus one full residual subtree sum. -/
-- Sketch: On forest edges use repairNumerator and forestResidualSum_bound;
-- on other edges it equals the original blend numerator.
theorem repairNumerator_bound (G : Digraph n m) (F : Finset (Fin m))
    (M : Fin m → ℤ) (D : Fin n → ℤ)
    {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hM : ∀ e, |(M e : ℝ)| ≤ C) (hD : ∀ v, |(D v : ℝ)| ≤ H)
    (e : Fin m) :
    |(repairNumerator G F M D e : ℝ)| ≤ C + (n : ℝ) * (H + (m : ℝ) * C) := by
  by_cases he : e ∈ F
  · rw [repairNumerator, if_pos he, Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add (hM e)
      (forestResidualSum_bound G M D hC hH hM hD (fundamentalCut G F e)))
  · rw [repairNumerator, if_neg he]
    exact (hM e).trans (le_add_of_nonneg_right (by positivity))

end BlockFlow.Ipm.Driver
