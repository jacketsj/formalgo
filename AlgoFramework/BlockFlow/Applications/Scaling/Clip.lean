import Mathlib

/-! # Truncating high powers at a trial scale

Section 7 replaces t^p above 1 by its tangent line. The total is a
lower bound, and any total below 1 uses only the original powers.
-/
namespace BlockFlow.Applications.Scaling

variable {ι : Type*} [Fintype ι] {p : ℕ} {r t : ℝ}

noncomputable def clipped (p : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 1 then t ^ p else 1 + p * (t - 1)

noncomputable def energy (p : ℕ) (x : ι → ℝ) : ℝ := ∑ i, x i ^ p

noncomputable def trial (p : ℕ) (r : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, clipped p (x i / r)

theorem clipped_nonneg (p : ℕ) (ht : 0 ≤ t) : 0 ≤ clipped p t := by
  unfold clipped
  split
  · positivity
  · exact add_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))

-- Sketch: Bernoulli's inequality bounds the tangent by the power.
theorem clipped_le (p : ℕ) (ht : 0 ≤ t) : clipped p t ≤ t ^ p := by
  unfold clipped
  split
  · exact le_rfl
  · exact one_add_mul_sub_le_pow (le_trans (by norm_num) ht) p

-- Sketch: On the first branch t^p ≤ 1 and on the second the slope is p.
theorem growth (p : ℕ) (ht : 0 ≤ t) : clipped p t ≤ 1 + p * t := by
  unfold clipped
  split
  · rename_i h
    exact (pow_le_one₀ ht h).trans (le_add_of_nonneg_right (by positivity))
  · linarith [(Nat.cast_nonneg p : 0 ≤ (p : ℝ))]

-- Sketch: Compare each summand with the corresponding scaled power.
theorem trial_le (p : ℕ) (hr : 0 < r) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    trial p r x ≤ energy p x / r ^ p := by
  unfold trial energy
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← div_pow]
  exact clipped_le p (div_nonneg (hx i) hr.le)

-- Sketch: Every term is bounded by the sum. A term above the join
-- would contribute at least one by itself.
theorem accepted_exact (hr : 0 < r) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (ha : trial p r x < 1) : trial p r x = energy p x / r ^ p := by
  unfold trial energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : clipped p (x i / r) < 1 := lt_of_le_of_lt (Finset.single_le_sum
    (f := fun j => clipped p (x j / r))
    (fun j _ => clipped_nonneg p (div_nonneg (hx j) hr.le)) hi) ha
  rw [← div_pow]
  unfold clipped at *
  split
  · rfl
  · rename_i hn
    rw [if_neg hn] at h
    linarith [mul_nonneg (Nat.cast_nonneg p : 0 ≤ (p : ℝ))
      (sub_nonneg.mpr (le_of_not_ge hn))]

end BlockFlow.Applications.Scaling
