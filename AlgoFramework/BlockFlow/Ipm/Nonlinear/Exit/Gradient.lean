import BlockFlow.Gen.Curvature

/-! # Relative perturbations of marginal costs

The Bregman estimate in Lemma 3.2 implies a linear modulus in relative
coordinates. This avoids introducing an unspecified Lipschitz constant.
-/
namespace BlockFlow.Ipm.Nonlinear.Exit

open Gen.Curvature Finset

-- Sketch: Absorb the linear term, square the remaining inequality
-- and cancel S only in the strictly positive case.
private theorem absorb {S D L η C : ℝ} (hD : D ≤ η * S) (hL : 1 ≤ L)
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hsmall : 24 * L * η ≤ 1)
    (h : S ≤ 12 * L * (Real.sqrt (C * D) + D)) (hd : 0 ≤ D) :
    S ≤ 576 * L ^ 2 * η * C := by
  have hl : 0 ≤ L := by linarith
  by_cases hs : 0 < S
  · have hs' : S ≤ 24 * L * Real.sqrt (C * D) := by
      linarith only [h, mul_le_mul_of_nonneg_left hD hl,
        mul_le_mul_of_nonneg_right hsmall hs.le]
    have hsq := pow_le_pow_left₀ hs.le hs' 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hC hd)] at hsq
    apply le_of_mul_le_mul_right _ hs
    linarith only [hsq, mul_le_mul_of_nonneg_left hD
      (show 0 ≤ L ^ 2 * C by positivity)]
  · exact (le_of_not_gt hs).trans (by positivity)

-- Sketch: Add the reverse Bregman divergence. Pair each displacement
-- with the corresponding gradient change to bound D by η times the norm.
theorem relative_gradient {J : ℕ} {C : (Fin J → ℝ) → ℝ} {L η : ℝ}
    (hc : CurvatureBound L C) {x z : Fin J → ℝ}
    (hx : x ∈ posOrthant) (hz : z ∈ posOrthant)
    (hη : 0 ≤ η) (hsmall : 24 * L * η ≤ 1) (hclose : ∀ j, |z j - x j| ≤ η * x j) :
    ∑ j, |x j * (costGrad C z j - costGrad C x j)| ≤ 576 * L ^ 2 * η * C x := by
  let g := costGrad C
  have hd : bregman C x z ≤ η * ∑ j, |x j * (g x j - g z j)| := by
    apply (le_add_of_nonneg_right (bregman_nonneg hc z x hz hx)).trans
    have he : bregman C x z + bregman C z x =
        ∑ j, (z j - x j) * (g z j - g x j) := by
      unfold bregman g
      rw [show C x - C z - (∑ j, costGrad C z j * (x j - z j)) +
        (C z - C x - ∑ j, costGrad C x j * (z j - x j)) =
        -(∑ j, costGrad C z j * (x j - z j)) - ∑ j, costGrad C x j * (z j - x j) by ring,
        ← sum_neg_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [he, mul_sum]
    refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (hx j), abs_sub_comm (g z j), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hclose j) (abs_nonneg _)
  have hh := absorb hd hc.1 (hc.2.2.1 x hx) hη hsmall (l1_grad_diff_bound hc x z hx hz)
    (bregman_nonneg hc x z hx hz)
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) hh
  rw [abs_mul, abs_mul, abs_sub_comm]

end BlockFlow.Ipm.Nonlinear.Exit
