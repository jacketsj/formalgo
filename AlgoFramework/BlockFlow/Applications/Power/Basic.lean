import BlockFlow.Core.Problem

/-! # Nonnegative weighted power costs

A finite nonnegative linear combination of group loads is raised
to a natural power. Its regularity is global, and its convexity
and nonnegativity hold on the closed nonnegative orthant, including
the constant power-zero case.
-/
namespace BlockFlow.Applications.Power

open scoped BigOperators

variable {J : ℕ}

/-- The power of the weighted load of a block. -/
noncomputable def cost (w : Fin J → ℝ) (p : ℕ) (x : Fin J → ℝ) : ℝ :=
  (∑ j, w j * x j) ^ p

-- Sketch: Each summand is a product of two nonnegative scalars.
theorem weighted_nonneg (w x : Fin J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ ∑ j, w j * x j :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hw j) (hx j))

theorem nonneg (w : Fin J → ℝ) (p : ℕ) (hw : ∀ j, 0 ≤ w j)
    {x : Fin J → ℝ} (hx : x ∈ Nonneg J) : 0 ≤ cost w p x :=
  pow_nonneg (weighted_nonneg w x hw hx) p

-- Sketch: Linearity holds coordinatewise before taking the power.
theorem weighted_combo (w x y : Fin J → ℝ) (a b : ℝ) :
    (∑ j, w j * (a • x + b • y) j) =
      a * (∑ j, w j * x j) + b * (∑ j, w j * y j) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem orthant_convex (J : ℕ) : Convex ℝ (Nonneg J) := by
  intro x hx y hy a b ha hb hab j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

-- Sketch: The weighted sum is affine, takes nonnegative values on
-- the orthant, and every natural power is convex on the scalar
-- nonnegative half-line.
theorem convex (w : Fin J → ℝ) (p : ℕ) (hw : ∀ j, 0 ≤ w j) :
    ConvexOn ℝ (Nonneg J) (cost w p) := by
  refine ⟨orthant_convex J, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' := weighted_nonneg w x hw hx
  have hy' := weighted_nonneg w y hw hy
  unfold cost
  rw [weighted_combo]
  have hc := (convexOn_pow (𝕜 := ℝ) p).2 hx' hy' ha hb hab
  simpa only [smul_eq_mul] using hc

-- Sketch: Finite sums of continuous coordinate projections and
-- multiplication by fixed scalars are continuous; so are powers.
theorem continuous_cost (w : Fin J → ℝ) (p : ℕ) : Continuous (cost w p) := by
  unfold cost
  fun_prop

-- Sketch: The same operations are smooth on the entire space.
theorem contDiff_cost (w : Fin J → ℝ) (p : ℕ) : ContDiff ℝ 2 (cost w p) := by
  unfold cost
  fun_prop

end BlockFlow.Applications.Power
