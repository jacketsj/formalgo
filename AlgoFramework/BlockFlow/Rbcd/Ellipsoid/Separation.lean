import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-! # Separation with an explicit retained ball (paper §5.2)

A failed gradient-norm test forces a positive distance from a
stationary minimizer. Strong convexity gives an objective gap at
the tested point. The local objective upper estimate and the
tangent inequality then put an explicit smaller ball entirely on
the retained side of the gradient cut.
-/
namespace BlockFlow.Rbcd.Ellipsoid

open scoped RealInnerProductSpace
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The minimum separation distance forced by the failed test,
including the case of a point outside the local smoothness ball. -/
noncomputable def separationDistance (ρ K tol : ℝ) : ℝ := min ρ (tol / K)

/-- A radius that fits the smoothness ball and makes the local
objective variation at most half the strong-convexity gap. -/
noncomputable def retainedRadius (ρ K tol μ A : ℝ) : ℝ :=
  min ρ (μ * separationDistance ρ K tol ^ 2 / (8 * A))

-- Sketch: In the local ball the vanishing gradient at u and its
-- Lipschitz estimate force ‖x-u‖ ≥ tol/K. Outside it, the distance
-- is already larger than ρ.
omit [InnerProductSpace ℝ E] in
theorem distance_of_failed_test (g : E → E) (u x : E) {ρ K tol : ℝ}
    (hK : 0 < K) (hzero : g u = 0)
    (hlip : ∀ y ∈ closedBall u ρ, ‖g y - g u‖ ≤ K * ‖y - u‖)
    (htest : tol < ‖g x‖) : separationDistance ρ K tol ≤ ‖x - u‖ := by
  by_cases hx : x ∈ closedBall u ρ
  · have h := hlip x hx
    rw [hzero, sub_zero] at h
    exact (min_le_right _ _).trans ((div_le_iff₀ hK).mpr (by linarith))
  · have h : ρ < ‖x - u‖ := by simpa [mem_closedBall, dist_eq_norm] using hx
    exact (min_le_left _ _).trans h.le

-- Sketch: The midpoint is feasible. Strong convexity bounds its
-- objective by the average minus μ‖x-u‖²/8, and minimality makes
-- that objective at least f(u). This suffices for μ‖x-u‖²/4.
theorem minimizer_gap {D : Set E} {f : E → ℝ} {μ : ℝ}
    (hsc : StrongConvexOn D μ f) {u x : E} (hu : u ∈ D) (hx : x ∈ D)
    (hmin : ∀ z ∈ D, f u ≤ f z) : μ / 4 * ‖x - u‖ ^ 2 ≤ f x - f u := by
  unfold StrongConvexOn UniformConvexOn at hsc
  obtain ⟨hconv, hsc⟩ := hsc
  have hm := hconv hx hu (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have h := hsc hx hu (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hl := hmin _ hm
  change f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • u) ≤
    (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f u -
      (1 / 2 : ℝ) * (1 / 2 : ℝ) * (μ / 2 * ‖x - u‖ ^ 2) at h
  simp only [smul_eq_mul] at h
  linarith only [h, hl]

-- Sketch: Both choices in the minimum are positive.
theorem retainedRadius_pos {ρ K tol μ A : ℝ} (hρ : 0 < ρ) (hK : 0 < K)
    (htol : 0 < tol) (hμ : 0 < μ) (hA : 0 < A) :
    0 < retainedRadius ρ K tol μ A := by
  have hδ : 0 < separationDistance ρ K tol := lt_min hρ (div_pos htol hK)
  unfold retainedRadius
  exact lt_min hρ (by positivity)

/-- The entire specified ball around the minimizer survives every
gradient cut at a tested feasible point whose gradient exceeds tol.
The radius uses only the input bounds, independently of that point. -/
-- Sketch: Lower-bound the distance and then the objective gap.
-- The retained radius makes the local objective variation smaller
-- than that gap, so the tangent inequality gives the desired cut.
theorem gradient_cut_contains {D : Set E} {f : E → ℝ} (g : E → E) {u x : E}
    {ρ K tol μ A : ℝ} (hρ : 0 < ρ) (hK : 0 < K) (htol : 0 < tol)
    (hμ : 0 < μ) (hA : 0 < A) (hsc : StrongConvexOn D μ f)
    (hu : u ∈ D) (hx : x ∈ D) (hmin : ∀ z ∈ D, f u ≤ f z)
    (hzero : g u = 0) (hball : closedBall u ρ ⊆ D)
    (hlip : ∀ y ∈ closedBall u ρ, ‖g y - g u‖ ≤ K * ‖y - u‖)
    (hupper : ∀ y ∈ closedBall u ρ, f y - f u ≤ A * ‖y - u‖)
    (htangent : ∀ y ∈ D, f x + ⟪g x, y - x⟫ ≤ f y)
    (htest : tol < ‖g x‖) :
    closedBall u (retainedRadius ρ K tol μ A) ⊆ {z | ⟪g x, z - x⟫ ≤ 0} := by
  let δ := separationDistance ρ K tol
  let r := retainedRadius ρ K tol μ A
  have hδ0 : 0 ≤ δ := (lt_min hρ (div_pos htol hK)).le
  have hδ : δ ≤ ‖x - u‖ := distance_of_failed_test g u x hK hzero hlip htest
  have hgap : μ / 4 * δ ^ 2 ≤ f x - f u :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 hδ 2) (by positivity)).trans
      (minimizer_gap hsc hu hx hmin)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hr : r ≤ μ * δ ^ 2 / (8 * A) := min_le_right _ _
  intro z hz
  have hzdist : ‖z - u‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hzρ : z ∈ closedBall u ρ := by
    rw [mem_closedBall, dist_eq_norm]
    exact hzdist.trans hrρ
  have hvar := hupper z hzρ
  have hd : r * (8 * A) ≤ μ * δ ^ 2 := (le_div_iff₀ (by positivity : 0 < 8 * A)).mp hr
  have he := mul_le_mul_of_nonneg_left hzdist hA.le
  have ht := htangent z (hball hzρ)
  change ⟪g x, z - x⟫ ≤ 0
  linarith only [hgap, hvar, hd, he, ht, mul_nonneg hμ.le (sq_nonneg δ)]

-- Sketch: If all positive scales and their reciprocals fit an
-- envelope H, the separation distance is at least H⁻², and the
-- retained radius is at least (8H⁶)⁻¹.
theorem retainedRadius_inverse_poly {ρ K tol μ A H : ℝ} (hH : 1 ≤ H)
    (hK : 0 < K) (hA : 0 < A) (hρ : 1 / H ≤ ρ) (htol : 1 / H ≤ tol)
    (hμ : 1 / H ≤ μ) (hK' : K ≤ H) (hA' : A ≤ H) :
    1 / (8 * H ^ 6) ≤ retainedRadius ρ K tol μ A := by
  have hH0 : 0 < H := by linarith
  have hH2 : H ≤ H ^ 2 := by simpa using pow_le_pow_right₀ hH (show 1 ≤ 2 by decide)
  have hH6 : H ≤ H ^ 6 := by simpa using pow_le_pow_right₀ hH (show 1 ≤ 6 by decide)
  have hρ' : 1 / H ^ 2 ≤ ρ :=
    (div_le_div_of_nonneg_left (by norm_num) hH0 hH2).trans hρ
  have htol' : 1 / H ^ 2 ≤ tol / K := by
    calc
      _ = (1 / H) / H := by field_simp
      _ ≤ (1 / H) / K := div_le_div_of_nonneg_left (by positivity) hK hK'
      _ ≤ _ := div_le_div_of_nonneg_right htol hK.le
  have hδ : 1 / H ^ 2 ≤ separationDistance ρ K tol := le_min hρ' htol'
  have hμ0 : 0 ≤ μ := (by positivity : 0 ≤ 1 / H).trans hμ
  unfold retainedRadius
  apply le_min
  · exact (div_le_div_of_nonneg_left (by norm_num) hH0 (by linarith)).trans hρ
  · calc
      _ = ((1 / H) * (1 / H ^ 2) ^ 2) / (8 * H) := by field_simp
      _ ≤ (μ * separationDistance ρ K tol ^ 2) / (8 * H) :=
        div_le_div_of_nonneg_right (mul_le_mul hμ (pow_le_pow_left₀ (by positivity) hδ 2)
          (by positivity) hμ0) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

-- Sketch: Every point in the starting ball has inner product with
-- the outward normal at most its norm times R, while the tested
-- point has inner product equal to its squared distance.
theorem outside_ball_cut {c x : E} {R : ℝ} (hx : R ≤ ‖x - c‖) :
    closedBall c R ⊆ {z | ⟪x - c, z - x⟫ ≤ 0} := by
  intro z hz
  have hz' : ‖z - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hc := real_inner_le_norm (x - c) (z - c)
  have hmul := mul_le_mul_of_nonneg_left (hz'.trans hx) (norm_nonneg (x - c))
  change ⟪x - c, z - x⟫ ≤ 0
  rw [show z - x = (z - c) - (x - c) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith [hc, hmul]

-- Sketch: The margin of a linear domain constraint at u covers
-- the worst decrease over its radius-r ball. A violated constraint
-- at x therefore puts the whole ball on the inward cut side.
theorem domain_ball_cut (a : E) {u x : E} {b r : ℝ}
    (hmargin : b + ‖a‖ * r ≤ ⟪a, u⟫) (hx : ⟪a, x⟫ ≤ b) :
    closedBall u r ⊆ {z | ⟪-a, z - x⟫ ≤ 0} := by
  intro z hz
  have hz' : ‖u - z‖ ≤ r := by
    rw [norm_sub_rev]
    simpa [mem_closedBall, dist_eq_norm] using hz
  have hc := real_inner_le_norm a (u - z)
  rw [inner_sub_right] at hc
  have hm := mul_le_mul_of_nonneg_left hz' (norm_nonneg a)
  change ⟪-a, z - x⟫ ≤ 0
  rw [inner_neg_left, inner_sub_right]
  linarith

end BlockFlow.Rbcd.Ellipsoid
