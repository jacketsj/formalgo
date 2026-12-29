import SdpBounds.Proofs.HerschAlgebra
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Differential conformality of the Hersch transformation

On the tangent space of the unit sphere the derivative is a positive scalar
times a reflection.  This is the direct differential calculation behind the
claim in Lemma 5.1 that the sphere homeomorphism is conformal.
-/

open scoped RealInnerProductSpace

namespace SdpBounds.Hersch

open Multigraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Derivative of the numerator in the sphere variable. -/
noncomputable def numerDerivative (a h : E) : E :=
  (1 - normSq a) • h + (2 * inner ℝ a h) • a

/-- The raw quotient-rule derivative of `transform a` in direction `h`. -/
noncomputable def rawTransformDerivative (a x h : E) : E :=
  (-(denom a x)⁻¹ * (2 * inner ℝ a h) * (denom a x)⁻¹) •
      numer a x +
    (denom a x)⁻¹ • numerDerivative a h

/-- The reflection form of the derivative along the unit sphere. -/
noncomputable def tangentTransformDerivative (a x h : E) : E :=
  ((1 - normSq a) / denom a x) •
    (h - (2 * inner ℝ a h / denom a x) • (x + a))

theorem hasDerivAt_transform_line
    {a x h : E} (ha : normSq a < 1) (hx : normSq x = 1) :
    HasDerivAt (fun t : ℝ => transform a (x + t • h))
      (rawTransformDerivative a x h) 0 := by
  let z : ℝ → E := fun t => x + t • h
  have hz : HasDerivAt z h 0 := by
    dsimp only [z]
    exact ((hasDerivAt_const (𝕜 := ℝ) (x := 0) x).add
      ((hasDerivAt_id (𝕜 := ℝ) 0).smul_const h)).congr_deriv (by simp)
  have hinner :
      HasDerivAt (fun t => inner ℝ a (z t)) (inner ℝ a h) 0 := by
    exact ((hasDerivAt_const (𝕜 := ℝ) (x := 0) a).inner ℝ hz).congr_deriv (by simp)
  have hden :
      HasDerivAt (fun t => denom a (z t))
        (2 * inner ℝ a h) 0 := by
    have h : HasDerivAt (fun t => (1 + normSq a) + 2 * inner ℝ a (z t))
        (0 + 2 * inner ℝ a h) 0 :=
      (hasDerivAt_const (𝕜 := ℝ) (x := 0) (1 + normSq a)).add (hinner.const_mul 2)
    have hfun : (fun t => denom a (z t)) =
        (fun t => (1 + normSq a) + 2 * inner ℝ a (z t)) := by
      funext t; unfold denom; ring
    rw [hfun]
    exact h.congr_deriv (by ring)
  have hscalar :
      HasDerivAt (fun t => 2 * (1 + inner ℝ a (z t)))
        (2 * inner ℝ a h) 0 := by
    exact (HasDerivAt.const_mul 2 (hinner.const_add 1)).congr_deriv (by ring)
  have hnum :
      HasDerivAt (fun t => numer a (z t))
        (numerDerivative a h) 0 := by
    unfold numer numerDerivative
    exact ((hz.const_smul (1 - normSq a)).add (hscalar.smul_const a))
  have hd : denom a x ≠ 0 :=
    ne_of_gt (denom_pos ha hx)
  have hquot := (hden.inv (by simpa [z] using hd)).smul hnum
  have hfun : (fun t : ℝ => transform a (x + t • h)) =
      (fun t : ℝ => (denom a (z t))⁻¹ • numer a (z t)) := by
    funext t; simp [transform, z]
  rw [hfun]
  refine hquot.congr_deriv ?_
  unfold rawTransformDerivative
  simp only [z, zero_smul, add_zero, Pi.inv_apply]
  rw [add_comm]
  congr 1
  field_simp [hd]

/-- On a tangent vector, the quotient-rule derivative simplifies to a scaled
orthogonal reflection. -/
theorem rawTransformDerivative_eq_tangent
    {a x h : E} (ha : normSq a < 1) (hx : normSq x = 1)
    (htan : inner ℝ x h = 0) :
    rawTransformDerivative a x h =
      tangentTransformDerivative a x h := by
  have hd : denom a x ≠ 0 :=
    ne_of_gt (denom_pos ha hx)
  let d : ℝ := denom a x
  let r : ℝ := normSq a
  let A : ℝ := inner ℝ a x
  let H : ℝ := inner ℝ a h
  let q : ℝ := -d⁻¹ * (2 * H) * d⁻¹
  let c : ℝ := (1 - r) * d⁻¹
  let k : ℝ := (2 * H) * d⁻¹
  have hd' : d ≠ 0 := by simpa only [d] using hd
  have hacoeff :
      q * (2 * (1 + A)) + d⁻¹ * (2 * H) =
        -(c * k) := by
    dsimp only [q, c, k, d, r, A, H]
    rw [show (denom a x)⁻¹ = 1 / denom a x by rw [one_div]]
    field_simp [hd]
    unfold denom
    ring
  change
    q • ((1 - r) • x + (2 * (1 + A)) • a) +
        d⁻¹ • ((1 - r) • h + (2 * H) • a) =
      c • (h - k • (x + a))
  calc
    _ =
        c • h + (q * (1 - r)) • x +
          (q * (2 * (1 + A)) + d⁻¹ * (2 * H)) • a := by
            module
    _ =
        c • h + (-(c * k)) • x + (-(c * k)) • a := by
            rw [hacoeff]
            module
    _ = _ := by module

/-- A reflection in a nonzero vector preserves squared norm. -/
theorem normSq_reflection
    {u h : E} (hu : normSq u ≠ 0) :
    normSq
        (h - (2 * inner ℝ u h / normSq u) • u) =
      normSq h := by
  have hu' : ‖u‖ ^ 2 ≠ 0 := hu
  simp only [normSq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    real_inner_smul_right, mul_pow, sq_abs]
  rw [show inner ℝ h u = inner ℝ u h by rw [real_inner_comm]]
  field_simp [hu']
  ring

/-- Exact conformal-factor identity on the tangent space of the unit sphere. -/
theorem normSq_tangentTransformDerivative
    {a x h : E} (ha : normSq a < 1) (hx : normSq x = 1)
    (htan : inner ℝ x h = 0) :
    normSq (tangentTransformDerivative a x h) =
      ((1 - normSq a) / denom a x) ^ 2 * normSq h := by
  have hdpos : 0 < denom a x := denom_pos ha hx
  have hdu :
      normSq (x + a) = denom a x :=
    (denom_eq_normSq_add a x hx).symm
  have hu : normSq (x + a) ≠ 0 := by
    rw [hdu]
    exact ne_of_gt hdpos
  have hinner :
      inner ℝ (x + a) h = inner ℝ a h := by
    simp only [inner_add_left, htan, zero_add]
  unfold tangentTransformDerivative
  rw [normSq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have href := normSq_reflection (u := x + a) (h := h) hu
  rw [hdu, hinner] at href
  rw [show
    ‖h - (2 * inner ℝ a h / denom a x) • (x + a)‖ ^ 2 =
      normSq h by exact href]

/-- Directional derivative and its conformal norm factor, in one statement. -/
theorem hasDerivAt_transform_line_conformal
    {a x h : E} (ha : normSq a < 1) (hx : normSq x = 1)
    (htan : inner ℝ x h = 0) :
    HasDerivAt (fun t : ℝ => transform a (x + t • h))
        (tangentTransformDerivative a x h) 0 ∧
      normSq (tangentTransformDerivative a x h) =
        ((1 - normSq a) / denom a x) ^ 2 * normSq h := by
  constructor
  · rw [← rawTransformDerivative_eq_tangent ha hx htan]
    exact hasDerivAt_transform_line ha hx
  · exact normSq_tangentTransformDerivative ha hx htan

end SdpBounds.Hersch
