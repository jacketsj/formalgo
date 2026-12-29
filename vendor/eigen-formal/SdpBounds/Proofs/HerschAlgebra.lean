import SdpBounds.Proofs.Internal.EmbeddingSDP
import SdpBounds.Proofs.Internal.RotationSystem

/-!
# Algebra of the Hersch ball transformations

This file verifies directly the normalization in equation (10): for a
parameter in the open unit ball, the displayed rational formula maps the unit
sphere to itself.  No conformal-geometry fact is assumed here.
-/

open scoped RealInnerProductSpace

namespace SdpBounds.Hersch

open Multigraph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def denom (a x : E) : ℝ :=
  1 + 2 * inner ℝ a x + normSq a

noncomputable def numer (a x : E) : E :=
  (1 - normSq a) • x + (2 * (1 + inner ℝ a x)) • a

noncomputable def transform (a x : E) : E :=
  (denom a x)⁻¹ • numer a x

@[simp] theorem denom_zero (x : E) : denom (0 : E) x = 1 := by
  simp [denom, Multigraph.normSq]

@[simp] theorem numer_zero (x : E) : numer (0 : E) x = x := by
  simp [numer, Multigraph.normSq]

@[simp] theorem transform_zero (x : E) : transform (0 : E) x = x := by
  simp [transform]

theorem denom_eq_normSq_add (a x : E) (hx : normSq x = 1) :
    denom a x = normSq (x + a) := by
  simp only [denom, normSq, norm_add_sq_real, real_inner_comm]
  change ‖x‖ ^ 2 = 1 at hx
  nlinarith

theorem denom_pos {a x : E} (ha : normSq a < 1) (hx : normSq x = 1) :
    0 < denom a x := by
  rw [denom_eq_normSq_add a x hx]
  have hne : x + a ≠ 0 := by
    intro h
    have heq : x = -a := by exact eq_neg_of_add_eq_zero_left h
    rw [heq] at hx
    simp only [normSq, norm_neg] at hx
    exact (ne_of_lt ha) hx
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

theorem normSq_numer {a x : E} (hx : normSq x = 1) :
    normSq (numer a x) = (denom a x) ^ 2 := by
  let A : ℝ := inner ℝ a x
  let r : ℝ := normSq a
  have hinner : inner ℝ x a = A := by
    dsimp [A]
    rw [real_inner_comm]
  have hnorma : ‖a‖ ^ 2 = r := rfl
  simp only [numer, denom, normSq, norm_add_sq_real, norm_smul,
    Real.norm_eq_abs, real_inner_smul_left,
    real_inner_smul_right]
  rw [mul_pow, sq_abs, mul_pow, sq_abs]
  change
    (1 - r) ^ 2 * ‖x‖ ^ 2 +
        2 * (2 * (1 + A) * ((1 - r) * inner ℝ x a)) +
        (2 * (1 + A)) ^ 2 * ‖a‖ ^ 2 =
      (1 + 2 * A + r) ^ 2
  rw [show ‖x‖ ^ 2 = 1 from hx, hnorma, hinner]
  ring

theorem normSq_transform {a x : E} (ha : normSq a < 1)
    (hx : normSq x = 1) :
    normSq (transform a x) = 1 := by
  have hd : denom a x ≠ 0 := ne_of_gt (denom_pos ha hx)
  rw [transform, normSq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    show ‖numer a x‖ ^ 2 = (denom a x) ^ 2 from normSq_numer hx]
  field_simp

theorem inner_numer_left (a x : E) :
    inner ℝ a (numer a x) =
      (1 + normSq a) * inner ℝ a x + 2 * normSq a := by
  simp only [numer, inner_add_right, inner_smul_right,
    starRingEnd_apply, star_id_of_comm, normSq,
    real_inner_self_eq_norm_sq]
  ring

/-- The denominator of the inverse ball transformation. -/
theorem denom_neg_transform {a x : E}
    (ha : normSq a < 1) (hx : normSq x = 1) :
    denom (-a) (transform a x) =
      (1 - normSq a) ^ 2 / denom a x := by
  have hd : denom a x ≠ 0 := ne_of_gt (denom_pos ha hx)
  rw [denom, transform]
  simp only [inner_neg_left, normSq, norm_neg, inner_smul_right,
    inner_numer_left]
  field_simp
  simp only [denom, normSq]
  ring

theorem numer_neg_transform {a x : E}
    (ha : normSq a < 1) (hx : normSq x = 1) :
    numer (-a) (transform a x) =
      ((1 - normSq a) ^ 2 / denom a x) • x := by
  have hd : denom a x ≠ 0 := ne_of_gt (denom_pos ha hx)
  let r : ℝ := normSq a
  let A : ℝ := inner ℝ a x
  let d : ℝ := denom a x
  let α : ℝ := (1 - r) / d
  let β : ℝ := 2 * (1 + A) / d
  have hd' : d ≠ 0 := hd
  have hy : transform a x = α • x + β • a := by
    dsimp only [α, β, r, A, d]
    unfold transform numer
    rw [div_eq_mul_inv, div_eq_mul_inv]
    module
  have hay :
      inner ℝ a (transform a x) =
        ((1 + r) * A + 2 * r) / d := by
    rw [transform, inner_smul_right, inner_numer_left]
    dsimp only [r, A, d]
    ring
  have hxcoef :
      (1 - r) * α = (1 - r) ^ 2 / d := by
    dsimp only [α]
    ring
  have hacoef :
      (1 - r) * β -
          2 * (1 - (((1 + r) * A + 2 * r) / d)) = 0 := by
    dsimp only [β, d, r, A]
    field_simp [hd]
    unfold denom
    ring
  have hnorm : normSq (-a) = r := by
    dsimp only [r]
    simp only [normSq, norm_neg]
  rw [numer, hnorm, inner_neg_left, hay, hy, smul_add, smul_smul]
  rw [smul_smul]
  change
    ((1 - r) * α) • x +
        ((1 - r) * β) • a +
        (2 * (1 + -(((1 + r) * A + 2 * r) / d))) • (-a) =
      ((1 - r) ^ 2 / d) • x
  rw [hxcoef]
  have hz :
      (1 - r) * β +
          -(2 * (1 + -(((1 + r) * A + 2 * r) / d))) = 0 := by
    linarith
  rw [smul_neg, ← neg_smul, add_assoc, ← add_smul, hz,
    zero_smul, add_zero]

/-- The inverse of `transform a` on the unit sphere is `transform (-a)`. -/
theorem transform_neg_transform {a x : E}
    (ha : normSq a < 1) (hx : normSq x = 1) :
    transform (-a) (transform a x) = x := by
  have hd : denom a x ≠ 0 := ne_of_gt (denom_pos ha hx)
  have hr : (1 - normSq a) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (sub_pos.mpr ha))
  rw [transform, denom_neg_transform ha hx,
    numer_neg_transform ha hx, smul_smul]
  rw [inv_mul_cancel₀ (div_ne_zero hr hd), one_smul]

/-- The ball transformation as a self-equivalence of the unit sphere. -/
noncomputable def sphereTransform (a : E) (ha : normSq a < 1) :
    Metric.sphere (0 : E) 1 ≃ Metric.sphere (0 : E) 1 where
  toFun x := ⟨transform a x, by
    have hx : normSq (x : E) = 1 := by
      have := x.2
      simp only [Metric.mem_sphere, dist_zero_right] at this
      simp only [normSq, this, one_pow]
    have h := normSq_transform ha hx
    change ‖transform a x‖ ^ 2 = 1 at h
    have hn : ‖transform a x‖ = 1 := by
      nlinarith [norm_nonneg (transform a x)]
    simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
  invFun x := ⟨transform (-a) x, by
    have hx : normSq (x : E) = 1 := by
      have := x.2
      simp only [Metric.mem_sphere, dist_zero_right] at this
      simp only [normSq, this, one_pow]
    have hna : normSq (-a) < 1 := by
      simpa only [normSq, norm_neg] using ha
    have h := normSq_transform hna hx
    change ‖transform (-a) x‖ ^ 2 = 1 at h
    have hn : ‖transform (-a) x‖ = 1 := by
      nlinarith [norm_nonneg (transform (-a) x)]
    simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
  left_inv x := by
    apply Subtype.ext
    have hx : normSq (x : E) = 1 := by
      have := x.2
      simp only [Metric.mem_sphere, dist_zero_right] at this
      simp only [normSq, this, one_pow]
    exact transform_neg_transform ha hx
  right_inv x := by
    apply Subtype.ext
    have hx : normSq (x : E) = 1 := by
      have := x.2
      simp only [Metric.mem_sphere, dist_zero_right] at this
      simp only [normSq, this, one_pow]
    have hna : normSq (-a) < 1 := by
      simpa only [normSq, norm_neg] using ha
    simpa only [neg_neg] using transform_neg_transform hna hx

/-- Continuity of the rational transformation on the unit sphere. -/
theorem continuous_sphereTransform (a : E) (ha : normSq a < 1) :
    Continuous (sphereTransform a ha) := by
  apply Continuous.subtype_mk
  · change Continuous (fun x : Metric.sphere (0 : E) 1 =>
      transform a (x : E))
    rw [continuous_iff_continuousAt]
    intro x
    have hx : normSq (x : E) = 1 := by
      have hxs := x.2
      simp only [Metric.mem_sphere, dist_zero_right] at hxs
      simp only [normSq, hxs, one_pow]
    have hd : denom a (x : E) ≠ 0 :=
      ne_of_gt (denom_pos ha hx)
    have hden : Continuous fun z : E => denom a z := by
      unfold denom normSq
      fun_prop
    have hnum : Continuous fun z : E => numer a z := by
      unfold numer normSq
      fun_prop
    unfold transform
    exact
      ((hden.continuousAt.comp continuousAt_subtype_val).inv₀ hd).smul
        (hnum.continuousAt.comp continuousAt_subtype_val)

/-- The Hersch transformation is a homeomorphism of the unit sphere, with
inverse parameter `-a`. -/
noncomputable def sphereTransformHomeomorph
    (a : E) (ha : normSq a < 1) :
    Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1 where
  toEquiv := sphereTransform a ha
  continuous_toFun := continuous_sphereTransform a ha
  continuous_invFun := by
    have hna : normSq (-a) < 1 := by
      simpa only [normSq, norm_neg] using ha
    exact continuous_sphereTransform (-a) hna

end SdpBounds.Hersch
