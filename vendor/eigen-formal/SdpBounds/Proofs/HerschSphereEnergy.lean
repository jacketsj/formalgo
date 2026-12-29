import SdpBounds.Proofs.HerschFrechet
import SdpBounds.Proofs.SphereEnergy
import Jacobians.PlanarStokes.PlanarHolomorphicChangeOfVariables

/-!
# Exact energy after Hersch centering

This file proves, by an explicit affine change of variables in the normalized
stereographic chart, that postcomposition by a Hersch ball transformation
does not change the total sphere energy.  In particular, the transformed
chart still has total energy exactly `8 * π`.
-/

open scoped RealInnerProductSpace

namespace SdpBounds
namespace HerschSphereEnergy

open MeasureTheory Set
open Multigraph
open StandardSphere

/-- The square of the pointwise conformal scale of the Hersch
transformation, evaluated on the normalized affine sphere chart. -/
noncomputable def scaleSq (a : Sphere3) (z : ℂ) : ℝ :=
  ((1 - normSq a) /
      Hersch.denom a
        (StandardSphere.vector (z : Jacobians.RiemannSphere))) ^ 2

/-- The Dirichlet-energy density of the Hersch-transformed affine sphere
chart. -/
noncomputable def centeredChartEnergyDensity
    (a : Sphere3) (z : ℂ) : ℝ :=
  scaleSq a z * SphereEnergy.chartEnergyDensity z

/-- Coefficient of `‖z‖²` in the cleared Hersch denominator. -/
noncomputable def leadingCoeff (a : Sphere3) : ℝ :=
  1 + normSq a + 2 * a 2

/-- Constant coefficient in the cleared Hersch denominator. -/
noncomputable def constantCoeff (a : Sphere3) : ℝ :=
  1 + normSq a - 2 * a 2

/-- The equatorial part of a three-dimensional Hersch parameter. -/
noncomputable def equatorial (a : Sphere3) : ℂ :=
  ⟨a 0, a 1⟩

/-- Translation used to complete the square in the cleared denominator. -/
noncomputable def shift (a : Sphere3) : ℂ :=
  (4 / leadingCoeff a : ℝ) • equatorial a

/-- Positive dilation used in the affine change of variables. -/
noncomputable def dilation (a : Sphere3) : ℝ :=
  (1 - normSq a) / leadingCoeff a

/-- The affine change of variables which normalizes the completed square. -/
noncomputable def affineChange (a : Sphere3) (w : ℂ) : ℂ :=
  (dilation a : ℂ) * w - shift a

/-- The cleared quadratic denominator in affine complex coordinates. -/
noncomputable def clearedDenom (a : Sphere3) (z : ℂ) : ℝ :=
  leadingCoeff a * ‖z‖ ^ 2 +
    8 * (a 0 * z.re + a 1 * z.im) +
    4 * constantCoeff a

theorem normSq_eq_coordinates (a : Sphere3) :
    normSq a = (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 := by
  rw [normSq, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ]
  ring

theorem inner_vector_coe (a : Sphere3) (z : ℂ) :
    inner ℝ a
        (StandardSphere.vector (z : Jacobians.RiemannSphere)) =
      (4 * (a 0 * z.re + a 1 * z.im) +
          (‖z‖ ^ 2 - 4) * a 2) /
        (‖z‖ ^ 2 + 4) := by
  rw [StandardSphere.vector_coe]
  simp only [stereoInvFunAux_apply, inner_smul_right,
    inner_add_right, inner_smul_right]
  have hw :
      ‖(StandardSphere.complexToHyperplane z : Sphere3)‖ = ‖z‖ :=
    StandardSphere.norm_complexToHyperplane z
  rw [hw]
  simp [PiLp.inner_apply, StandardSphere.complexToHyperplane,
    StandardSphere.north, Fin.sum_univ_succ]
  ring

theorem denom_vector_coe (a : Sphere3) (z : ℂ) :
    Hersch.denom a
        (StandardSphere.vector (z : Jacobians.RiemannSphere)) =
      clearedDenom a z / (‖z‖ ^ 2 + 4) := by
  rw [Hersch.denom, inner_vector_coe]
  have hd : ‖z‖ ^ 2 + 4 ≠ 0 := by positivity
  unfold clearedDenom leadingCoeff constantCoeff
  field_simp [hd]
  ring

theorem leadingCoeff_pos
    {a : Sphere3} (ha : normSq a < 1) :
    0 < leadingCoeff a := by
  have hcoord := normSq_eq_coordinates a
  unfold leadingCoeff
  nlinarith [sq_nonneg (a 0), sq_nonneg (a 1),
    sq_nonneg (a 2), sq_nonneg (a 2 + 1)]

theorem one_sub_normSq_pos
    {a : Sphere3} (ha : normSq a < 1) :
    0 < 1 - normSq a :=
  sub_pos.mpr ha

theorem dilation_pos
    {a : Sphere3} (ha : normSq a < 1) :
    0 < dilation a :=
  div_pos (one_sub_normSq_pos ha) (leadingCoeff_pos ha)

theorem coeff_identity (a : Sphere3) :
    leadingCoeff a * constantCoeff a -
        4 * Complex.normSq (equatorial a) =
      (1 - normSq a) ^ 2 := by
  unfold leadingCoeff constantCoeff
  simp only [normSq_eq_coordinates]
  simp [equatorial,
    Complex.normSq_apply]
  ring

theorem normSq_add_shift
    {a : Sphere3} (ha : normSq a < 1) (z : ℂ) :
    Complex.normSq (z + shift a) =
      Complex.normSq z +
        8 / leadingCoeff a * (a 0 * z.re + a 1 * z.im) +
        16 / (leadingCoeff a) ^ 2 *
          Complex.normSq (equatorial a) := by
  have hA : leadingCoeff a ≠ 0 := ne_of_gt (leadingCoeff_pos ha)
  unfold shift
  simp only [Complex.normSq_apply, equatorial, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im]
  simp only [div_eq_mul_inv]
  field_simp [hA]
  have hcancel₁ :
      leadingCoeff a ^ 2 * (leadingCoeff a)⁻¹ =
        leadingCoeff a := by
    calc
      _ = leadingCoeff a *
          (leadingCoeff a * (leadingCoeff a)⁻¹) := by ring
      _ = leadingCoeff a * 1 := by
        rw [mul_inv_cancel₀ hA]
      _ = leadingCoeff a := mul_one _
  have hcancel₂ :
      leadingCoeff a ^ 2 * (leadingCoeff a)⁻¹ ^ 2 = 1 := by
    rw [inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hA)
  calc
    _ =
        leadingCoeff a ^ 2 * (z.re ^ 2 + z.im ^ 2) +
          8 * (leadingCoeff a ^ 2 * (leadingCoeff a)⁻¹) *
            (a 0 * z.re + a 1 * z.im) +
          16 * (leadingCoeff a ^ 2 *
            (leadingCoeff a)⁻¹ ^ 2) *
              ((a 0) ^ 2 + (a 1) ^ 2) := by ring
    _ = _ := by rw [hcancel₁, hcancel₂]; ring

theorem clearedDenom_completeSquare
    {a : Sphere3} (ha : normSq a < 1) (z : ℂ) :
    clearedDenom a z =
      leadingCoeff a * ‖z + shift a‖ ^ 2 +
        4 * (1 - normSq a) ^ 2 / leadingCoeff a := by
  have hA : leadingCoeff a ≠ 0 := ne_of_gt (leadingCoeff_pos ha)
  rw [Complex.sq_norm, normSq_add_shift ha]
  unfold clearedDenom
  rw [Complex.sq_norm]
  have hid := coeff_identity a
  field_simp [hA]
  nlinarith

theorem clearedDenom_affineChange
    {a : Sphere3} (ha : normSq a < 1) (w : ℂ) :
    clearedDenom a (affineChange a w) =
      ((1 - normSq a) ^ 2 / leadingCoeff a) *
        (‖w‖ ^ 2 + 4) := by
  rw [clearedDenom_completeSquare ha]
  have hA : leadingCoeff a ≠ 0 := ne_of_gt (leadingCoeff_pos ha)
  have hreal :
      affineChange a w + shift a = (dilation a : ℂ) * w := by
    unfold affineChange
    abel
  rw [hreal, norm_mul, Complex.norm_real]
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos (dilation_pos ha)]
  unfold dilation
  field_simp [hA]

theorem centeredChartEnergyDensity_eq
    {a : Sphere3} (ha : normSq a < 1) (z : ℂ) :
    centeredChartEnergyDensity a z =
      32 * (1 - normSq a) ^ 2 /
        (clearedDenom a z) ^ 2 := by
  unfold centeredChartEnergyDensity scaleSq
  rw [SphereEnergy.chartEnergyDensity_eq, denom_vector_coe]
  have hd : ‖z‖ ^ 2 + 4 ≠ 0 := by positivity
  have hden :
      Hersch.denom a
          (StandardSphere.vector
            (z : Jacobians.RiemannSphere)) ≠ 0 := by
    exact ne_of_gt (Hersch.denom_pos ha (by
      simp only [normSq, StandardSphere.norm_vector, one_pow]))
  rw [denom_vector_coe] at hden
  field_simp [hd, hden]

theorem affineChange_deriv
    {a : Sphere3} (ha : normSq a < 1) (w : ℂ) :
    deriv (affineChange a) w = (dilation a : ℂ) := by
  unfold affineChange
  rw [deriv_sub_const]
  exact deriv_const_mul_id (dilation a : ℂ)

theorem affineChange_injective
    {a : Sphere3} (ha : normSq a < 1) :
    Function.Injective (affineChange a) := by
  intro x y hxy
  unfold affineChange at hxy
  have hk : (dilation a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (dilation_pos ha))
  apply mul_left_cancel₀ hk
  exact sub_left_inj.mp hxy

theorem affineChange_surjective
    {a : Sphere3} (ha : normSq a < 1) :
    Function.Surjective (affineChange a) := by
  intro z
  refine ⟨(dilation a : ℂ)⁻¹ * (z + shift a), ?_⟩
  unfold affineChange
  have hk : (dilation a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (dilation_pos ha))
  rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul,
    add_sub_cancel_right]

theorem jacobian_mul_centered_eq
    {a : Sphere3} (ha : normSq a < 1) (w : ℂ) :
    Complex.normSq (dilation a : ℂ) *
        centeredChartEnergyDensity a (affineChange a w) =
      SphereEnergy.chartEnergyDensity w := by
  rw [centeredChartEnergyDensity_eq ha,
    clearedDenom_affineChange ha,
    SphereEnergy.chartEnergyDensity_eq]
  have hA : leadingCoeff a ≠ 0 := ne_of_gt (leadingCoeff_pos ha)
  have hr : 1 - normSq a ≠ 0 :=
    ne_of_gt (one_sub_normSq_pos ha)
  rw [Complex.normSq_ofReal]
  unfold dilation
  field_simp [hA, hr]

/-- Exact total energy of the Hersch-transformed normalized affine sphere
chart. -/
theorem integral_centeredChartEnergyDensity
    {a : Sphere3} (ha : normSq a < 1) :
    ∫ z : ℂ, centeredChartEnergyDensity a z =
      8 * Real.pi := by
  have hcov :=
    Jacobians.Dolbeault.integral_image_holomorphic
      (U := (Set.univ : Set ℂ)) MeasurableSet.univ
      (T := affineChange a)
      (fun z _hz => by
        unfold affineChange
        fun_prop)
      (affineChange_injective ha).injOn
      (fun z : ℂ => (centeredChartEnergyDensity a z : ℂ))
  have himage : affineChange a '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective (affineChange_surjective ha)
  rw [himage, setIntegral_univ, setIntegral_univ] at hcov
  have hpoint :
      (fun z : ℂ =>
          Complex.normSq (deriv (affineChange a) z) •
            (centeredChartEnergyDensity a (affineChange a z) : ℂ)) =
        fun z : ℂ => (SphereEnergy.chartEnergyDensity z : ℂ) := by
    funext z
    rw [affineChange_deriv ha]
    simp only [Complex.real_smul]
    exact_mod_cast jacobian_mul_centered_eq ha z
  have hstandard :
      (∫ z : ℂ, (SphereEnergy.chartEnergyDensity z : ℂ)) =
        ((8 * Real.pi : ℝ) : ℂ) := by
    rw [integral_complex_ofReal,
      SphereEnergy.integral_chartEnergyDensity]
  rw [hpoint, hstandard, integral_complex_ofReal] at hcov
  exact_mod_cast hcov

end HerschSphereEnergy
end SdpBounds
