import SdpBounds.Proofs.HerschPotential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiation of the integrated Hersch potential

For a finite measure concentrated on the unit sphere, the pointwise potential
and its derivative are integrable.  Differentiation under the integral is
proved with an explicit neighborhood-uniform bound.  Finally, a vanishing
derivative is converted into the required zero vector mean.
-/

open scoped RealInnerProductSpace

namespace SdpBounds.Hersch

open Multigraph MeasureTheory Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def integratedPotential (μ : Measure E) (a : E) : ℝ :=
  ∫ x, pointPotential a x ∂μ

@[simp] theorem integratedPotential_zero (μ : Measure E) :
    integratedPotential μ (0 : E) = 0 := by
  simp [integratedPotential]

noncomputable def pointPotentialDeriv (a x : E) : E →L[ℝ] ℝ :=
  (2 / (1 - normSq a)) • innerSL ℝ (transform a x)

theorem pointPotential_integrable (μ : Measure E) [IsFiniteMeasure μ]
    {a : E} (ha : normSq a < 1)
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1) :
    Integrable (pointPotential a) μ := by
  let S : Set E := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere (0 : E) 1
  have hcont : ContinuousOn (pointPotential a) S := by
    intro x hx
    have hxnorm : ‖x‖ = 1 := by
      simpa only [S, mem_sphere, dist_zero_right] using hx
    have hxSq : normSq x = 1 := by
      simp only [normSq, hxnorm, one_pow]
    have hd : denom a x ≠ 0 := ne_of_gt (denom_pos ha hxSq)
    have hden :
        ContinuousAt (fun y => denom a y) x := by
      unfold denom normSq
      fun_prop
    exact (((Real.continuousAt_log hd).comp hden).sub
      continuousAt_const).continuousWithinAt
  have hi :
      Integrable (S.indicator (pointPotential a)) μ :=
    (hcont.integrableOn_compact hS).integrable_indicator hS.measurableSet
  apply hi.congr
  filter_upwards [hμsphere] with x hx
  have hxnorm : ‖x‖ = 1 := by
    change ‖x‖ ^ 2 = 1 at hx
    nlinarith [norm_nonneg x]
  have hxS : x ∈ S := by
    simp only [S, mem_sphere, dist_zero_right, hxnorm]
  simp only [Set.indicator_of_mem hxS]

theorem hasFDerivAt_integratedPotential
    (μ : Measure E) [IsFiniteMeasure μ]
    {a : E} (ha : normSq a < 1)
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1) :
    HasFDerivAt (integratedPotential μ)
      (∫ x, pointPotentialDeriv a x ∂μ) a := by
  have haNorm : ‖a‖ < 1 := by
    change ‖a‖ ^ 2 < 1 at ha
    nlinarith [norm_nonneg a]
  let ε : ℝ := (1 - ‖a‖) / 2
  let R : ℝ := (1 + ‖a‖) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hRden : 0 < 1 - R ^ 2 := by nlinarith
  let K : ℝ := 2 / (1 - R ^ 2)
  let F : E → E → ℝ := fun b x => pointPotential b x
  let F' : E → E → E →L[ℝ] ℝ := fun b x => pointPotentialDeriv b x
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := ball a ε) (bound := fun _ => K)
  · exact ball_mem_nhds a hε
  · filter_upwards
    intro b
    apply Measurable.aestronglyMeasurable
    change Measurable (fun x => pointPotential b x)
    unfold pointPotential denom normSq
    measurability
  · exact pointPotential_integrable μ ha hμsphere
  · let S : Set E := Metric.sphere 0 1
    have hμS : ∀ᵐ x ∂μ, x ∈ S := by
      filter_upwards [hμsphere] with x hx
      change ‖x‖ ^ 2 = 1 at hx
      have hxnorm : ‖x‖ = 1 := by
        nlinarith [norm_nonneg x]
      simp only [S, mem_sphere, dist_zero_right, hxnorm]
    have hmueq : μ.restrict S = μ :=
      Measure.restrict_eq_self_of_ae_mem hμS
    rw [← hmueq]
    apply ContinuousOn.aestronglyMeasurable
      (hs := (isCompact_sphere (0 : E) 1).measurableSet)
    intro x hx
    have hxSq : normSq x = 1 := by
      have hxnorm : ‖x‖ = 1 := by
        simpa only [S, mem_sphere, dist_zero_right] using hx
      simp only [normSq, hxnorm, one_pow]
    have hd : denom a x ≠ 0 := ne_of_gt (denom_pos ha hxSq)
    have hden : ContinuousAt (denom a) x := by
      unfold denom normSq
      fun_prop
    have hnum : ContinuousAt (numer a) x := by
      unfold numer normSq
      fun_prop
    have htrans : ContinuousAt (transform a) x := by
      exact (hden.inv₀ hd).smul hnum
    have hinner :
        ContinuousAt (fun y => innerSL ℝ (transform a y)) x :=
      (innerSL ℝ).continuous.continuousAt.comp htrans
    exact (continuousAt_const.smul hinner).continuousWithinAt
  · filter_upwards [hμsphere] with x hx
    intro b hb
    have hba : ‖b - a‖ < ε := by
      simpa only [mem_ball, dist_eq_norm] using hb
    have hbNorm : ‖b‖ < R := by
      have htri : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by
        calc
          ‖b‖ = ‖(b - a) + a‖ := by
            congr 1
            abel
          _ ≤ ‖b - a‖ + ‖a‖ := norm_add_le _ _
      dsimp only [ε, R] at hba ⊢
      linarith
    have hbSq : normSq b < 1 := by
      dsimp only [normSq]
      nlinarith [norm_nonneg b]
    have htransSq : normSq (transform b x) = 1 :=
      normSq_transform hbSq hx
    have htransNorm : ‖transform b x‖ = 1 := by
      change ‖transform b x‖ ^ 2 = 1 at htransSq
      nlinarith [norm_nonneg (transform b x)]
    have hbden : 0 < 1 - normSq b := sub_pos.mpr hbSq
    have hcoef :
        2 / (1 - normSq b) ≤ K := by
      dsimp only [K]
      apply (div_le_div_iff₀ hbden hRden).2
      dsimp only [normSq] at hbden ⊢
      nlinarith [norm_nonneg b]
    dsimp only [F', pointPotentialDeriv]
    rw [norm_smul, innerSL_apply_norm, htransNorm, mul_one,
      Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hbden)]
    exact hcoef
  · exact integrable_const K
  · filter_upwards [hμsphere] with x hx
    intro b hb
    have hba : ‖b - a‖ < ε := by
      simpa only [mem_ball, dist_eq_norm] using hb
    have hbNorm : ‖b‖ < R := by
      have htri : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by
        calc
          ‖b‖ = ‖(b - a) + a‖ := by
            congr 1
            abel
          _ ≤ ‖b - a‖ + ‖a‖ := norm_add_le _ _
      dsimp only [ε, R] at hba ⊢
      linarith
    have hbSq : normSq b < 1 := by
      dsimp only [normSq]
      nlinarith [norm_nonneg b]
    exact hasFDerivAt_pointPotential hbSq hx

theorem transform_integrable
    (μ : Measure E) [IsFiniteMeasure μ]
    {a : E} (ha : normSq a < 1)
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1) :
    Integrable (transform a) μ := by
  let S : Set E := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere (0 : E) 1
  have hcont : ContinuousOn (transform a) S := by
    intro x hx
    have hxnorm : ‖x‖ = 1 := by
      simpa only [S, mem_sphere, dist_zero_right] using hx
    have hxSq : normSq x = 1 := by
      simp only [normSq, hxnorm, one_pow]
    have hd : denom a x ≠ 0 := ne_of_gt (denom_pos ha hxSq)
    have hden : ContinuousAt (denom a) x := by
      unfold denom normSq
      fun_prop
    have hnum : ContinuousAt (numer a) x := by
      unfold numer normSq
      fun_prop
    exact ((hden.inv₀ hd).smul hnum).continuousWithinAt
  have hi : Integrable (S.indicator (transform a)) μ :=
    (hcont.integrableOn_compact hS).integrable_indicator hS.measurableSet
  apply hi.congr
  filter_upwards [hμsphere] with x hx
  have hxnorm : ‖x‖ = 1 := by
    change ‖x‖ ^ 2 = 1 at hx
    nlinarith [norm_nonneg x]
  have hxS : x ∈ S := by
    simp only [S, mem_sphere, dist_zero_right, hxnorm]
  simp only [Set.indicator_of_mem hxS]

theorem pointPotentialDeriv_integrable
    (μ : Measure E) [IsFiniteMeasure μ]
    {a : E} (ha : normSq a < 1)
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1) :
    Integrable (pointPotentialDeriv a) μ := by
  have ht := transform_integrable μ ha hμsphere
  have hd :
      Integrable (fun x => innerSL ℝ (transform a x)) μ := by
    simpa only [InnerProductSpace.toContinuousLinearMap_toDualMap] using
      (InnerProductSpace.toDualMap ℝ E).toContinuousLinearMap.integrable_comp ht
  have hs := hd.smul (2 / (1 - normSq a))
  exact hs

theorem integral_pointPotentialDeriv_apply
    (μ : Measure E) [IsFiniteMeasure μ]
    {a : E} (ha : normSq a < 1)
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1)
    (u : E) :
    (∫ x, pointPotentialDeriv a x ∂μ) u =
      (2 / (1 - normSq a)) *
        inner ℝ (∫ x, transform a x ∂μ) u := by
  have ht := transform_integrable μ ha hμsphere
  have hd := pointPotentialDeriv_integrable μ ha hμsphere
  rw [ContinuousLinearMap.integral_apply hd]
  simp only [pointPotentialDeriv, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, smul_eq_mul, MeasureTheory.integral_const_mul]
  have hi :=
    (innerSL ℝ u).integral_comp_comm ht
  rw [show (∫ x, inner ℝ (transform a x) u ∂μ) =
      inner ℝ (∫ x, transform a x ∂μ) u by
        calc
          _ = ∫ x, inner ℝ u (transform a x) ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall fun x =>
              (real_inner_comm (transform a x) u).symm)
          _ = inner ℝ u (∫ x, transform a x ∂μ) := by
            simpa only [innerSL_apply_apply] using hi
          _ = _ := real_inner_comm _ _]

/-- Vanishing of the derivative of the integrated Hersch potential forces
the transformed measure to have zero vector mean. -/
theorem integral_transform_eq_zero_of_deriv_eq_zero
    (μ : Measure E) [IsFiniteMeasure μ]
    {a : E} (ha : normSq a < 1)
    (hμsphere : ∀ᵐ x ∂μ, normSq x = 1)
    (hderiv : (∫ x, pointPotentialDeriv a x ∂μ) = 0) :
    (∫ x, transform a x ∂μ) = 0 := by
  let z : E := ∫ x, transform a x ∂μ
  have hz :
      (2 / (1 - normSq a)) * inner ℝ z z = 0 := by
    have h := congrArg (fun L : E →L[ℝ] ℝ => L z) hderiv
    change (∫ x, pointPotentialDeriv a x ∂μ) z = 0 at h
    rw [integral_pointPotentialDeriv_apply μ ha hμsphere z] at h
    exact h
  have hc : 2 / (1 - normSq a) ≠ 0 := by
    positivity
  have hinner : inner ℝ z z = 0 := (mul_eq_zero.mp hz).resolve_left hc
  exact (inner_self_eq_zero.mp hinner : z = 0)

end SdpBounds.Hersch
