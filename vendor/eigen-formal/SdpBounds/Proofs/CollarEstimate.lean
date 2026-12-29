import SdpBounds.Proofs.AverageVariance
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Averaging and disjointness estimates for square collars

This file proves the two measure-theoretic facts used before the finite
summation in `CollarSummation`.

For a collar of width `w` and length `1/4`, its physical area is `w/4`.
Jensen for the normalized collar measure therefore turns

`w ‖m - q‖²`

into at most four times the physical variance integral on that collar.
Pairwise-disjoint measurable collars have total variance integral at most the
variance integral on the whole square.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds
namespace CollarEstimate

open Multigraph MeasureTheory Function
open AverageVariance

variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Jensen's squared-norm inequality for the normalized average of an
arbitrary nonzero finite measure. -/
theorem normSq_average_le_average_normSq
    (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
    (F : α → E) (hF : Integrable F μ)
    (hFsq : Integrable (fun x => normSq (F x)) μ) :
    normSq (⨍ x, F x ∂μ) ≤
      ⨍ x, normSq (F x) ∂μ := by
  have hconv :
      ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hcont : Continuous (fun x : E => ‖x‖ ^ 2) := by
    fun_prop
  exact hconv.map_average_le hcont.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    hF hFsq

/-- Jensen on a normalized collar, with the physical `w/4` scaling written
as an exact hypothesis. -/
theorem width_mul_normSq_mean_sub_collarMean_le_four
    (ν : Measure α) [IsProbabilityMeasure ν]
    (F : α → E) (m : E)
    (hF : Integrable F ν)
    (hdevsq : Integrable (fun x => normSq (m - F x)) ν)
    (width collarVariance : ℝ) (hwidth : 0 ≤ width)
    (hscale :
      width * (∫ x, normSq (m - F x) ∂ν) =
        4 * collarVariance) :
    width * normSq (m - ∫ x, F x ∂ν) ≤
      4 * collarVariance := by
  have hdev : Integrable (fun x => m - F x) ν :=
    (integrable_const _).sub hF
  have hJ :=
    normSq_integral_le_integral_normSq
      ν (fun x => m - F x) hdev hdevsq
  have hmean :
      (∫ x, m - F x ∂ν) = m - ∫ x, F x ∂ν := by
    rw [integral_sub (integrable_const _) hF]
    simp
  rw [hmean] at hJ
  exact
    (mul_le_mul_of_nonneg_left hJ hwidth).trans_eq hscale

/-- The concrete set-average form of the collar estimate.  If a measurable
region has physical measure `width / 4`, its normalized average satisfies
the factor-four estimate directly. -/
theorem width_mul_normSq_sub_setAverage_le_four
    (μ : Measure α) [IsFiniteMeasure μ]
    (region : Set α) (F : α → E) (m : E)
    (width : ℝ) (hwidth : 0 < width)
    (hmeasure : μ.real region = width / 4)
    (hF : IntegrableOn F region μ)
    (hdevsq :
      IntegrableOn (fun x => normSq (m - F x)) region μ) :
    width * normSq (m - ⨍ x in region, F x ∂μ) ≤
      4 * ∫ x in region, normSq (m - F x) ∂μ := by
  have hrealpos : 0 < μ.real region := by
    rw [hmeasure]
    positivity
  have hmeasure_ne : μ region ≠ 0 := by
    intro hzero
    have : μ.real region = 0 := by
      rw [measureReal_def, hzero]
      simp
    linarith
  letI : NeZero (μ region) := ⟨hmeasure_ne⟩
  let ν : Measure α := μ.restrict region
  letI : NeZero ν := inferInstance
  letI : IsFiniteMeasure ν := inferInstance
  have hdev :
      Integrable (fun x => m - F x) ν :=
    (integrable_const _).sub hF
  have hJ :=
    normSq_average_le_average_normSq
      ν (fun x => m - F x) hdev hdevsq
  have hmean :
      (⨍ x, m - F x ∂ν) =
        m - ⨍ x, F x ∂ν := by
    calc
      (⨍ x, m - F x ∂ν) =
          (⨍ _x, m ∂ν) - ⨍ x, F x ∂ν := by
        unfold average
        rw [integral_sub (integrable_const _) hF.to_average]
      _ = m - ⨍ x, F x ∂ν := by
        rw [average_const]
  rw [hmean] at hJ
  change
    width * normSq (m - ⨍ x, F x ∂ν) ≤ _
  calc
    width * normSq (m - ⨍ x, F x ∂ν)
        ≤ width * (⨍ x, normSq (m - F x) ∂ν) :=
      mul_le_mul_of_nonneg_left hJ hwidth.le
    _ = 4 * ∫ x in region, normSq (m - F x) ∂μ := by
      change
        width * (⨍ x in region, normSq (m - F x) ∂μ) = _
      rw [setAverage_eq, hmeasure]
      simp only [smul_eq_mul]
      field_simp [ne_of_gt hwidth]
      <;> ring

/-- Variance integrals over finitely many pairwise-disjoint measurable
regions sum to at most the integral over the ambient measure space. -/
theorem sum_setIntegral_le_integral
    {ι : Type*} [Fintype ι]
    (μ : Measure α) (region : ι → Set α) (f : α → ℝ)
    (hregion : ∀ i, MeasurableSet (region i))
    (hdisjoint : Pairwise (Disjoint on region))
    (hf : Integrable f μ)
    (hf_nonneg : ∀ x, 0 ≤ f x) :
    (∑ i, ∫ x in region i, f x ∂μ) ≤
      ∫ x, f x ∂μ := by
  calc
    (∑ i, ∫ x in region i, f x ∂μ) =
        ∫ x in ⋃ i, region i, f x ∂μ := by
      symm
      exact integral_iUnion_fintype
        hregion hdisjoint (fun _ => hf.integrableOn)
    _ ≤ ∫ x, f x ∂μ :=
      setIntegral_le_integral hf
        (Filter.Eventually.of_forall hf_nonneg)

/-- The preceding theorem specialized to squared deviations from an
arbitrary center. -/
theorem sum_collarVariance_le_squareVariance
    {ι : Type*} [Fintype ι]
    (μ : Measure α) (region : ι → Set α) (F : α → E) (m : E)
    (hregion : ∀ i, MeasurableSet (region i))
    (hdisjoint : Pairwise (Disjoint on region))
    (hdevsq : Integrable (fun x => normSq (m - F x)) μ) :
    (∑ i, ∫ x in region i, normSq (m - F x) ∂μ) ≤
      ∫ x, normSq (m - F x) ∂μ :=
  sum_setIntegral_le_integral μ region
    (fun x => normSq (m - F x))
    hregion hdisjoint hdevsq
    (fun x => sq_nonneg ‖m - F x‖)

end CollarEstimate
end SdpBounds
