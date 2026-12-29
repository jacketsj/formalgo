import SdpBounds.Proofs.Internal.EmbeddingSDP
import SdpBounds.Proofs.Internal.RotationSystem
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Variance identity for sphere-valued maps

This is equation (14) in measure-theoretic form: for a probability-space
average of a unit-sphere-valued map, the loss of squared norm is exactly the
mean squared deviation from the average.
-/

open scoped RealInnerProductSpace

namespace SdpBounds.AverageVariance

open Multigraph MeasureTheory

variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Jensen's inequality for squared norm on a probability space. -/
theorem normSq_integral_le_integral_normSq
    (μ : Measure α) [IsProbabilityMeasure μ]
    (F : α → E) (hF : Integrable F μ)
    (hFsq : Integrable (fun x => normSq (F x)) μ) :
    normSq (∫ x, F x ∂μ) ≤ ∫ x, normSq (F x) ∂μ := by
  have hconv :
      ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hcont : Continuous (fun x : E => ‖x‖ ^ 2) := by
    fun_prop
  have h :=
    hconv.map_integral_le hcont.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      hF hFsq
  exact h

theorem normSq_integrable_of_ae_eq_one
    (μ : Measure α) [IsProbabilityMeasure μ]
    (F : α → E) (hF : ∀ᵐ x ∂μ, normSq (F x) = 1) :
    Integrable (fun x => normSq (F x)) μ := by
  apply (integrable_const (1 : ℝ)).congr
  filter_upwards [hF] with x hx
  exact hx.symm

theorem inner_mean_integrable
    (μ : Measure α) (F : α → E) (hF : Integrable F μ) (m : E) :
    Integrable (fun x => inner ℝ (F x) m) μ := by
  have h :=
    (innerSL ℝ m).integrable_comp hF
  apply h.congr
  filter_upwards with x
  exact real_inner_comm _ _

/-- General variance identity, without a unit-sphere assumption. -/
theorem variance_identity_general
    (μ : Measure α) [IsProbabilityMeasure μ]
    (F : α → E) (hFint : Integrable F μ)
    (hFsq : Integrable (fun x => normSq (F x)) μ) :
    ∫ x, normSq (F x - ∫ y, F y ∂μ) ∂μ =
      (∫ x, normSq (F x) ∂μ) -
        normSq (∫ y, F y ∂μ) := by
  let m : E := ∫ y, F y ∂μ
  have hinner := inner_mean_integrable μ F hFint m
  have hconst : Integrable (fun _x : α => normSq m) μ :=
    integrable_const _
  change
    (∫ x, normSq (F x - m) ∂μ) =
      (∫ x, normSq (F x) ∂μ) - normSq m
  have hexpand (x : α) :
      normSq (F x - m) =
        normSq (F x) - 2 * inner ℝ (F x) m + normSq m := by
    simp only [normSq, norm_sub_sq_real]
  simp_rw [hexpand]
  change
    (∫ x, ((fun y => normSq (F y)) -
        (fun y => 2 * inner ℝ (F y) m)) x +
      (fun _y : α => normSq m) x ∂μ) =
      (∫ x, normSq (F x) ∂μ) - normSq m
  rw [integral_add (hFsq.sub (hinner.const_mul 2)) hconst]
  simp only [Pi.sub_apply]
  rw [integral_sub hFsq (hinner.const_mul 2),
    integral_const_mul, integral_const]
  have hi :=
    (innerSL ℝ m).integral_comp_comm hFint
  have hmean :
      (∫ x, inner ℝ (F x) m ∂μ) = inner ℝ m m := by
    calc
      _ = ∫ x, inner ℝ m (F x) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          (real_inner_comm (F x) m).symm)
      _ = _ := by simpa only [innerSL_apply_apply, m] using hi
  rw [hmean]
  simp only [normSq, real_inner_self_eq_norm_sq, probReal_univ]
  ring

theorem normSq_integral_le_one
    (μ : Measure α) [IsProbabilityMeasure μ]
    (F : α → E) (hFint : Integrable F μ)
    (hFsphere : ∀ᵐ x ∂μ, normSq (F x) = 1) :
    normSq (∫ x, F x ∂μ) ≤ 1 := by
  have hFnorm : ∀ᵐ x ∂μ, ‖F x‖ = 1 := by
    filter_upwards [hFsphere] with x hx
    change ‖F x‖ ^ 2 = 1 at hx
    nlinarith [norm_nonneg (F x)]
  have hnormInt :
      (∫ x, ‖F x‖ ∂μ) = 1 := by
    calc
      _ = ∫ _x : α, (1 : ℝ) ∂μ :=
        integral_congr_ae hFnorm
      _ = 1 := by simp
  have hle := norm_integral_le_integral_norm (μ := μ) F
  rw [hnormInt] at hle
  dsimp only [normSq]
  nlinarith [norm_nonneg (∫ x, F x ∂μ)]

theorem variance_identity
    (μ : Measure α) [IsProbabilityMeasure μ]
    (F : α → E) (hFint : Integrable F μ)
    (hFsphere : ∀ᵐ x ∂μ, normSq (F x) = 1) :
    ∫ x, normSq (F x - ∫ y, F y ∂μ) ∂μ =
      1 - normSq (∫ y, F y ∂μ) := by
  let m : E := ∫ y, F y ∂μ
  have hnorm := normSq_integrable_of_ae_eq_one μ F hFsphere
  have hinner := inner_mean_integrable μ F hFint m
  have hconst : Integrable (fun _x : α => normSq m) μ :=
    integrable_const _
  change (∫ x, normSq (F x - m) ∂μ) = 1 - normSq m
  have hexpand (x : α) :
      normSq (F x - m) =
        normSq (F x) - 2 * inner ℝ (F x) m + normSq m := by
    simp only [normSq, norm_sub_sq_real]
  simp_rw [hexpand]
  change
    (∫ x, ((fun y => normSq (F y)) -
        (fun y => 2 * inner ℝ (F y) m)) x +
      (fun _y : α => normSq m) x ∂μ) =
      1 - normSq m
  rw [integral_add (hnorm.sub (hinner.const_mul 2)) hconst]
  simp only [Pi.sub_apply]
  rw [integral_sub hnorm (hinner.const_mul 2),
    integral_const_mul, integral_const]
  have hi :=
    (innerSL ℝ m).integral_comp_comm hFint
  have hmean :
      (∫ x, inner ℝ (F x) m ∂μ) = inner ℝ m m := by
    calc
      _ = ∫ x, inner ℝ m (F x) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          (real_inner_comm (F x) m).symm)
      _ = _ := by simpa only [innerSL_apply_apply, m] using hi
  rw [hmean]
  have hone : (∫ _x : α, (1 : ℝ) ∂μ) = 1 := by simp
  have hnormint : (∫ x, normSq (F x) ∂μ) = 1 := by
    calc
      _ = ∫ _x : α, (1 : ℝ) ∂μ := integral_congr_ae hFsphere
      _ = 1 := hone
  rw [hnormint]
  simp only [m, normSq, real_inner_self_eq_norm_sq]
  rw [probReal_univ]
  ring

end SdpBounds.AverageVariance
