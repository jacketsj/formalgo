import SdpBounds.Proofs.AverageVariance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Jensen bounds for differences of averages

These lemmas are the measure-theoretic form of the two Jensen steps in the
collar and band estimates.  They apply to arbitrary probability spaces and
vector-valued maps.
-/

namespace SdpBounds
namespace AverageDifference

open Multigraph MeasureTheory
open AverageVariance

variable {α β E : Type*}
  [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A difference of two averages is the average of all pairwise
differences. -/
theorem integral_sub_integral_eq_integral_prod
    (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : α → E) (G : β → E)
    (hF : Integrable F μ) (hG : Integrable G ν) :
    (∫ x, F x ∂μ) - (∫ y, G y ∂ν) =
      ∫ p, F p.1 - G p.2 ∂μ.prod ν := by
  have hprod :
      Integrable (fun p : α × β => F p.1 - G p.2)
        (μ.prod ν) :=
    (hF.comp_fst ν).sub (hG.comp_snd μ)
  rw [integral_prod _ hprod]
  have hinner (x : α) :
      (∫ y, F x - G y ∂ν) =
        F x - ∫ y, G y ∂ν := by
    rw [integral_sub (integrable_const _) hG]
    simp
  simp_rw [hinner]
  rw [integral_sub hF (integrable_const _)]
  simp

/-- Double Jensen: the squared norm of a difference of averages is at most
the average squared pairwise difference. -/
theorem normSq_integral_sub_integral_le
    (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : α → E) (G : β → E)
    (hF : Integrable F μ) (hG : Integrable G ν)
    (hpairSq :
      Integrable (fun p : α × β => normSq (F p.1 - G p.2))
        (μ.prod ν)) :
    normSq ((∫ x, F x ∂μ) - ∫ y, G y ∂ν) ≤
      ∫ p, normSq (F p.1 - G p.2) ∂μ.prod ν := by
  have hprod :
      Integrable (fun p : α × β => F p.1 - G p.2)
        (μ.prod ν) :=
    (hF.comp_fst ν).sub (hG.comp_snd μ)
  rw [integral_sub_integral_eq_integral_prod μ ν F G hF hG]
  exact normSq_integral_le_integral_normSq
    (μ.prod ν) (fun p => F p.1 - G p.2) hprod hpairSq

/-- If every cross-pair has squared distance at most `C`, then so do the two
averages.  This is the exact averaging step used for the two end collars of
an edge band. -/
theorem normSq_integral_sub_integral_le_const
    (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : α → E) (G : β → E)
    (hF : Integrable F μ) (hG : Integrable G ν)
    (hpairSq :
      Integrable (fun p : α × β => normSq (F p.1 - G p.2))
        (μ.prod ν))
    (C : ℝ)
    (hC : ∀ x y, normSq (F x - G y) ≤ C) :
    normSq ((∫ x, F x ∂μ) - ∫ y, G y ∂ν) ≤ C := by
  refine (normSq_integral_sub_integral_le μ ν F G hF hG hpairSq).trans ?_
  calc
    (∫ p, normSq (F p.1 - G p.2) ∂μ.prod ν)
        ≤ ∫ _p : α × β, C ∂μ.prod ν :=
      integral_mono hpairSq (integrable_const _) fun p =>
        hC p.1 p.2
    _ = C := by simp

end AverageDifference
end SdpBounds
