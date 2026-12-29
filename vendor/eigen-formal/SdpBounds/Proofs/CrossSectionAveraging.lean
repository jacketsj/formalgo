import SdpBounds.Proofs.AverageVariance
import SdpBounds.Proofs.LineEstimate
import SdpBounds.Proofs.SquareEstimate
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging a rectangle across its width

This file justifies the reduction of the two-dimensional long-direction
energy on an edge rectangle to the one-dimensional function used in the
band estimate.  Both coordinates are normalized to `unitInterval`.

If `V (r,u)` is the long-coordinate derivative, its cross-section average
is `r ↦ ∫ u, V (r,u)`.  Jensen proves that the squared norm of this average
is bounded by the cross-section energy.  Fubini proves that integrating the
pointwise fundamental-theorem-of-calculus identity across `u` gives the FTC
identity for the cross-section average.
-/

open scoped unitInterval RealInnerProductSpace

namespace SdpBounds
namespace CrossSectionAveraging

open Multigraph MeasureTheory Set
open AverageVariance LineEstimate

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Average a function on a normalized rectangle across its second
coordinate. -/
noncomputable def crossSection
    (F : unitInterval × unitInterval → E) :
    unitInterval → E :=
  fun r => ∫ u, F (r, u)

theorem crossSection_integrable
    {F : unitInterval × unitInterval → E}
    (hF : Integrable F SquareEstimate.squareMeasure) :
    Integrable (crossSection F) :=
  hF.integral_prod_left

/-- Pointwise Jensen on one cross-section. -/
theorem normSq_crossSection_le
    (F : unitInterval × unitInterval → E)
    (r : unitInterval)
    (hF : Integrable (fun u => F (r, u)))
    (hFsq : Integrable (fun u => normSq (F (r, u)))) :
    normSq (crossSection F r) ≤
      ∫ u, normSq (F (r, u)) := by
  exact normSq_integral_le_integral_normSq
    (volume : Measure unitInterval) (fun u => F (r, u)) hF hFsq

/-- The squared norm of the cross-section average is integrable. -/
theorem normSq_crossSection_integrable
    (F : unitInterval × unitInterval → E)
    (hF : Integrable F SquareEstimate.squareMeasure)
    (hFsq : Integrable (fun p => normSq (F p))
      SquareEstimate.squareMeasure)
    (hF_fibre : ∀ᵐ r, Integrable (fun u => F (r, u)))
    (hFsq_fibre : ∀ᵐ r,
      Integrable (fun u => normSq (F (r, u)))) :
    Integrable (fun r => normSq (crossSection F r)) := by
  have hrow :
      Integrable (fun r => ∫ u, normSq (F (r, u))) :=
    hFsq.integral_prod_left
  have hcross : Integrable (crossSection F) :=
    crossSection_integrable hF
  have hmeas :
      AEStronglyMeasurable
        (fun r => normSq (crossSection F r)) :=
    hcross.aestronglyMeasurable.norm.pow 2
  exact Integrable.mono_nonneg hrow hmeas
    (Filter.Eventually.of_forall fun r => sq_nonneg _)
    ((hF_fibre.and hFsq_fibre).mono fun r hr =>
      normSq_crossSection_le F r hr.1 hr.2)

/-- Integrated Jensen: cross-section averaging cannot increase the
long-direction energy. -/
theorem integral_normSq_crossSection_le
    (F : unitInterval × unitInterval → E)
    (hF : Integrable F SquareEstimate.squareMeasure)
    (hFsq : Integrable (fun p => normSq (F p))
      SquareEstimate.squareMeasure)
    (hF_fibre : ∀ᵐ r, Integrable (fun u => F (r, u)))
    (hFsq_fibre : ∀ᵐ r,
      Integrable (fun u => normSq (F (r, u)))) :
    (∫ r, normSq (crossSection F r)) ≤
      ∫ p, normSq (F p) ∂SquareEstimate.squareMeasure := by
  have hleft :=
    normSq_crossSection_integrable F hF hFsq hF_fibre hFsq_fibre
  have hright :
      Integrable (fun r => ∫ u, normSq (F (r, u))) :=
    hFsq.integral_prod_left
  calc
    (∫ r, normSq (crossSection F r))
        ≤ ∫ r, ∫ u, normSq (F (r, u)) :=
      integral_mono_ae hleft hright
        ((hF_fibre.and hFsq_fibre).mono fun r hr =>
          normSq_crossSection_le F r hr.1 hr.2)
    _ = ∫ p, normSq (F p) ∂SquareEstimate.squareMeasure :=
      (integral_prod _ hFsq).symm

/-- The pointwise-oriented restriction, applied in the first coordinate of
a rectangle, is integrable whenever the original rectangle function is. -/
theorem orientedRestriction_first_integrable
    (F : unitInterval × unitInterval → E)
    (s t : unitInterval)
    (hF : Integrable F SquareEstimate.squareMeasure) :
    Integrable
      (fun p =>
        orientedRestriction (fun r => F (r, p.2)) s t p.1)
      SquareEstimate.squareMeasure := by
  by_cases hst : s ≤ t
  · have heq :
        (fun p =>
          orientedRestriction (fun r => F (r, p.2)) s t p.1) =
          Set.indicator (Set.Icc s t ×ˢ Set.univ) F := by
        funext p
        by_cases hp : p.1 ∈ Set.Icc s t
        · simp [orientedRestriction, hst, hp]
        · simp [orientedRestriction, hst, hp]
    rw [heq]
    exact hF.indicator (measurableSet_Icc.prod MeasurableSet.univ)
  · have heq :
        (fun p =>
          orientedRestriction (fun r => F (r, p.2)) s t p.1) =
          -Set.indicator (Set.Icc t s ×ˢ Set.univ) F := by
        funext p
        by_cases hp : p.1 ∈ Set.Icc t s
        · simp [orientedRestriction, hst, hp]
        · simp [orientedRestriction, hst, hp]
    rw [heq]
    exact
      (hF.indicator
        (measurableSet_Icc.prod MeasurableSet.univ)).neg

/-- Taking a cross-section average commutes with restriction to an oriented
interval in the long coordinate. -/
theorem integral_orientedRestriction_first
    (F : unitInterval × unitInterval → E)
    (s t r : unitInterval) :
    (∫ u,
      orientedRestriction (fun x => F (x, u)) s t r) =
      orientedRestriction (crossSection F) s t r := by
  by_cases hst : s ≤ t
  · by_cases hr : r ∈ Set.Icc s t
    · simp [orientedRestriction, hst, hr, crossSection]
    · simp [orientedRestriction, hst, hr]
  · by_cases hr : r ∈ Set.Icc t s
    · simp only [orientedRestriction, hst, ↓reduceIte,
        Set.indicator_of_mem, hr, Pi.neg_apply]
      rw [integral_neg]
      rfl
    · simp [orientedRestriction, hst, hr]

/-- Fubini turns the coordinatewise FTC into the FTC for cross-section
averages. -/
theorem crossSection_FTC
    (F V : unitInterval × unitInterval → E)
    (hF_fibre : ∀ r, Integrable (fun u => F (r, u)))
    (hV : Integrable V SquareEstimate.squareMeasure)
    (hFTC : ∀ᵐ u, ∀ (s t : unitInterval),
      F (t, u) - F (s, u) =
        ∫ r,
          orientedRestriction (fun x => V (x, u)) s t r) :
    ∀ s t,
      crossSection F t - crossSection F s =
        ∫ r, orientedRestriction (crossSection V) s t r := by
  intro s t
  have hR :=
    orientedRestriction_first_integrable V s t hV
  calc
    crossSection F t - crossSection F s =
        ∫ u, (F (t, u) - F (s, u)) := by
      exact (integral_sub (hF_fibre t) (hF_fibre s)).symm
    _ = ∫ u, ∫ r,
          orientedRestriction (fun x => V (x, u)) s t r := by
      apply integral_congr_ae
      exact hFTC.mono fun u hu => hu s t
    _ = ∫ r, ∫ u,
          orientedRestriction (fun x => V (x, u)) s t r :=
      (integral_integral_swap hR).symm
    _ = ∫ r, orientedRestriction (crossSection V) s t r := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r =>
        integral_orientedRestriction_first V s t r

end CrossSectionAveraging
end SdpBounds
