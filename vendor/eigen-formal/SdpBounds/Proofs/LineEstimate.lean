import SdpBounds.Proofs.AverageVariance
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# The one-dimensional estimate used on squares and bands

This is the fundamental-theorem-of-calculus plus Cauchy--Schwarz step in
Lemma 3.2.  Cauchy--Schwarz is expressed as Jensen's inequality for squared
norm on the probability space `[0,1]`.
-/

open scoped unitInterval

namespace SdpBounds
namespace LineEstimate

open Multigraph MeasureTheory Set
open AverageVariance

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The derivative restricted to the oriented interval from `s` to `t`. -/
noncomputable def orientedRestriction
    (D : unitInterval → E) (s t : unitInterval) :
    unitInterval → E :=
  if s ≤ t then
    Set.indicator (Set.Icc s t) D
  else
    -Set.indicator (Set.Icc t s) D

theorem orientedRestriction_integrable
    (D : unitInterval → E) (s t : unitInterval)
    (hD : Integrable D) :
    Integrable (orientedRestriction D s t) := by
  unfold orientedRestriction
  split_ifs
  · exact hD.indicator measurableSet_Icc
  · exact (hD.indicator measurableSet_Icc).neg

theorem normSq_orientedRestriction_integrable
    (D : unitInterval → E) (s t : unitInterval)
    (hD : Integrable (fun r => normSq (D r))) :
    Integrable (fun r => normSq (orientedRestriction D s t r)) := by
  by_cases hst : s ≤ t
  · rw [show orientedRestriction D s t =
      Set.indicator (Set.Icc s t) D by simp [orientedRestriction, hst]]
    have heq :
        (fun r => normSq (Set.indicator (Set.Icc s t) D r)) =
          Set.indicator (Set.Icc s t) (fun r => normSq (D r)) := by
      funext r
      by_cases hr : r ∈ Set.Icc s t <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hr, normSq]
    rw [heq]
    exact hD.indicator measurableSet_Icc
  · rw [show orientedRestriction D s t =
      -Set.indicator (Set.Icc t s) D by simp [orientedRestriction, hst]]
    have heq :
        (fun r => normSq ((-Set.indicator (Set.Icc t s) D) r)) =
          Set.indicator (Set.Icc t s) (fun r => normSq (D r)) := by
      funext r
      by_cases hr : r ∈ Set.Icc t s <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hr, normSq]
    rw [heq]
    exact hD.indicator measurableSet_Icc

theorem normSq_orientedRestriction_le
    (D : unitInterval → E) (s t r : unitInterval) :
    normSq (orientedRestriction D s t r) ≤ normSq (D r) := by
  unfold orientedRestriction
  by_cases hst : s ≤ t
  · rw [if_pos hst]
    by_cases hr : r ∈ Set.Icc s t <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hr, normSq]
  · rw [if_neg hst]
    by_cases hr : r ∈ Set.Icc t s <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hr, normSq]

/-- If the difference of endpoint values is the integral of the oriented
derivative, then its squared norm is bounded by the full `[0,1]` derivative
energy. -/
theorem normSq_sub_le_integral_normSq
    (F D : unitInterval → E) (s t : unitInterval)
    (hD : Integrable D)
    (hDsq : Integrable (fun r => normSq (D r)))
    (hFTC :
      F t - F s =
        ∫ r, orientedRestriction D s t r) :
    normSq (F t - F s) ≤
      ∫ r, normSq (D r) := by
  have hR := orientedRestriction_integrable D s t hD
  have hRsq :=
    normSq_orientedRestriction_integrable D s t hDsq
  rw [hFTC]
  calc
    normSq (∫ r, orientedRestriction D s t r)
        ≤ ∫ r, normSq (orientedRestriction D s t r) :=
      normSq_integral_le_integral_normSq
        (volume : Measure unitInterval)
        (orientedRestriction D s t) hR hRsq
    _ ≤ ∫ r, normSq (D r) := by
      exact integral_mono hRsq hDsq fun r =>
        normSq_orientedRestriction_le D s t r

end LineEstimate
end SdpBounds
