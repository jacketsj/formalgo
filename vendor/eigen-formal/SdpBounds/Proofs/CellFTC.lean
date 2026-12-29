import SdpBounds.Proofs.LineEstimate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fundamental theorem of calculus on the subtype unit interval

The local energy files integrate on mathlib's probability `unitInterval`.
Ordinary coordinate derivatives are most naturally stated for functions on
`ℝ`.  This file identifies the oriented subtype integral with the usual
interval integral and then imports the standard Banach-valued fundamental
theorem of calculus without leaving an FTC equality as realization data.
-/

open scoped unitInterval

namespace SdpBounds
namespace CellFTC

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

private theorem integral_indicator_unitIcc
    (D : ℝ → E) (s t : unitInterval) (hst : s ≤ t) :
    (∫ r : unitInterval,
        Set.indicator (Set.Icc s t)
          (fun u : unitInterval => D u) r) =
      ∫ x in Set.Icc (s : ℝ) (t : ℝ), D x := by
  let J : Set ℝ := Set.Icc (s : ℝ) (t : ℝ)
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let H : ℝ → E := Set.indicator J D
  have hcomp :
      (fun r : unitInterval => H r) =
        Set.indicator (Set.Icc s t)
          (fun u : unitInterval => D u) := by
    funext r
    by_cases hr : r ∈ Set.Icc s t
    · have hrJ : (r : ℝ) ∈ J := hr
      simp [H, J, hr, hrJ]
    · have hrJ : (r : ℝ) ∉ J := hr
      simp [H, J, hr, hrJ]
  rw [← hcomp]
  rw [unitInterval.measurePreserving_coe.integral_comp
    unitInterval.measurableEmbedding_coe]
  change (∫ x, H x ∂(volume.restrict I)) = _
  rw [integral_indicator measurableSet_Icc]
  have hJI : J ⊆ I := by
    intro x hx
    exact ⟨le_trans (s.2.1) hx.1,
      le_trans hx.2 t.2.2⟩
  rw [Measure.restrict_restrict measurableSet_Icc]
  have hinter : J ∩ I = J := Set.inter_eq_left.mpr hJI
  change
    (∫ x in J ∩ I, D x) = ∫ x in J, D x
  rw [hinter]

/-- Integrating a real-coordinate function after restriction to the
oriented subtype interval is exactly the ordinary interval integral. -/
theorem integral_orientedRestriction_eq_intervalIntegral
    (D : ℝ → E) (s t : unitInterval) :
    (∫ r, LineEstimate.orientedRestriction
        (fun u : unitInterval => D u) s t r) =
      ∫ x in (s : ℝ)..(t : ℝ), D x := by
  by_cases hst : s ≤ t
  · rw [show
      LineEstimate.orientedRestriction
          (fun u : unitInterval => D u) s t =
        Set.indicator (Set.Icc s t)
          (fun u : unitInterval => D u) by
        simp [LineEstimate.orientedRestriction, hst]]
    rw [intervalIntegral.integral_of_le hst]
    rw [← integral_Icc_eq_integral_Ioc]
    exact integral_indicator_unitIcc D s t hst
  · have hts : t ≤ s := le_of_not_ge hst
    rw [show
      LineEstimate.orientedRestriction
          (fun u : unitInterval => D u) s t =
        -Set.indicator (Set.Icc t s)
          (fun u : unitInterval => D u) by
        simp [LineEstimate.orientedRestriction, hst]]
    change
      (∫ r : unitInterval,
        -(Set.indicator (Set.Icc t s)
          (fun u : unitInterval => D u) r)) =
        ∫ x in (s : ℝ)..(t : ℝ), D x
    rw [integral_neg]
    rw [intervalIntegral.integral_of_ge hts]
    rw [← integral_Icc_eq_integral_Ioc]
    congr 1
    exact integral_indicator_unitIcc D t s hts

/-- Integrability after restriction to `unitInterval` is exactly the
interval-integrability fact needed by the ordinary real FTC. -/
theorem intervalIntegrable_of_integrable_unitInterval
    (D : ℝ → E)
    (hD : Integrable (fun u : unitInterval => D u)) :
    IntervalIntegrable D volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le
    (by norm_num : (0 : ℝ) ≤ 1)]
  exact
    (unitInterval.measurePreserving_coe.integrable_comp_emb
      unitInterval.measurableEmbedding_coe).mp hD

/-- A continuous real-coordinate derivative satisfying the usual pointwise
derivative identity gives the exact oriented-`unitInterval` FTC equality
used by all local estimates. -/
theorem sub_eq_integral_orientedRestriction_of_hasDerivAt
    (F D : ℝ → E) (s t : unitInterval)
    (hD : Continuous D)
    (hderiv : ∀ x ∈ Set.uIcc (s : ℝ) (t : ℝ),
      HasDerivAt F (D x) x) :
    F t - F s =
      ∫ r, LineEstimate.orientedRestriction
        (fun u : unitInterval => D u) s t r := by
  rw [integral_orientedRestriction_eq_intervalIntegral]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    hderiv (hD.intervalIntegrable (s : ℝ) (t : ℝ))).symm

/-- The endpoint-continuous, interior-differentiable version of the same
subtype FTC identity.  This is the form needed for polygonal pullbacks:
the map is continuous on the closed cell, its displayed derivative is only
required to be integrable, and differentiability is required only away from
the boundary of the cell. -/
theorem sub_eq_integral_orientedRestriction_of_interior_hasDerivAt
    (F D : ℝ → E) (s t : unitInterval)
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1))
    (hD : IntervalIntegrable D volume 0 1)
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (D x) x) :
    F t - F s =
      ∫ r, LineEstimate.orientedRestriction
        (fun u : unitInterval => D u) s t r := by
  rw [integral_orientedRestriction_eq_intervalIntegral]
  have hs : (s : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le] using s.property
  have ht : (t : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le] using t.property
  have hsubu :
      Set.uIcc (s : ℝ) t ⊆ Set.uIcc (0 : ℝ) 1 :=
    Set.uIcc_subset_uIcc hs ht
  have hsub :
      Set.uIcc (s : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := by
    simpa [Set.uIcc_of_le] using hsubu
  have hopen :
      Set.uIoo (s : ℝ) t ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    exact
      ⟨(le_min s.property.1 t.property.1).trans_lt hx.1,
        hx.2.trans_le (max_le s.property.2 t.property.2)⟩
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (hF.mono hsub)
    (fun x hx => (hderiv x (hopen hx)).hasDerivWithinAt)
    (hD.mono_set hsubu)).symm

/-- A convenience wrapper in which integrability is supplied directly on
the subtype interval used by the cell estimates. -/
theorem sub_eq_integral_orientedRestriction_of_interior_hasDerivAt'
    (F D : ℝ → E) (s t : unitInterval)
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1))
    (hD : Integrable (fun u : unitInterval => D u))
    (hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (D x) x) :
    F t - F s =
      ∫ r, LineEstimate.orientedRestriction
        (fun u : unitInterval => D u) s t r :=
  sub_eq_integral_orientedRestriction_of_interior_hasDerivAt
    F D s t hF (intervalIntegrable_of_integrable_unitInterval D hD)
      hderiv

/-- The endpoint-continuous FTC with two permitted interior break points.

This is the exact regularity of a collar--band--collar strip written in one
normalized rectangle: the surface pullback is continuous at the two glued
seams, is differentiable on each of the three open pieces, and its displayed
derivative is integrable.  Values of the derivative at the two seam lines
do not affect the integral. -/
theorem sub_eq_integral_orientedRestriction_of_interior_hasDerivAt_except_two
    (F D : ℝ → E) (s t : unitInterval)
    (a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) 1))
    (hD : Integrable (fun u : unitInterval => D u))
    (hderiv :
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        x ≠ a → x ≠ b → HasDerivAt F (D x) x) :
    F t - F s =
      ∫ r, LineEstimate.orientedRestriction
        (fun u : unitInterval => D u) s t r := by
  rw [integral_orientedRestriction_eq_intervalIntegral]
  have hD01 :
      IntervalIntegrable D volume 0 1 :=
    intervalIntegrable_of_integrable_unitInterval D hD
  have hint :
      ∀ {l r : ℝ}, l ∈ Set.Icc (0 : ℝ) 1 →
        r ∈ Set.Icc (0 : ℝ) 1 →
        IntervalIntegrable D volume l r := by
    intro l r hl hr
    exact hD01.mono_set (Set.uIcc_subset_uIcc
      (by simpa [Set.uIcc_of_le] using hl)
      (by simpa [Set.uIcc_of_le] using hr))
  have hsegment :
      ∀ {l r : ℝ}, l ∈ Set.Icc (0 : ℝ) 1 →
        r ∈ Set.Icc (0 : ℝ) 1 → l ≤ r →
        (∀ x ∈ Set.Ioo l r, x ≠ a ∧ x ≠ b) →
        F r - F l = ∫ x in l..r, D x := by
    intro l r hl hr hlr havoid
    have hu :
        Set.uIcc l r ⊆ Set.Icc (0 : ℝ) 1 := by
      have :=
        Set.uIcc_subset_uIcc
          (show l ∈ Set.uIcc (0 : ℝ) 1 by
            simpa [Set.uIcc_of_le] using hl)
          (show r ∈ Set.uIcc (0 : ℝ) 1 by
            simpa [Set.uIcc_of_le] using hr)
      simpa [Set.uIcc_of_le] using this
    have hopen :
        Set.Ioo l r ⊆ Set.Ioo (0 : ℝ) 1 := by
      intro x hx
      exact ⟨hl.1.trans_lt hx.1, hx.2.trans_le hr.2⟩
    exact
      (intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (hF.mono hu)
        (fun x hx =>
          (hderiv x (hopen (by simpa [hlr] using hx))
            (havoid x (by simpa [hlr] using hx)).1
            (havoid x (by simpa [hlr] using hx)).2).hasDerivWithinAt)
        (hint hl hr)).symm
  have haI : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ha.le, (hab.trans hb).le⟩
  have hbI : b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(ha.trans hab).le, hb.le⟩
  have h0a :
      F a - F 0 = ∫ x in (0 : ℝ)..a, D x := by
    apply hsegment (by norm_num) haI ha.le
    intro x hx
    exact ⟨ne_of_lt hx.2, ne_of_lt (hx.2.trans hab)⟩
  have habFTC :
      F b - F a = ∫ x in a..b, D x := by
    apply hsegment haI hbI hab.le
    intro x hx
    exact ⟨ne_of_gt hx.1, ne_of_lt hx.2⟩
  have hprimitive :
      ∀ x : unitInterval,
        F x - F 0 = ∫ y in (0 : ℝ)..(x : ℝ), D y := by
    intro x
    by_cases hxa : (x : ℝ) ≤ a
    · apply hsegment (by norm_num) x.property
        (by exact x.property.1)
      intro y hy
      exact
        ⟨ne_of_lt (hy.2.trans_le hxa),
          ne_of_lt (lt_trans (hy.2.trans_le hxa) hab)⟩
    · have hax : a ≤ (x : ℝ) := le_of_not_ge hxa
      by_cases hxb : (x : ℝ) ≤ b
      · have haxFTC :
            F x - F a = ∫ y in a..(x : ℝ), D y := by
          apply hsegment haI x.property hax
          intro y hy
          exact
            ⟨ne_of_gt hy.1,
              ne_of_lt (hy.2.trans_le hxb)⟩
        calc
          F x - F 0 = (F a - F 0) + (F x - F a) := by abel
          _ = (∫ y in (0 : ℝ)..a, D y) +
              ∫ y in a..(x : ℝ), D y := by rw [h0a, haxFTC]
          _ = ∫ y in (0 : ℝ)..(x : ℝ), D y :=
            intervalIntegral.integral_add_adjacent_intervals
              (hint (by norm_num) haI) (hint haI x.property)
      · have hbx : b ≤ (x : ℝ) := le_of_not_ge hxb
        have hbxFTC :
            F x - F b = ∫ y in b..(x : ℝ), D y := by
          apply hsegment hbI x.property hbx
          intro y hy
          exact
            ⟨ne_of_gt (hab.trans hy.1),
              ne_of_gt hy.1⟩
        calc
          F x - F 0 =
              (F a - F 0) + (F b - F a) + (F x - F b) := by
                abel
          _ = (∫ y in (0 : ℝ)..a, D y) +
                (∫ y in a..b, D y) +
                  ∫ y in b..(x : ℝ), D y := by
                rw [h0a, habFTC, hbxFTC]
          _ = (∫ y in (0 : ℝ)..b, D y) +
                  ∫ y in b..(x : ℝ), D y := by
                rw [intervalIntegral.integral_add_adjacent_intervals
                  (hint (by norm_num) haI) (hint haI hbI)]
          _ = ∫ y in (0 : ℝ)..(x : ℝ), D y :=
            intervalIntegral.integral_add_adjacent_intervals
              (hint (by norm_num) hbI) (hint hbI x.property)
  rw [show F t - F s =
      (F t - F 0) - (F s - F 0) by abel,
    hprimitive t, hprimitive s]
  have hadd :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint (l := (0 : ℝ)) (r := (s : ℝ))
        (by norm_num) s.property)
      (hint (l := (s : ℝ)) (r := (t : ℝ))
        s.property t.property)
  rw [← hadd]
  abel

end CellFTC
end SdpBounds
