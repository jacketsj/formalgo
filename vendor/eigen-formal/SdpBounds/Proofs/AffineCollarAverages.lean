import SdpBounds.Proofs.BandEndMeasures
import SdpBounds.Proofs.SquareEstimate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact affine changes of variables for ribbon collars

The first and last sixths of the normalized long strip parameterize the
physical quarter-unit collars in the incident vertex squares.  This file
records the corresponding Bochner-integral identities with every
normalizing factor visible.

These statements are independent of the polygonal quotient.  They are the
measure-theoretic part of the assertion that the square-side and band-side
collar averages agree.
-/

open scoped unitInterval ENNReal

namespace SdpBounds
namespace AffineCollarAverages

open MeasureTheory Set
open BandEndMeasures

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Restricting Lebesgue integration to an interval inside `unitInterval`
and then coercing to `ℝ` gives the literal real interval integral. -/
theorem setIntegral_unitInterval_Ico
    (F : ℝ → E) (a b : unitInterval) :
    (∫ x : unitInterval in Set.Ico a b, F x) =
      ∫ x : ℝ in Set.Ico (a : ℝ) (b : ℝ), F x := by
  rw [← integral_Icc_eq_integral_Ico,
    ← integral_Icc_eq_integral_Ico]
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let J : Set ℝ := Set.Icc (a : ℝ) (b : ℝ)
  let H : ℝ → E := Set.indicator J F
  have hcomp :
      (fun x : unitInterval => H x) =
        Set.indicator (Set.Icc a b)
          (fun x : unitInterval => F x) := by
    funext x
    by_cases hx : x ∈ Set.Icc a b
    · have hxJ : (x : ℝ) ∈ J := hx
      simp [H, J, hx, hxJ]
    · have hxJ : (x : ℝ) ∉ J := hx
      simp [H, J, hx, hxJ]
  rw [← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Icc, ← hcomp]
  rw [unitInterval.measurePreserving_coe.integral_comp
    unitInterval.measurableEmbedding_coe]
  change
    (∫ x, Set.indicator J F x ∂(volume.restrict I)) =
      ∫ x, Set.indicator J F x
  rw [integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc]
  have hJI : J ⊆ I := by
    intro x hx
    exact ⟨le_trans a.property.1 hx.1,
      le_trans hx.2 b.property.2⟩
  rw [Measure.restrict_restrict measurableSet_Icc]
  have hinter : J ∩ I = J := Set.inter_eq_left.mpr hJI
  change (∫ x in J ∩ I, F x) = ∫ x in J, F x
  rw [hinter]

/-- Full integration on `unitInterval` is integration over the real unit
interval. -/
theorem integral_unitInterval
    (F : ℝ → E) :
    (∫ x : unitInterval, F x) =
      ∫ x : ℝ in Set.Ico 0 1, F x := by
  calc
    (∫ x : unitInterval, F x) =
        ∫ x : unitInterval in
          Set.Ico (0 : unitInterval) (1 : unitInterval), F x := by
      have hI :
          Set.Icc (0 : unitInterval) (1 : unitInterval) =
            Set.univ := by
        ext x
        simp only [Set.mem_Icc, Set.mem_univ, iff_true]
        exact x.property
      rw [← integral_Icc_eq_integral_Ico]
      rw [hI, setIntegral_univ]
    _ = ∫ x : ℝ in Set.Ico 0 1, F x :=
      setIntegral_unitInterval_Ico F
        (0 : unitInterval) (1 : unitInterval)

/-- The scalar multiple in `BandEndMeasures.leftEndMeasure` is exactly a
factor of six in a Bochner integral. -/
theorem integral_leftEndMeasure
    (F : unitInterval → E) :
    (∫ r, F r ∂leftEndMeasure) =
      (6 : ℝ) • ∫ r in Set.Ico (0 : unitInterval) oneSixth,
        F r ∂(volume : Measure unitInterval) := by
  simp [leftEndMeasure]

/-- The analogous expansion at the target end. -/
theorem integral_rightEndMeasure
    (F : unitInterval → E) :
    (∫ r, F r ∂rightEndMeasure) =
      (6 : ℝ) • ∫ r in Set.Ico fiveSixths (1 : unitInterval),
        F r ∂(volume : Measure unitInterval) := by
  simp [rightEndMeasure]

/-- For increasing real endpoints, an `Ico` set integral is the ordinary
oriented interval integral. -/
theorem setIntegral_Ico_eq_intervalIntegral
    (F : ℝ → E) {a b : ℝ} (hab : a ≤ b) :
    (∫ x : ℝ in Set.Ico a b, F x) = ∫ x in a..b, F x := by
  rw [intervalIntegral.integral_of_le hab,
    integral_Ico_eq_integral_Ioc]

/-- Affine rescaling of the transverse unit coordinate to a physical
interval of positive width. -/
theorem width_smul_integral_affine
    (F : ℝ → E) (s w : ℝ) (hw : 0 < w) :
    w • (∫ u : unitInterval, F (s + w * (u : ℝ))) =
      ∫ x : ℝ in s..(s + w), F x := by
  rw [integral_unitInterval (fun x => F (s + w * x))]
  rw [setIntegral_Ico_eq_intervalIntegral _ (by norm_num :
    (0 : ℝ) ≤ 1)]
  convert
    intervalIntegral.smul_integral_comp_add_mul
      (f := F) (a := (0 : ℝ)) (b := 1) w s using 1 <;>
    ring_nf

/-- Reversing the transverse coordinate has the same positive Jacobian
after the interval orientation is reversed as well. -/
theorem width_smul_integral_affine_reversed
    (F : ℝ → E) (s w : ℝ) (hw : 0 < w) :
    w • (∫ u : unitInterval, F (s + w * (1 - (u : ℝ)))) =
      ∫ x : ℝ in s..(s + w), F x := by
  rw [integral_unitInterval
    (fun x => F (s + w * (1 - x)))]
  rw [setIntegral_Ico_eq_intervalIntegral _ (by norm_num :
    (0 : ℝ) ≤ 1)]
  convert
    intervalIntegral.smul_integral_comp_sub_mul
      (f := F) (a := (0 : ℝ)) (b := 1) w (s + w) using 1 <;>
    ring_nf

/-- The first sixth of the normalized strip is the physical depth interval
`[0,1/4]`, traversed inward-to-boundary. -/
theorem threeHalves_smul_integral_sourceDepth
    (F : ℝ → E) :
    (3 / 2 : ℝ) •
        (∫ r in Set.Ico (0 : unitInterval) oneSixth,
          F (1 / 4 - (3 / 2) * (r : ℝ))) =
      ∫ y : ℝ in (0 : ℝ)..(1 / 4), F y := by
  rw [setIntegral_unitInterval_Ico
    (fun x => F (1 / 4 - (3 / 2) * x))
    (0 : unitInterval) oneSixth]
  change
    (3 / 2 : ℝ) •
        (∫ x : ℝ in Set.Ico 0 (1 / 6),
          F (1 / 4 - (3 / 2) * x)) =
      ∫ y : ℝ in (0 : ℝ)..(1 / 4), F y
  rw [setIntegral_Ico_eq_intervalIntegral _ (by norm_num :
    (0 : ℝ) ≤ (1 / 6))]
  convert
    intervalIntegral.smul_integral_comp_sub_mul
      (f := F) (a := (0 : ℝ)) (b := (1 / 6))
        (3 / 2 : ℝ) (1 / 4) using 1 <;>
    norm_num

/-- The last sixth traverses the target depth interval
`[0,1/4]` boundary-to-inward. -/
theorem threeHalves_smul_integral_targetDepth
    (F : ℝ → E) :
    (3 / 2 : ℝ) •
        (∫ r in Set.Ico fiveSixths (1 : unitInterval),
          F ((3 / 2) * (r : ℝ) - 5 / 4)) =
      ∫ y : ℝ in (0 : ℝ)..(1 / 4), F y := by
  rw [setIntegral_unitInterval_Ico
    (fun x => F ((3 / 2) * x - 5 / 4))
    fiveSixths (1 : unitInterval)]
  change
    (3 / 2 : ℝ) •
        (∫ x : ℝ in Set.Ico (5 / 6) 1,
          F ((3 / 2) * x - 5 / 4)) =
      ∫ y : ℝ in (0 : ℝ)..(1 / 4), F y
  rw [setIntegral_Ico_eq_intervalIntegral _ (by norm_num :
    (5 / 6 : ℝ) ≤ 1)]
  convert
    intervalIntegral.smul_integral_comp_mul_sub
      (f := F) (a := (5 / 6 : ℝ)) (b := 1)
        (3 / 2 : ℝ) (5 / 4) using 1 <;>
    norm_num

/-- The rectangle in real square coordinates occupied by a collar of width
`w` beginning at horizontal coordinate `s`. -/
def collarRectangle (s w : ℝ) : Set (ℝ × ℝ) :=
  Set.Ico s (s + w) ×ˢ Set.Ico 0 (1 / 4)

/-- Exact area of a positive-width collar rectangle. -/
theorem collarRectangle_measureReal
    (s w : ℝ) (hw : 0 < w) :
    ((volume : Measure ℝ).prod volume).real
        (collarRectangle s w) = w / 4 := by
  unfold collarRectangle
  rw [MeasureTheory.measureReal_prod_prod]
  simp only [measureReal_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (le_add_of_nonneg_right hw.le)),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4 - 0)]
  ring

/-- A continuous function is integrable on every finite collar rectangle. -/
theorem integrableOn_collarRectangle
    (F : ℝ × ℝ → E) (hF : Continuous F)
    (s w : ℝ) (hw : 0 < w) :
    IntegrableOn F (collarRectangle s w)
      ((volume : Measure ℝ).prod volume) := by
  apply
    (hF.integrableOn_Icc :
      IntegrableOn F
        (Set.Icc (s, 0) (s + w, 1 / 4))
        ((volume : Measure ℝ).prod volume)).mono_set
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨⟨hx.1, hy.1⟩, hx.2.le, hy.2.le⟩

/-- Iterated integration in the order `depth, transverse coordinate`
equals integration on the literal collar rectangle. -/
theorem integral_depth_transverse_eq_collarRectangle
    (F : ℝ × ℝ → E) (hF : Continuous F)
    (s w : ℝ) (hw : 0 < w) :
    (∫ y : ℝ in Set.Ico 0 (1 / 4),
        ∫ x : ℝ in Set.Ico s (s + w), F (x, y)) =
      ∫ p : ℝ × ℝ in collarRectangle s w, F p
        ∂((volume : Measure ℝ).prod volume) := by
  let T : ℝ × ℝ → E := fun p => F p.swap
  have hT : Continuous T :=
    hF.comp (by fun_prop)
  have hTint :
      IntegrableOn T
        (Set.Ico 0 (1 / 4) ×ˢ Set.Ico s (s + w))
        ((volume : Measure ℝ).prod volume) := by
    apply
      (hT.integrableOn_Icc :
        IntegrableOn T
          (Set.Icc (0, s) (1 / 4, s + w))
          ((volume : Measure ℝ).prod volume)).mono_set
    rintro ⟨y, x⟩ ⟨hy, hx⟩
    exact ⟨⟨hy.1, hx.1⟩, hy.2.le, hx.2.le⟩
  calc
    (∫ y : ℝ in Set.Ico 0 (1 / 4),
        ∫ x : ℝ in Set.Ico s (s + w), F (x, y)) =
        ∫ p : ℝ × ℝ in
          Set.Ico 0 (1 / 4) ×ˢ Set.Ico s (s + w),
          T p ∂((volume : Measure ℝ).prod volume) := by
      symm
      exact MeasureTheory.setIntegral_prod T hTint
    _ = ∫ p : ℝ × ℝ in collarRectangle s w, F p
          ∂((volume : Measure ℝ).prod volume) := by
      exact MeasureTheory.setIntegral_prod_swap
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (Set.Ico s (s + w)) (Set.Ico 0 (1 / 4)) F

/-- The source sixth of the normalized strip has exactly the normalized
area measure of the corresponding vertex-square collar. -/
theorem sourceParameterAverage_eq_setAverage
    (F : ℝ × ℝ → E) (hF : Continuous F)
    (s w : ℝ) (hw : 0 < w) :
    (∫ r : unitInterval,
        (∫ u : unitInterval,
          F (s + w * (u : ℝ),
            1 / 4 - (3 / 2) * (r : ℝ))
        ∂(volume : Measure unitInterval))
      ∂leftEndMeasure) =
      ⨍ p in collarRectangle s w, F p
        ∂((volume : Measure ℝ).prod volume) := by
  let K : ℝ → E :=
    fun y => ∫ u : unitInterval,
      F (s + w * (u : ℝ), y)
  let R : E :=
    ∫ r in Set.Ico (0 : unitInterval) oneSixth,
      K (1 / 4 - (3 / 2) * (r : ℝ))
  have hdepth :
      (3 / 2 : ℝ) • R =
        ∫ y : ℝ in (0 : ℝ)..(1 / 4), K y :=
    threeHalves_smul_integral_sourceDepth K
  have hwidth (y : ℝ) :
      w • K y =
        ∫ x : ℝ in Set.Ico s (s + w), F (x, y) := by
    rw [setIntegral_Ico_eq_intervalIntegral
      (fun x => F (x, y)) (a := s) (b := s + w)
      (le_add_of_nonneg_right hw.le)]
    exact width_smul_integral_affine
      (fun x => F (x, y)) s w hw
  have hinner :
      w • (∫ y : ℝ in Set.Ico 0 (1 / 4), K y) =
        ∫ y : ℝ in Set.Ico 0 (1 / 4),
          ∫ x : ℝ in Set.Ico s (s + w), F (x, y) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    exact hwidth y
  have hw0 : w ≠ 0 := hw.ne'
  have hscaled :
      (4 : ℝ) •
          (∫ y : ℝ in Set.Ico 0 (1 / 4), K y) =
        (4 / w : ℝ) •
          (∫ y : ℝ in Set.Ico 0 (1 / 4),
            ∫ x : ℝ in Set.Ico s (s + w), F (x, y)) := by
    rw [← hinner, smul_smul]
    congr 1
    field_simp
  rw [integral_leftEndMeasure]
  change (6 : ℝ) • R = _
  rw [setAverage_eq, collarRectangle_measureReal s w hw]
  have hinv : (w / 4)⁻¹ = 4 / w := by
    field_simp
  rw [hinv]
  calc
    (6 : ℝ) • R =
        (4 : ℝ) • ((3 / 2 : ℝ) • R) := by
      rw [smul_smul]
      norm_num
    _ = (4 : ℝ) •
        (∫ y : ℝ in (0 : ℝ)..(1 / 4), K y) := by
      rw [hdepth]
    _ = (4 : ℝ) •
        (∫ y : ℝ in Set.Ico 0 (1 / 4), K y) := by
      rw [setIntegral_Ico_eq_intervalIntegral _ (by norm_num :
        (0 : ℝ) ≤ 1 / 4)]
    _ = (4 / w : ℝ) •
        (∫ y : ℝ in Set.Ico 0 (1 / 4),
          ∫ x : ℝ in Set.Ico s (s + w), F (x, y)) :=
      hscaled
    _ = (4 / w : ℝ) •
        (∫ p : ℝ × ℝ in collarRectangle s w, F p
          ∂((volume : Measure ℝ).prod volume)) := by
      rw [integral_depth_transverse_eq_collarRectangle F hF s w hw]

/-- The reversed target transverse coordinate and the last strip sixth
give the same normalized collar average. -/
theorem targetParameterAverage_eq_setAverage
    (F : ℝ × ℝ → E) (hF : Continuous F)
    (s w : ℝ) (hw : 0 < w) :
    (∫ r : unitInterval,
        (∫ u : unitInterval,
          F (s + w * (1 - (u : ℝ)),
            (3 / 2) * (r : ℝ) - 5 / 4)
        ∂(volume : Measure unitInterval))
      ∂rightEndMeasure) =
      ⨍ p in collarRectangle s w, F p
        ∂((volume : Measure ℝ).prod volume) := by
  let K : ℝ → E :=
    fun y => ∫ u : unitInterval,
      F (s + w * (1 - (u : ℝ)), y)
  let R : E :=
    ∫ r in Set.Ico fiveSixths (1 : unitInterval),
      K ((3 / 2) * (r : ℝ) - 5 / 4)
  have hdepth :
      (3 / 2 : ℝ) • R =
        ∫ y : ℝ in (0 : ℝ)..(1 / 4), K y :=
    threeHalves_smul_integral_targetDepth K
  have hwidth (y : ℝ) :
      w • K y =
        ∫ x : ℝ in Set.Ico s (s + w), F (x, y) := by
    rw [setIntegral_Ico_eq_intervalIntegral
      (fun x => F (x, y)) (a := s) (b := s + w)
      (le_add_of_nonneg_right hw.le)]
    exact width_smul_integral_affine_reversed
      (fun x => F (x, y)) s w hw
  have hinner :
      w • (∫ y : ℝ in Set.Ico 0 (1 / 4), K y) =
        ∫ y : ℝ in Set.Ico 0 (1 / 4),
          ∫ x : ℝ in Set.Ico s (s + w), F (x, y) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    exact hwidth y
  have hw0 : w ≠ 0 := hw.ne'
  have hscaled :
      (4 : ℝ) •
          (∫ y : ℝ in Set.Ico 0 (1 / 4), K y) =
        (4 / w : ℝ) •
          (∫ y : ℝ in Set.Ico 0 (1 / 4),
            ∫ x : ℝ in Set.Ico s (s + w), F (x, y)) := by
    rw [← hinner, smul_smul]
    congr 1
    field_simp
  rw [integral_rightEndMeasure]
  change (6 : ℝ) • R = _
  rw [setAverage_eq, collarRectangle_measureReal s w hw]
  have hinv : (w / 4)⁻¹ = 4 / w := by
    field_simp
  rw [hinv]
  calc
    (6 : ℝ) • R =
        (4 : ℝ) • ((3 / 2 : ℝ) • R) := by
      rw [smul_smul]
      norm_num
    _ = (4 : ℝ) •
        (∫ y : ℝ in (0 : ℝ)..(1 / 4), K y) := by
      rw [hdepth]
    _ = (4 : ℝ) •
        (∫ y : ℝ in Set.Ico 0 (1 / 4), K y) := by
      rw [setIntegral_Ico_eq_intervalIntegral _ (by norm_num :
        (0 : ℝ) ≤ 1 / 4)]
    _ = (4 / w : ℝ) •
        (∫ y : ℝ in Set.Ico 0 (1 / 4),
          ∫ x : ℝ in Set.Ico s (s + w), F (x, y)) :=
      hscaled
    _ = (4 / w : ℝ) •
        (∫ p : ℝ × ℝ in collarRectangle s w, F p
          ∂((volume : Measure ℝ).prod volume)) := by
      rw [integral_depth_transverse_eq_collarRectangle F hF s w hw]

end AffineCollarAverages
end SdpBounds
