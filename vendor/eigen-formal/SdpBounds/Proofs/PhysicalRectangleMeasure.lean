import SdpBounds.Proofs.PlanarCellMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Exact Lebesgue transport for normalized physical rectangles

The edge strip uses

`x = x₀ + length * r`, `y = width * u`.

This file proves the corresponding measure-preserving statement with the
Jacobian placed on the source measure, and then gives the exact `lintegral`
formula used by the strip energy calculation.
-/

open scoped ENNReal unitInterval

namespace SdpBounds
namespace PhysicalRectangleMeasure

open MeasureTheory Set

/-- Closed complex rectangle with positive side lengths. -/
def closedRectangle (x₀ length width : ℝ) : Set ℂ :=
  {z | z.re ∈ Set.Icc x₀ (x₀ + length) ∧
    z.im ∈ Set.Icc 0 width}

/-- Strict complex rectangle. -/
def openRectangle (x₀ length width : ℝ) : Set ℂ :=
  {z | z.re ∈ Set.Ioo x₀ (x₀ + length) ∧
    z.im ∈ Set.Ioo 0 width}

/-- Diagonal affine map from normalized complex coordinates. -/
noncomputable def affine
    (x₀ length width : ℝ) (z : ℂ) : ℂ :=
  ⟨x₀ + length * z.re, width * z.im⟩

theorem isOpen_openRectangle (x₀ length width : ℝ) :
    IsOpen (openRectangle x₀ length width) := by
  exact
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))

theorem measurableSet_closedRectangle (x₀ length width : ℝ) :
    MeasurableSet (closedRectangle x₀ length width) := by
  exact
    ((measurableSet_le measurable_const Complex.measurable_re).inter
      (measurableSet_le Complex.measurable_re measurable_const)).inter
      ((measurableSet_le measurable_const Complex.measurable_im).inter
        (measurableSet_le Complex.measurable_im measurable_const))

theorem openRectangle_subset_closedRectangle
    (x₀ length width : ℝ) :
    openRectangle x₀ length width ⊆
      closedRectangle x₀ length width := by
  intro z hz
  exact ⟨⟨hz.1.1.le, hz.1.2.le⟩,
    ⟨hz.2.1.le, hz.2.2.le⟩⟩

private theorem measurePreserving_affineReal
    (x₀ scale : ℝ) (hscale : 0 < scale) :
    MeasurePreserving (fun x : ℝ => x₀ + scale * x)
      (ENNReal.ofReal scale • (volume : Measure ℝ))
      volume := by
  have hmul :
      MeasurePreserving (fun x : ℝ => scale * x)
        (ENNReal.ofReal scale • (volume : Measure ℝ))
        volume := by
    refine ⟨measurable_const_mul scale, ?_⟩
    simpa only [Measure.map_smul, abs_of_pos hscale] using
      Real.smul_map_volume_mul_left hscale.ne'
  exact (measurePreserving_add_left volume x₀).comp hmul

private noncomputable def affineRealEquiv
    (x₀ scale : ℝ) (hscale : 0 < scale) : ℝ ≃ᵐ ℝ :=
  (Homeomorph.mulLeft₀ scale hscale.ne').toMeasurableEquiv.trans
    (Homeomorph.addLeft x₀).toMeasurableEquiv

@[simp] private theorem affineRealEquiv_apply
    (x₀ scale : ℝ) (hscale : 0 < scale) (x : ℝ) :
    affineRealEquiv x₀ scale hscale x = x₀ + scale * x :=
  rfl

private noncomputable def affineEquiv
    (x₀ length width : ℝ)
    (hlength : 0 < length) (hwidth : 0 < width) :
    ℂ ≃ᵐ ℂ :=
  Complex.measurableEquivRealProd.trans
    ((affineRealEquiv x₀ length hlength).prodCongr
      (affineRealEquiv 0 width hwidth) |>.trans
        Complex.measurableEquivRealProd.symm)

@[simp] private theorem affineEquiv_apply
    (x₀ length width : ℝ)
    (hlength : 0 < length) (hwidth : 0 < width)
    (z : ℂ) :
    affineEquiv x₀ length width hlength hwidth z =
      affine x₀ length width z := by
  unfold affineEquiv affineRealEquiv affine
  unfold MeasurableEquiv.trans MeasurableEquiv.prodCongr
    Homeomorph.toMeasurableEquiv
  apply Complex.ext
  · simp
  · simp

/-- The affine rectangle map sends Jacobian-scaled complex Lebesgue measure
to ordinary complex Lebesgue measure. -/
theorem measurePreserving_affine
    (x₀ length width : ℝ)
    (hlength : 0 < length) (hwidth : 0 < width) :
    MeasurePreserving (affine x₀ length width)
      (ENNReal.ofReal (length * width) • (volume : Measure ℂ))
      volume := by
  have hx := measurePreserving_affineReal x₀ length hlength
  have hy := measurePreserving_affineReal 0 width hwidth
  have hprod := hx.prod hy
  have hsource :
      (ENNReal.ofReal length • (volume : Measure ℝ)).prod
          (ENNReal.ofReal width • (volume : Measure ℝ)) =
        ENNReal.ofReal (length * width) •
          ((volume : Measure ℝ).prod volume) := by
    rw [Measure.prod_smul_right, Measure.prod_smul_left, smul_smul]
    rw [ENNReal.ofReal_mul hlength.le]
    congr 1
    exact mul_comm _ _
  rw [hsource] at hprod
  have hcomplex₁ :=
    Complex.volume_preserving_equiv_real_prod.smul_measure
      (ENNReal.ofReal (length * width))
  have hcomplex₂ :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hcomp := hcomplex₂.comp (hprod.comp hcomplex₁)
  have hfeq :
      ((Complex.measurableEquivRealProd.symm : ℝ × ℝ → ℂ) ∘
        (Prod.map (fun t : ℝ => x₀ + length * t) (fun t : ℝ => 0 + width * t) ∘
          (Complex.measurableEquivRealProd : ℂ → ℝ × ℝ))) =
        affine x₀ length width := by
    funext z
    apply Complex.ext <;> simp [affine]
  rw [← hfeq]
  exact hcomp

private theorem preimage_closedRectangle
    (x₀ length width : ℝ)
    (hlength : 0 < length) (hwidth : 0 < width) :
    affine x₀ length width ⁻¹'
        closedRectangle x₀ length width =
      PlanarCellMeasure.closedUnitSquare := by
  ext z
  simp only [mem_preimage, closedRectangle,
    PlanarCellMeasure.closedUnitSquare, mem_setOf_eq, affine]
  constructor
  · intro hz
    rcases hz with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
    have hlower : 0 ≤ length * z.re := by linarith
    have hupper : length * z.re ≤ length * 1 := by
      simpa only [mul_one] using (show length * z.re ≤ length by
        linarith)
    have hwupper : width * z.im ≤ width * 1 := by
      simpa only [mul_one] using hy₁
    exact
      ⟨⟨(mul_nonneg_iff_of_pos_left hlength).mp hlower,
          le_of_mul_le_mul_left hupper hlength⟩,
        ⟨(mul_nonneg_iff_of_pos_left hwidth).mp hy₀,
          le_of_mul_le_mul_left hwupper hwidth⟩⟩
  · intro hz
    rcases hz with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
    constructor
    · constructor
      · have := mul_nonneg hlength.le hx₀
        linarith
      · have := mul_le_mul_of_nonneg_left hx₁ hlength.le
        simp only [mul_one] at this
        linarith
    · exact
        ⟨mul_nonneg hwidth.le hy₀,
          by
            have := mul_le_mul_of_nonneg_left hy₁ hwidth.le
            simpa only [mul_one] using this
            ⟩

theorem preimage_openRectangle
    (x₀ length width : ℝ)
    (hlength : 0 < length) (hwidth : 0 < width) :
    affine x₀ length width ⁻¹'
        openRectangle x₀ length width =
      PlanarCellMeasure.openUnitSquare := by
  ext z
  simp only [mem_preimage, openRectangle,
    PlanarCellMeasure.openUnitSquare, mem_setOf_eq, affine]
  constructor
  · intro hz
    rcases hz with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
    have hlower : 0 < length * z.re := by linarith
    have hupper : length * z.re < length * 1 := by
      simpa only [mul_one] using (show length * z.re < length by
        linarith)
    have hwupper : width * z.im < width * 1 := by
      simpa only [mul_one] using hy₁
    have hzre₀ : 0 < z.re := by
      apply lt_of_mul_lt_mul_left
        (show length * 0 < length * z.re by
          simpa only [mul_zero] using hlower)
      exact hlength.le
    have hzim₀ : 0 < z.im := by
      apply lt_of_mul_lt_mul_left
        (show width * 0 < width * z.im by
          simpa only [mul_zero] using hy₀)
      exact hwidth.le
    exact
      ⟨⟨hzre₀,
          lt_of_mul_lt_mul_left hupper hlength.le⟩,
        ⟨hzim₀,
          lt_of_mul_lt_mul_left hwupper hwidth.le⟩⟩
  · intro hz
    rcases hz with ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
    constructor
    · constructor
      · have := mul_lt_mul_of_pos_left hx₀ hlength
        simp only [mul_zero] at this
        linarith
      · have := mul_lt_mul_of_pos_left hx₁ hlength
        simp only [mul_one] at this
        linarith
    · constructor
      · have := mul_lt_mul_of_pos_left hy₀ hwidth
        simpa only [mul_zero] using this
      · have := mul_lt_mul_of_pos_left hy₁ hwidth
        simpa only [mul_one] using this

/-- Exact measure transport from the subtype unit square to the closed
physical rectangle. -/
theorem measurePreserving_normalizedAffine
    (x₀ length width : ℝ)
    (hlength : 0 < length) (hwidth : 0 < width) :
    MeasurePreserving
      (fun p : unitInterval × unitInterval =>
        affine x₀ length width
          (PlanarCellMeasure.unitSquareComplex p))
      (ENNReal.ofReal (length * width) •
        SquareEstimate.squareMeasure)
      ((volume : Measure ℂ).restrict
        (closedRectangle x₀ length width)) := by
  have haff :=
    (measurePreserving_affine x₀ length width hlength hwidth)
      |>.restrict_preimage_emb
        (by
          have heq :
              (affineEquiv x₀ length width hlength hwidth :
                ℂ → ℂ) = affine x₀ length width :=
            funext (affineEquiv_apply x₀ length width
              hlength hwidth)
          rw [← heq]
          exact
            (affineEquiv x₀ length width hlength hwidth)
              |>.measurableEmbedding)
        (closedRectangle x₀ length width)
  have haff' :
      MeasurePreserving (affine x₀ length width)
        (ENNReal.ofReal (length * width) •
          (volume : Measure ℂ).restrict
            PlanarCellMeasure.closedUnitSquare)
        ((volume : Measure ℂ).restrict
          (closedRectangle x₀ length width)) := by
    simpa only [preimage_closedRectangle x₀ length width
      hlength hwidth, Measure.restrict_smul] using haff
  have hunit :=
    PlanarCellMeasure.measurePreserving_unitSquareComplex
      |>.smul_measure (ENNReal.ofReal (length * width))
  have hcomp := haff'.comp hunit
  simpa only [Function.comp_def] using hcomp

/-- Exact Jacobian formula for a function supported on the strict physical
rectangle.  Boundary values never enter. -/
theorem jacobian_mul_lintegral
    (x₀ length width : ℝ)
    (hlength : 0 < length) (hwidth : 0 < width)
    (f : ℂ → ℝ≥0∞) :
    ENNReal.ofReal (length * width) *
        (∫⁻ p : unitInterval × unitInterval,
          PlanarCellMeasure.interiorRestriction
            (fun z => f (affine x₀ length width z)) p
          ∂SquareEstimate.squareMeasure) =
      ∫⁻ z in openRectangle x₀ length width, f z := by
  classical
  let g : ℂ → ℝ≥0∞ :=
    (openRectangle x₀ length width).indicator f
  have htransport :=
    (measurePreserving_normalizedAffine
      x₀ length width hlength hwidth)
      |>.lintegral_comp_emb
        (by
          have heq :
              (affineEquiv x₀ length width hlength hwidth :
                ℂ → ℂ) = affine x₀ length width :=
            funext (affineEquiv_apply x₀ length width
              hlength hwidth)
          rw [← heq]
          exact
            (affineEquiv x₀ length width hlength hwidth
              |>.measurableEmbedding).comp
                PlanarCellMeasure.measurableEmbedding_unitSquareComplex)
        g
  have hfun :
      (fun p : unitInterval × unitInterval =>
        g (affine x₀ length width
          (PlanarCellMeasure.unitSquareComplex p))) =
        PlanarCellMeasure.interiorRestriction
          (fun z => f (affine x₀ length width z)) := by
    funext p
    unfold g PlanarCellMeasure.interiorRestriction
    rw [Set.indicator_apply]
    rw [show
      affine x₀ length width
          (PlanarCellMeasure.unitSquareComplex p) ∈
            openRectangle x₀ length width ↔
        PlanarCellMeasure.unitSquareComplex p ∈
          PlanarCellMeasure.openUnitSquare by
        change
          PlanarCellMeasure.unitSquareComplex p ∈
              affine x₀ length width ⁻¹'
                openRectangle x₀ length width ↔ _
        rw [preimage_openRectangle x₀ length width hlength hwidth]]
  rw [← hfun]
  change
    ENNReal.ofReal (length * width) •
        (∫⁻ p : unitInterval × unitInterval,
          (fun p =>
            g (affine x₀ length width
              (PlanarCellMeasure.unitSquareComplex p))) p
          ∂SquareEstimate.squareMeasure) = _
  rw [← lintegral_smul_measure]
  rw [htransport]
  unfold g
  rw [lintegral_indicator
    (isOpen_openRectangle x₀ length width).measurableSet]
  change
    (∫⁻ z, f z ∂
      ((volume : Measure ℂ).restrict
        (closedRectangle x₀ length width)).restrict
          (openRectangle x₀ length width)) =
      ∫⁻ z, f z ∂(volume.restrict
        (openRectangle x₀ length width))
  rw [Measure.restrict_restrict
    (isOpen_openRectangle x₀ length width).measurableSet]
  rw [Set.inter_eq_left.mpr
    (openRectangle_subset_closedRectangle x₀ length width)]

end PhysicalRectangleMeasure
end SdpBounds
