import SdpBounds.Proofs.PlanarPullbackEnergy
import SdpBounds.Proofs.RibbonCollarCompatibility
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Lebesgue measure on planar unit cells

This file transports integrability between the open unit square in `ℂ`
and the probability-space presentation
`unitInterval × unitInterval` used by the elementary cell estimates.
The four boundary edges are assigned value zero; this is the natural
totalization of an interior weak derivative and avoids imposing any
boundary differentiability.
-/

open scoped unitInterval ENNReal

namespace SdpBounds
namespace PlanarCellMeasure

open MeasureTheory Set

/-- Complex coordinate of a point in the subtype unit square. -/
noncomputable def unitSquareComplex
    (p : unitInterval × unitInterval) : ℂ :=
  Complex.measurableEquivRealProd.symm
    (RibbonCollarCompatibility.unitSquareCoe p)

/-- The literal complex coordinate varies continuously on the closed unit
square. -/
theorem continuous_unitSquareComplex : Continuous unitSquareComplex := by
  rw [show unitSquareComplex = fun p : unitInterval × unitInterval ↦
      ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) by
    funext p
    apply Complex.ext <;>
      simp [unitSquareComplex, RibbonCollarCompatibility.unitSquareCoe]]
  fun_prop

/-- The strict complex unit square. -/
def openUnitSquare : Set ℂ :=
  {z | z.re ∈ Set.Ioo (0 : ℝ) 1 ∧
    z.im ∈ Set.Ioo (0 : ℝ) 1}

/-- The closed complex unit square. -/
def closedUnitSquare : Set ℂ :=
  {z | z.re ∈ Set.Icc (0 : ℝ) 1 ∧
    z.im ∈ Set.Icc (0 : ℝ) 1}

theorem isOpen_openUnitSquare : IsOpen openUnitSquare := by
  exact
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))

theorem measurableSet_closedUnitSquare :
    MeasurableSet closedUnitSquare := by
  exact
    ((measurableSet_le measurable_const Complex.measurable_re).inter
      (measurableSet_le Complex.measurable_re measurable_const)).inter
      ((measurableSet_le measurable_const Complex.measurable_im).inter
        (measurableSet_le Complex.measurable_im measurable_const))

/-- Totalize an interior function by zero on the four boundary edges. -/
noncomputable def interiorRestriction
    {E : Type*} [Zero E] (f : ℂ → E)
    (p : unitInterval × unitInterval) : E := by
  classical
  exact
    if unitSquareComplex p ∈ openUnitSquare then
      f (unitSquareComplex p)
    else 0

theorem normSq_interiorRestriction
    {E : Type*} [NormedAddCommGroup E]
    (f : ℂ → E) (p : unitInterval × unitInterval) :
    Multigraph.normSq (interiorRestriction f p) =
      interiorRestriction (fun z => Multigraph.normSq (f z)) p := by
  classical
  unfold interiorRestriction
  split_ifs
  · rfl
  · simp [Multigraph.normSq]

theorem ofReal_interiorRestriction
    (f : ℂ → ℝ) (p : unitInterval × unitInterval) :
    ENNReal.ofReal (interiorRestriction f p) =
      interiorRestriction (fun z => ENNReal.ofReal (f z)) p := by
  classical
  unfold interiorRestriction
  split_ifs
  · rfl
  · simp

theorem measurable_unitSquareComplex :
    Measurable unitSquareComplex := by
  exact
    Complex.measurableEquivRealProd.symm.measurable.comp
      RibbonCollarCompatibility.measurableEmbedding_unitSquareCoe.measurable

theorem measurableEmbedding_unitSquareComplex :
    MeasurableEmbedding unitSquareComplex := by
  exact
    Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
      RibbonCollarCompatibility.measurableEmbedding_unitSquareCoe

theorem measurable_interiorRestriction
    {E : Type*} [MeasurableSpace E] [Zero E]
    (f : ℂ → E) (hf : Measurable f) :
    Measurable (interiorRestriction f) := by
  classical
  have h :=
    (hf.indicator isOpen_openUnitSquare.measurableSet).comp
      measurable_unitSquareComplex
  have heq :
      interiorRestriction f =
        openUnitSquare.indicator f ∘ unitSquareComplex := by
    funext p
    unfold interiorRestriction
    change
      (if unitSquareComplex p ∈ openUnitSquare then
          f (unitSquareComplex p) else 0) =
        openUnitSquare.indicator f (unitSquareComplex p)
    rw [Set.indicator_apply]
  rw [heq]
  exact h

private theorem realSquare_preimage :
    Complex.measurableEquivRealProd.symm ⁻¹' closedUnitSquare =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext p
  simp only [Set.mem_preimage, closedUnitSquare, Set.mem_setOf_eq,
    Set.mem_prod, Complex.measurableEquivRealProd_symm_apply]

/-- The subtype probability square maps exactly to Lebesgue measure
restricted to the closed complex unit square. -/
theorem measurePreserving_unitSquareComplex :
    MeasurePreserving unitSquareComplex
      SquareEstimate.squareMeasure
      ((volume : Measure ℂ).restrict closedUnitSquare) := by
  have hcomplex :=
    Complex.volume_preserving_equiv_real_prod.symm
      |>.restrict_preimage_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding
        closedUnitSquare
  have hcomplex' :
      MeasurePreserving Complex.measurableEquivRealProd.symm
        (((volume : Measure ℝ).restrict (Set.Icc 0 1)).prod
          ((volume : Measure ℝ).restrict (Set.Icc 0 1)))
        ((volume : Measure ℂ).restrict closedUnitSquare) := by
    rw [realSquare_preimage] at hcomplex
    rw [RibbonCollarCompatibility.restrictedUnitSquare_prod]
    exact hcomplex
  have hcomp :=
    hcomplex'.comp
      RibbonCollarCompatibility.measurePreserving_unitSquareCoe
  exact hcomp

/-- Integrability on the strict complex square is exactly enough for the
zero-boundary subtype representative. -/
theorem integrable_interiorRestriction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (f : ℂ → E)
    (hf : IntegrableOn f openUnitSquare) :
    Integrable (interiorRestriction f)
      SquareEstimate.squareMeasure := by
  let g : ℂ → E := openUnitSquare.indicator f
  have hg : Integrable g := by
    exact hf.integrable_indicator isOpen_openUnitSquare.measurableSet
  have hreal :
      Integrable
        (g ∘ Complex.measurableEquivRealProd.symm)
        (volume : Measure (ℝ × ℝ)) :=
    Complex.volume_preserving_equiv_real_prod.symm
      |>.integrable_comp_of_integrable hg
  have hrestrict :
      Integrable
        (g ∘ Complex.measurableEquivRealProd.symm)
        (((volume : Measure ℝ).restrict (Set.Icc 0 1)).prod
          ((volume : Measure ℝ).restrict (Set.Icc 0 1))) := by
    have hclosed :
        Integrable
          (g ∘ Complex.measurableEquivRealProd.symm)
          ((volume : Measure (ℝ × ℝ)).restrict
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
      Integrable.mono_measure hreal Measure.restrict_le_self
    rw [RibbonCollarCompatibility.restrictedUnitSquare_prod]
    exact hclosed
  have hcomp :=
    RibbonCollarCompatibility.measurePreserving_unitSquareCoe
      |>.integrable_comp_of_integrable hrestrict
  apply hcomp.congr
  filter_upwards with p
  change g (unitSquareComplex p) = interiorRestriction f p
  classical
  unfold interiorRestriction g
  rw [Set.indicator_apply]

/-- Exact `lintegral` transport.  In particular, the four subtype boundary
edges contribute zero, exactly as the strict-cell area formula requires. -/
theorem lintegral_interiorRestriction
    (f : ℂ → ℝ≥0∞) :
    (∫⁻ p, interiorRestriction f p
        ∂SquareEstimate.squareMeasure) =
      ∫⁻ z in openUnitSquare, f z := by
  classical
  let g : ℂ → ℝ≥0∞ := openUnitSquare.indicator f
  let h : ℝ × ℝ → ℝ≥0∞ :=
    g ∘ Complex.measurableEquivRealProd.symm
  have hcoe :=
    RibbonCollarCompatibility.measurePreserving_unitSquareCoe
      |>.lintegral_comp_emb
        RibbonCollarCompatibility.measurableEmbedding_unitSquareCoe h
  have hlhs :
      (fun p => interiorRestriction f p) =
        h ∘ RibbonCollarCompatibility.unitSquareCoe := by
    funext p
    change
      (if unitSquareComplex p ∈ openUnitSquare then
          f (unitSquareComplex p) else 0) =
        openUnitSquare.indicator f (unitSquareComplex p)
    rw [Set.indicator_apply]
  rw [hlhs]
  change
    (∫⁻ p, h (RibbonCollarCompatibility.unitSquareCoe p)
      ∂SquareEstimate.squareMeasure) =
      ∫⁻ z in openUnitSquare, f z
  rw [hcoe]
  rw [RibbonCollarCompatibility.restrictedUnitSquare_prod]
  have hsupp :
      Function.support h ⊆
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    change
      openUnitSquare.indicator f
        (Complex.measurableEquivRealProd.symm p) ≠ 0 at hp
    have hopen :
        Complex.measurableEquivRealProd.symm p ∈ openUnitSquare := by
      by_contra hn
      exact hp (Set.indicator_of_notMem hn _)
    have hopen' :
        p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
          p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa only [openUnitSquare, Set.mem_setOf_eq,
        Complex.measurableEquivRealProd_symm_apply] using hopen
    change
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        p.2 ∈ Set.Icc (0 : ℝ) 1
    exact
      ⟨⟨hopen'.1.1.le, hopen'.1.2.le⟩,
        ⟨hopen'.2.1.le, hopen'.2.2.le⟩⟩
  rw [setLIntegral_eq_of_support_subset hsupp]
  have hcomplex :=
    Complex.volume_preserving_equiv_real_prod.symm
      |>.lintegral_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding g
  have hcomplex' :
      (∫⁻ x : ℝ × ℝ, h x
          ∂((volume : Measure ℝ).prod volume)) =
        ∫⁻ z : ℂ, g z := by
    exact hcomplex
  rw [hcomplex']
  exact lintegral_indicator isOpen_openUnitSquare.measurableSet f

end PlanarCellMeasure
end SdpBounds
