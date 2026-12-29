import SdpBounds.Proofs.FiniteSheetArea
import SdpBounds.Proofs.HerschSphereEnergy

/-!
# Planar energy of a centered holomorphic sphere map

This file joins the two differential conformality calculations used in the
global degree--energy argument.  If `T` is holomorphic and `a` is a Hersch
parameter, then the two real coordinate derivatives of

`z ↦ Hersch.transform a (StandardSphere.vector (T z))`

have squared norms summing to

`Complex.normSq (deriv T z) *
  HerschSphereEnergy.centeredChartEnergyDensity a (T z)`.

Consequently the finite-fibre area theorem bounds its planar energy by
`8 * π` times the fibre degree.
-/

open scoped ENNReal RealInnerProductSpace

namespace SdpBounds
namespace PlanarCenteredEnergy

open MeasureTheory
open Multigraph
open Filter Topology

abbrev Sphere3 := StandardSphere.Sphere3

/-- The centered sphere map written in one finite complex target chart. -/
noncomputable def centeredAffineMap
    (a : Sphere3) (T : ℂ → ℂ) (z : ℂ) : Sphere3 :=
  Hersch.transform a
    (StandardSphere.vector ((T z : ℂ) : Jacobians.RiemannSphere))

/-- Its real Fréchet derivative, expressed as the composite of the
holomorphic differential, stereographic differential, and Hersch
differential. -/
noncomputable def centeredAffineDerivative
    (a : Sphere3) (T : ℂ → ℂ) (z : ℂ) :
    ℂ →L[ℝ] Sphere3 :=
  (Hersch.rawTransformDerivativeCLM a
      (StandardSphere.vector
        ((T z : ℂ) : Jacobians.RiemannSphere))).comp
    ((StereographicConformal.StandardChart.derivative (T z)).comp
      (FiniteSheetArea.complexRealDerivative T z))

theorem hasFDerivAt_centeredAffineMap
    {a : Sphere3} {T : ℂ → ℂ} {z : ℂ}
    (ha : normSq a < 1)
    (hT : DifferentiableAt ℂ T z) :
    HasFDerivAt (centeredAffineMap a T)
      (centeredAffineDerivative a T z) z := by
  let f : ℂ → Sphere3 :=
    fun w =>
      StandardSphere.vector
        ((T w : ℂ) : Jacobians.RiemannSphere)
  let f' : ℂ →L[ℝ] Sphere3 :=
    (StereographicConformal.StandardChart.derivative (T z)).comp
      (FiniteSheetArea.complexRealDerivative T z)
  have hTreal :
      HasFDerivAt T
        (FiniteSheetArea.complexRealDerivative T z) z := by
    exact ((hT.hasDerivAt.hasFDerivAt).restrictScalars ℝ)
  have hf : HasFDerivAt f f' z := by
    exact
      (StereographicConformal.StandardChart.hasFDerivAt_vector_coe
        (T z)).comp z hTreal
  have hunit : ∀ᶠ w in 𝓝 z, normSq (f w) = 1 :=
    Filter.Eventually.of_forall fun w => by
      unfold normSq
      rw [StandardSphere.norm_vector]
      norm_num
  have h :=
    (Hersch.hasFDerivAt_transform_comp_conformal
      (a := a) ha hf hunit (1 : ℂ)).1
  exact h

/-- The centered affine target chart is continuous. -/
theorem continuous_centeredAffineMap_id
    {a : Sphere3} (ha : normSq a < 1) :
    Continuous (centeredAffineMap a id) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact (hasFDerivAt_centeredAffineMap ha differentiableAt_id).continuousAt

theorem complexRealDerivative_apply
    (T : ℂ → ℂ) (z h : ℂ) :
    FiniteSheetArea.complexRealDerivative T z h =
      h * deriv T z := by
  simp [FiniteSheetArea.complexRealDerivative]

theorem normSq_complexRealDerivative
    (T : ℂ → ℂ) (z h : ℂ) :
    normSq (FiniteSheetArea.complexRealDerivative T z h) =
      Complex.normSq h * Complex.normSq (deriv T z) := by
  rw [complexRealDerivative_apply]
  simp only [normSq, Complex.norm_mul, mul_pow,
    Complex.sq_norm]

theorem normSq_stereographic_comp
    (T : ℂ → ℂ) (z h : ℂ) :
    normSq
        ((StereographicConformal.StandardChart.derivative (T z)).comp
          (FiniteSheetArea.complexRealDerivative T z) h) =
      (4 / (‖T z‖ ^ 2 + 4)) ^ 2 *
        (Complex.normSq h * Complex.normSq (deriv T z)) := by
  rw [ContinuousLinearMap.comp_apply, normSq,
    StereographicConformal.StandardChart.norm_sq_derivative]
  change
    (4 / (‖T z‖ ^ 2 + 4)) ^ 2 *
        normSq (FiniteSheetArea.complexRealDerivative T z h) =
      (4 / (‖T z‖ ^ 2 + 4)) ^ 2 *
        (Complex.normSq h * Complex.normSq (deriv T z))
  rw [normSq_complexRealDerivative]

/-- Pointwise chain-rule energy identity for the centered holomorphic
sphere map. -/
theorem coordinateEnergy_eq
    {a : Sphere3} {T : ℂ → ℂ} {z : ℂ}
    (ha : normSq a < 1)
    (hT : DifferentiableAt ℂ T z) :
    normSq (centeredAffineDerivative a T z 1) +
        normSq (centeredAffineDerivative a T z Complex.I) =
      Complex.normSq (deriv T z) *
        HerschSphereEnergy.centeredChartEnergyDensity a (T z) := by
  let f : ℂ → Sphere3 :=
    fun w =>
      StandardSphere.vector
        ((T w : ℂ) : Jacobians.RiemannSphere)
  let f' : ℂ →L[ℝ] Sphere3 :=
    (StereographicConformal.StandardChart.derivative (T z)).comp
      (FiniteSheetArea.complexRealDerivative T z)
  have hTreal :
      HasFDerivAt T
        (FiniteSheetArea.complexRealDerivative T z) z := by
    exact ((hT.hasDerivAt.hasFDerivAt).restrictScalars ℝ)
  have hf : HasFDerivAt f f' z := by
    exact
      (StereographicConformal.StandardChart.hasFDerivAt_vector_coe
        (T z)).comp z hTreal
  have hunit : ∀ᶠ w in 𝓝 z, normSq (f w) = 1 :=
    Filter.Eventually.of_forall fun w => by
      unfold normSq
      rw [StandardSphere.norm_vector]
      norm_num
  have h₁ :=
    (Hersch.hasFDerivAt_transform_comp_conformal
      (a := a) ha hf hunit (1 : ℂ)).2
  have hI :=
    (Hersch.hasFDerivAt_transform_comp_conformal
      (a := a) ha hf hunit Complex.I).2
  change
    normSq
        ((Hersch.rawTransformDerivativeCLM a (f z)).comp f' 1) +
      normSq
        ((Hersch.rawTransformDerivativeCLM a (f z)).comp
          f' Complex.I) =
      Complex.normSq (deriv T z) *
        HerschSphereEnergy.centeredChartEnergyDensity a (T z)
  rw [h₁, hI, normSq_stereographic_comp T z 1,
    normSq_stereographic_comp T z Complex.I]
  simp only [Complex.normSq_one, Complex.normSq_I, one_mul]
  unfold HerschSphereEnergy.centeredChartEnergyDensity
    HerschSphereEnergy.scaleSq SphereEnergy.chartEnergyDensity
  change
    ((1 - normSq a) / Hersch.denom a (f z)) ^ 2 *
          ((4 / (‖T z‖ ^ 2 + 4)) ^ 2 *
            Complex.normSq (deriv T z)) +
        ((1 - normSq a) / Hersch.denom a (f z)) ^ 2 *
          ((4 / (‖T z‖ ^ 2 + 4)) ^ 2 *
            Complex.normSq (deriv T z)) =
      Complex.normSq (deriv T z) *
        (((1 - normSq a) /
            Hersch.denom a
              (StandardSphere.vector
                ((T z : ℂ) : Jacobians.RiemannSphere))) ^ 2 *
          (‖StereographicConformal.StandardChart.derivative (T z) 1‖ ^ 2 +
            ‖StereographicConformal.StandardChart.derivative
              (T z) Complex.I‖ ^ 2))
  rw [StereographicConformal.StandardChart.norm_sq_derivative,
    StereographicConformal.StandardChart.norm_sq_derivative]
  simp only [norm_one, Complex.norm_I, one_pow, mul_one]
  dsimp only [f]
  ring

theorem centeredChartEnergyDensity_nonneg
    (a : Sphere3) (z : ℂ) :
    0 ≤ HerschSphereEnergy.centeredChartEnergyDensity a z := by
  unfold HerschSphereEnergy.centeredChartEnergyDensity
    HerschSphereEnergy.scaleSq
  exact mul_nonneg (sq_nonneg _) (SphereEnergy.chartEnergyDensity_nonneg z)

theorem continuous_centeredChartEnergyDensity
    {a : Sphere3} (ha : normSq a < 1) :
    Continuous
      (HerschSphereEnergy.centeredChartEnergyDensity a) := by
  unfold HerschSphereEnergy.centeredChartEnergyDensity
    HerschSphereEnergy.scaleSq
  apply Continuous.mul
  · apply Continuous.pow
    apply Continuous.div continuous_const
    · unfold Hersch.denom
      apply Continuous.add
      · apply Continuous.add continuous_const
        apply Continuous.const_mul
        apply Continuous.inner continuous_const
        exact StandardSphere.continuous_vector.comp
          OnePoint.continuous_coe
      · exact continuous_const
    · intro z
      exact ne_of_gt
        (Hersch.denom_pos ha
          (by
            unfold normSq
            rw [StandardSphere.norm_vector]
            norm_num))
  · exact SphereEnergy.continuous_chartEnergyDensity

theorem integrable_centeredChartEnergyDensity
    {a : Sphere3} (ha : normSq a < 1) :
    Integrable
      (HerschSphereEnergy.centeredChartEnergyDensity a) := by
  by_contra h
  have hzero :
      ∫ z : ℂ,
        HerschSphereEnergy.centeredChartEnergyDensity a z = 0 :=
    integral_undef h
  rw [HerschSphereEnergy.integral_centeredChartEnergyDensity ha] at hzero
  nlinarith [Real.pi_pos]

/-- Exact `ENNReal` integral of the nonnegative centered chart density. -/
theorem lintegral_ofReal_centeredChartEnergyDensity
    {a : Sphere3} (ha : normSq a < 1) :
    ∫⁻ z : ℂ,
        ENNReal.ofReal
          (HerschSphereEnergy.centeredChartEnergyDensity a z) =
      ENNReal.ofReal (8 * Real.pi) := by
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (integrable_centeredChartEnergyDensity ha)
    (Filter.Eventually.of_forall
      (centeredChartEnergyDensity_nonneg a))]
  rw [HerschSphereEnergy.integral_centeredChartEnergyDensity ha]

/-- Planar degree--energy inequality for a centered holomorphic map.
The left side is exactly the sum of its two coordinate energies wherever
`T` is differentiable, by `coordinateEnergy_eq`. -/
theorem lintegral_coordinateEnergy_le
    (U : Set ℂ) (T : ℂ → ℂ) (d : ℕ)
    (a : Sphere3)
    (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hfibre : ∀ y, (U ∩ T ⁻¹' {y}).encard ≤ d) :
    (∫⁻ z in U,
        ENNReal.ofReal (Complex.normSq (deriv T z)) *
          ENNReal.ofReal
            (HerschSphereEnergy.centeredChartEnergyDensity
              a (T z))) ≤
      d * ENNReal.ofReal (8 * Real.pi) := by
  have h :=
    FiniteSheetArea.lintegral_normSq_deriv_mul_comp_le_of_open
      U T d
      (fun y =>
        ENNReal.ofReal
          (HerschSphereEnergy.centeredChartEnergyDensity a y))
      hU hT
      ((continuous_centeredChartEnergyDensity ha).measurable.ennreal_ofReal)
      hfibre
  rw [lintegral_ofReal_centeredChartEnergyDensity ha] at h
  exact h

/-- Simultaneous version for a countable collection of planar cells.
Multiplicity is counted globally using the tagged source-cell fibre, so
the constant is `8πd` rather than one copy of `8πd` per cell. -/
theorem tsum_lintegral_coordinateEnergy_le
    {ι : Type*} [Countable ι]
    (U : ι → Set ℂ) (T : ι → ℂ → ℂ) (d : ℕ)
    (a : Sphere3)
    (hU : ∀ i, IsOpen (U i))
    (hT : ∀ i, DifferentiableOn ℂ (T i) (U i))
    (ha : normSq a < 1)
    (hfibre : ∀ y,
      (FiniteSheetArea.familyFibre U T y).encard ≤ d) :
    (∑' i, ∫⁻ z in U i,
        ENNReal.ofReal (Complex.normSq (deriv (T i) z)) *
          ENNReal.ofReal
            (HerschSphereEnergy.centeredChartEnergyDensity
              a (T i z))) ≤
      d * ENNReal.ofReal (8 * Real.pi) := by
  have h :=
    FiniteSheetArea.tsum_lintegral_normSq_deriv_mul_comp_le_of_open_family
      U T d
      (fun y =>
        ENNReal.ofReal
          (HerschSphereEnergy.centeredChartEnergyDensity a y))
      hU hT
      ((continuous_centeredChartEnergyDensity ha).measurable.ennreal_ofReal)
      hfibre
  rw [lintegral_ofReal_centeredChartEnergyDensity ha] at h
  exact h

/-- Weighted simultaneous degree--energy inequality.  The arbitrary
nonnegative measurable weight is evaluated at the centered round-sphere
target point, so indicator weights localize the degree budget before the
fibre multiplicity bound is applied. -/
theorem tsum_lintegral_coordinateEnergy_mul_weight_le
    {ι : Type*} [Countable ι]
    (U : ι → Set ℂ) (T : ι → ℂ → ℂ) (d : ℕ)
    (a : Sphere3)
    (W : Sphere3 → ℝ≥0∞)
    (hU : ∀ i, IsOpen (U i))
    (hT : ∀ i, DifferentiableOn ℂ (T i) (U i))
    (ha : normSq a < 1)
    (hW : Measurable W)
    (hfibre : ∀ y,
      (FiniteSheetArea.familyFibre U T y).encard ≤ d) :
    (∑' i, ∫⁻ z in U i,
        ENNReal.ofReal (Complex.normSq (deriv (T i) z)) *
          ENNReal.ofReal
            (HerschSphereEnergy.centeredChartEnergyDensity a (T i z)) *
          W (centeredAffineMap a (T i) z)) ≤
      d * ∫⁻ y,
        ENNReal.ofReal
            (HerschSphereEnergy.centeredChartEnergyDensity a y) *
          W (centeredAffineMap a id y) := by
  let F : ℂ → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal
        (HerschSphereEnergy.centeredChartEnergyDensity a y) *
      W (centeredAffineMap a id y)
  have hF : Measurable F :=
    (continuous_centeredChartEnergyDensity ha).measurable.ennreal_ofReal.mul
      (hW.comp (continuous_centeredAffineMap_id ha).measurable)
  have h :=
    FiniteSheetArea.tsum_lintegral_normSq_deriv_mul_comp_le_of_open_family
      U T d F hU hT hF hfibre
  simpa only [F, centeredAffineMap, id_eq, Function.comp_apply, mul_assoc] using h

end PlanarCenteredEnergy
end SdpBounds
