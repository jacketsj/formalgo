import SdpBounds.Proofs.PlanarCenteredEnergy
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Real coordinate derivatives of a planar centered pullback

The area formula is naturally stated for a finite complex representation
`T : ℂ → ℂ`, whereas the square and band estimates consume ordinary real
coordinate derivatives of a sphere-valued map.  This file is the exact
bridge between those two presentations.

The ambient map `F` is allowed to be arbitrary outside the open chart
domain.  On the domain it agrees with the centered finite representation.
Because the domain is open, this equality is local at every relevant point;
therefore the ordinary real Fréchet derivative of `F` is precisely the
centered derivative.  In particular, no regularity at polygon vertices or
along cell boundaries is assumed.
-/

open scoped ENNReal RealInnerProductSpace

namespace SdpBounds
namespace PlanarPullbackEnergy

open Filter MeasureTheory Set Topology
open Multigraph

abbrev Sphere3 := StandardSphere.Sphere3

/-- Real derivative of an ambient planar map in the horizontal direction. -/
noncomputable def Dx (F : ℂ → Sphere3) (z : ℂ) : Sphere3 :=
  fderiv ℝ F z 1

/-- Real derivative of an ambient planar map in the vertical direction. -/
noncomputable def Dy (F : ℂ → Sphere3) (z : ℂ) : Sphere3 :=
  fderiv ℝ F z Complex.I

theorem measurable_Dx (F : ℂ → Sphere3) :
    Measurable (Dx F) := by
  exact measurable_fderiv_apply_const ℝ F 1

theorem measurable_Dy (F : ℂ → Sphere3) :
    Measurable (Dy F) := by
  exact measurable_fderiv_apply_const ℝ F Complex.I

theorem measurable_normSq_Dx (F : ℂ → Sphere3) :
    Measurable (fun z => normSq (Dx F z)) := by
  unfold normSq
  exact ((measurable_Dx F).norm.pow_const 2)

theorem measurable_normSq_Dy (F : ℂ → Sphere3) :
    Measurable (fun z => normSq (Dy F z)) := by
  unfold normSq
  exact ((measurable_Dy F).norm.pow_const 2)

/-- Equality on an open set upgrades to germ equality at each of its
points. -/
private theorem eventuallyEq_of_eqOn_open
    {E : Type*} {F₁ F₂ : ℂ → E} {U : Set ℂ}
    (hU : IsOpen U) (hEq : Set.EqOn F₁ F₂ U)
    {z : ℂ} (hz : z ∈ U) :
    F₁ =ᶠ[𝓝 z] F₂ := by
  filter_upwards [hU.mem_nhds hz] with w hw
  exact hEq hw

/-- On an open cell, the real derivative of any ambient representative is
the explicit derivative of the centered finite chart. -/
theorem hasFDerivAt_of_eqOn
    {a : Sphere3} {T : ℂ → ℂ} {F : ℂ → Sphere3}
    {U : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hEq : Set.EqOn F
      (PlanarCenteredEnergy.centeredAffineMap a T) U)
    {z : ℂ} (hz : z ∈ U) :
    HasFDerivAt F
      (PlanarCenteredEnergy.centeredAffineDerivative a T z) z := by
  exact
    (PlanarCenteredEnergy.hasFDerivAt_centeredAffineMap
      ha ((hT z hz).differentiableAt (hU.mem_nhds hz)))
      |>.congr_of_eventuallyEq
      (eventuallyEq_of_eqOn_open hU hEq hz)

theorem Dx_eq_centeredDerivative
    {a : Sphere3} {T : ℂ → ℂ} {F : ℂ → Sphere3}
    {U : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hEq : Set.EqOn F
      (PlanarCenteredEnergy.centeredAffineMap a T) U)
    {z : ℂ} (hz : z ∈ U) :
    Dx F z =
      PlanarCenteredEnergy.centeredAffineDerivative a T z 1 := by
  rw [Dx, (hasFDerivAt_of_eqOn hU hT ha hEq hz).fderiv]

theorem Dy_eq_centeredDerivative
    {a : Sphere3} {T : ℂ → ℂ} {F : ℂ → Sphere3}
    {U : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hEq : Set.EqOn F
      (PlanarCenteredEnergy.centeredAffineMap a T) U)
    {z : ℂ} (hz : z ∈ U) :
    Dy F z =
      PlanarCenteredEnergy.centeredAffineDerivative a T z Complex.I := by
  rw [Dy, (hasFDerivAt_of_eqOn hU hT ha hEq hz).fderiv]

/-- Exact pointwise identity used to turn the degree-area lintegral into
the two real coordinate energies of a cell pullback. -/
theorem coordinateEnergy_eq
    {a : Sphere3} {T : ℂ → ℂ} {F : ℂ → Sphere3}
    {U : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hEq : Set.EqOn F
      (PlanarCenteredEnergy.centeredAffineMap a T) U)
    {z : ℂ} (hz : z ∈ U) :
    normSq (Dx F z) + normSq (Dy F z) =
      Complex.normSq (deriv T z) *
        HerschSphereEnergy.centeredChartEnergyDensity a (T z) := by
  rw [Dx_eq_centeredDerivative hU hT ha hEq hz,
    Dy_eq_centeredDerivative hU hT ha hEq hz]
  exact PlanarCenteredEnergy.coordinateEnergy_eq ha
    ((hT z hz).differentiableAt (hU.mem_nhds hz))

/-- The `ENNReal` density occurring in the degree--area theorem. -/
noncomputable def chartEnergy
    (a : Sphere3) (T : ℂ → ℂ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Complex.normSq (deriv T z)) *
    ENNReal.ofReal
      (HerschSphereEnergy.centeredChartEnergyDensity a (T z))

private theorem ofReal_coordinateEnergy_eq
    {a : Sphere3} {T : ℂ → ℂ} {F : ℂ → Sphere3}
    {U : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hEq : Set.EqOn F
      (PlanarCenteredEnergy.centeredAffineMap a T) U)
    {z : ℂ} (hz : z ∈ U) :
    ENNReal.ofReal
        (normSq (Dx F z) + normSq (Dy F z)) =
      chartEnergy a T z := by
  rw [coordinateEnergy_eq hU hT ha hEq hz]
  exact ENNReal.ofReal_mul
    (Complex.normSq_nonneg (deriv T z))

private theorem ofReal_normSq_Dx_le_chartEnergy
    {a : Sphere3} {T : ℂ → ℂ} {F : ℂ → Sphere3}
    {U : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hEq : Set.EqOn F
      (PlanarCenteredEnergy.centeredAffineMap a T) U)
    {z : ℂ} (hz : z ∈ U) :
    ENNReal.ofReal (normSq (Dx F z)) ≤ chartEnergy a T z := by
  rw [← ofReal_coordinateEnergy_eq hU hT ha hEq hz]
  exact ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_right (sq_nonneg ‖Dy F z‖))

private theorem ofReal_normSq_Dy_le_chartEnergy
    {a : Sphere3} {T : ℂ → ℂ} {F : ℂ → Sphere3}
    {U : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hEq : Set.EqOn F
      (PlanarCenteredEnergy.centeredAffineMap a T) U)
    {z : ℂ} (hz : z ∈ U) :
    ENNReal.ofReal (normSq (Dy F z)) ≤ chartEnergy a T z := by
  rw [← ofReal_coordinateEnergy_eq hU hT ha hEq hz]
  exact ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left (sq_nonneg ‖Dx F z‖))

/-- Finite degree energy gives square-integrability of the horizontal real
coordinate derivative on the open cell. -/
theorem integrableOn_normSq_Dx
    {a : Sphere3} {T : ℂ → ℂ} {F : ℂ → Sphere3}
    {U : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hEq : Set.EqOn F
      (PlanarCenteredEnergy.centeredAffineMap a T) U)
    (hfinite : (∫⁻ z in U, chartEnergy a T z) < ∞) :
    IntegrableOn (fun z => normSq (Dx F z)) U := by
  apply
    (lintegral_ofReal_ne_top_iff_integrable
      (measurable_normSq_Dx F).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => sq_nonneg ‖Dx F z‖)).mp
  apply ne_of_lt
  exact
    (setLIntegral_mono' hU.measurableSet
      (fun z hz =>
        ofReal_normSq_Dx_le_chartEnergy hU hT ha hEq hz)).trans_lt
      hfinite

/-- Finite degree energy gives square-integrability of the vertical real
coordinate derivative on the open cell. -/
theorem integrableOn_normSq_Dy
    {a : Sphere3} {T : ℂ → ℂ} {F : ℂ → Sphere3}
    {U : Set ℂ} (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hEq : Set.EqOn F
      (PlanarCenteredEnergy.centeredAffineMap a T) U)
    (hfinite : (∫⁻ z in U, chartEnergy a T z) < ∞) :
    IntegrableOn (fun z => normSq (Dy F z)) U := by
  apply
    (lintegral_ofReal_ne_top_iff_integrable
      (measurable_normSq_Dy F).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => sq_nonneg ‖Dy F z‖)).mp
  apply ne_of_lt
  exact
    (setLIntegral_mono' hU.measurableSet
      (fun z hz =>
        ofReal_normSq_Dy_le_chartEnergy hU hT ha hEq hz)).trans_lt
      hfinite

private theorem norm_le_one_add_normSq (x : Sphere3) :
    ‖x‖ ≤ 1 + normSq x := by
  unfold normSq
  nlinarith [sq_nonneg (‖x‖ - 1 / 2), norm_nonneg x]

/-- On a finite-measure cell, the same `L²` estimate also gives `L¹`
integrability of the horizontal vector derivative. -/
theorem integrableOn_Dx
    {a : Sphere3} {T : ℂ → ℂ} {F : ℂ → Sphere3}
    {U : Set ℂ} [IsFiniteMeasure (volume.restrict U)]
    (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hEq : Set.EqOn F
      (PlanarCenteredEnergy.centeredAffineMap a T) U)
    (hfinite : (∫⁻ z in U, chartEnergy a T z) < ∞) :
    IntegrableOn (Dx F) U := by
  have hsq := integrableOn_normSq_Dx hU hT ha hEq hfinite
  have hmajorant :
      Integrable (fun z => 1 + normSq (Dx F z))
        (volume.restrict U) :=
    (integrable_const 1).add hsq
  exact hmajorant.mono'
    (measurable_Dx F).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z =>
      norm_le_one_add_normSq (Dx F z))

/-- `L¹` integrability of the vertical vector derivative. -/
theorem integrableOn_Dy
    {a : Sphere3} {T : ℂ → ℂ} {F : ℂ → Sphere3}
    {U : Set ℂ} [IsFiniteMeasure (volume.restrict U)]
    (hU : IsOpen U)
    (hT : DifferentiableOn ℂ T U)
    (ha : normSq a < 1)
    (hEq : Set.EqOn F
      (PlanarCenteredEnergy.centeredAffineMap a T) U)
    (hfinite : (∫⁻ z in U, chartEnergy a T z) < ∞) :
    IntegrableOn (Dy F) U := by
  have hsq := integrableOn_normSq_Dy hU hT ha hEq hfinite
  have hmajorant :
      Integrable (fun z => 1 + normSq (Dy F z))
        (volume.restrict U) :=
    (integrable_const 1).add hsq
  exact hmajorant.mono'
    (measurable_Dy F).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z =>
      norm_le_one_add_normSq (Dy F z))

/-- Horizontal line derivative obtained from the same real Fréchet
derivative. -/
theorem hasDerivAt_re
    {F : ℂ → Sphere3} {z : ℂ} {F' : ℂ →L[ℝ] Sphere3}
    (hF : HasFDerivAt F F' z) :
    HasDerivAt (fun x : ℝ => F ⟨x, z.im⟩) (F' 1) z.re := by
  have hline :
      HasDerivAt
        (fun x : ℝ => (x : ℂ) + (z.im : ℂ) * Complex.I)
        1 z.re := by
    simpa using Complex.ofRealCLM.hasDerivAt.add_const
      ((z.im : ℂ) * Complex.I)
  have hcomp :=
    hF.comp_hasDerivAt_of_eq z.re hline (by
      apply Complex.ext <;> simp)
  have hfeq : (fun x : ℝ => F ⟨x, z.im⟩) =
      F ∘ (fun x : ℝ => (x : ℂ) + (z.im : ℂ) * Complex.I) := by
    funext x
    dsimp only [Function.comp_apply]
    congr 1
    apply Complex.ext <;> simp
  rw [hfeq]
  exact hcomp

/-- Vertical line derivative obtained from the same real Fréchet
derivative. -/
theorem hasDerivAt_im
    {F : ℂ → Sphere3} {z : ℂ} {F' : ℂ →L[ℝ] Sphere3}
    (hF : HasFDerivAt F F' z) :
    HasDerivAt (fun y : ℝ => F ⟨z.re, y⟩)
      (F' Complex.I) z.im := by
  have hline :
      HasDerivAt
        (fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I)
        Complex.I z.im :=
    ((hasDerivAt_const z.im (z.re : ℂ)).add
      (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)).congr_deriv (by simp)
  have hcomp :=
    hF.comp_hasDerivAt_of_eq z.im hline (by
      apply Complex.ext <;> simp)
  have hfeq : (fun y : ℝ => F ⟨z.re, y⟩) =
      F ∘ (fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I) := by
    funext y
    dsimp only [Function.comp_apply]
    congr 1
    apply Complex.ext <;> simp
  rw [hfeq]
  exact hcomp

end PlanarPullbackEnergy
end SdpBounds
