import SdpBounds.Proofs.StereographicConformal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Ring

/-!
# Exact energy of the normalized stereographic sphere chart

This file fixes the analytic normalization used in the global
degree--energy calculation.  The two coordinate derivatives of the standard
map `ℂ → S²` have total squared norm

`32 / (‖z‖² + 4)²`,

and its integral over the complex plane is exactly `8π`.
-/

open scoped RealInnerProductSpace Topology

namespace SdpBounds
namespace SphereEnergy

open MeasureTheory Set
open Filter
open StereographicConformal.StandardChart

/-- Dirichlet-energy density in the real and imaginary coordinate
directions of the affine complex chart. -/
noncomputable def chartEnergyDensity (z : ℂ) : ℝ :=
  ‖derivative z 1‖ ^ 2 + ‖derivative z Complex.I‖ ^ 2

theorem chartEnergyDensity_eq (z : ℂ) :
    chartEnergyDensity z =
      32 / (‖z‖ ^ 2 + 4) ^ 2 := by
  rw [chartEnergyDensity, norm_sq_derivative, norm_sq_derivative]
  simp only [norm_one, Complex.norm_I, one_pow, mul_one]
  have hd : ‖z‖ ^ 2 + 4 ≠ 0 := by positivity
  field_simp [hd]
  ring

theorem chartEnergyDensity_nonneg (z : ℂ) :
    0 ≤ chartEnergyDensity z := by
  unfold chartEnergyDensity
  positivity

theorem continuous_chartEnergyDensity :
    Continuous chartEnergyDensity := by
  rw [show chartEnergyDensity =
      fun z : ℂ => 32 / (‖z‖ ^ 2 + 4) ^ 2 by
    funext z
    exact chartEnergyDensity_eq z]
  apply Continuous.div continuous_const
  · fun_prop
  · intro z
    positivity

/-- Radial Jacobian times the stereographic energy density. -/
noncomputable def radialEnergy (r : ℝ) : ℝ :=
  32 * r / (r ^ 2 + 4) ^ 2

private theorem hasDerivAt_radialPrimitive (r : ℝ) :
    HasDerivAt
      (fun x : ℝ => -16 / (x ^ 2 + 4))
      (radialEnergy r) r := by
  have hd : r ^ 2 + 4 ≠ 0 := by positivity
  have h := (hasDerivAt_const (x := r) (-16 : ℝ)).div
    ((hasDerivAt_pow 2 r).add_const 4) hd
  refine h.congr_deriv ?_
  unfold radialEnergy
  field_simp [hd]
  ring

private theorem tendsto_radialPrimitive :
    Tendsto (fun r : ℝ => -16 / (r ^ 2 + 4))
      atTop (𝓝 0) := by
  have hpow :
      Tendsto (fun r : ℝ => r ^ 2)
        atTop atTop :=
    tendsto_pow_atTop (by norm_num)
  have hden :
      Tendsto (fun r : ℝ => r ^ 2 + 4)
        atTop atTop :=
    hpow.atTop_add tendsto_const_nhds
  have h : Tendsto (fun r : ℝ => -16 * (r ^ 2 + 4)⁻¹) atTop (𝓝 (-16 * 0)) :=
    tendsto_const_nhds.mul hden.inv_tendsto_atTop
  simpa only [div_eq_mul_inv, mul_zero] using h

theorem radialEnergy_nonneg
    {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ radialEnergy r := by
  unfold radialEnergy
  positivity

/-- The radial part of the sphere energy is exactly `4`. -/
theorem integral_radialEnergy :
    ∫ r in Ioi (0 : ℝ), radialEnergy r = 4 := by
  have h :=
    integral_Ioi_of_hasDerivAt_of_nonneg'
      (a := (0 : ℝ)) (l := (0 : ℝ))
      (fun r _ => hasDerivAt_radialPrimitive r)
      (fun r hr => radialEnergy_nonneg hr.le)
      tendsto_radialPrimitive
  convert h using 1 <;> norm_num

private theorem polar_integrand_eq
    (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
    p.1 * chartEnergyDensity (Complex.polarCoord.symm p) =
      radialEnergy p.1 := by
  rw [chartEnergyDensity_eq, Complex.norm_polarCoord_symm]
  have hr : 0 < p.1 := hp.1
  rw [abs_of_pos hr]
  unfold radialEnergy
  ring

/-- The exact `8π` Dirichlet energy of the normalized affine sphere chart.
The omitted point at infinity has planar measure zero. -/
theorem integral_chartEnergyDensity :
    ∫ z : ℂ, chartEnergyDensity z = 8 * Real.pi := by
  rw [← Complex.integral_comp_polarCoord_symm
    chartEnergyDensity]
  simp only [smul_eq_mul]
  rw [polarCoord_target]
  have hcongr :
      (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          p.1 * chartEnergyDensity
            (Complex.polarCoord.symm p)) =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          radialEnergy p.1 * 1 := by
    apply setIntegral_congr_fun
      (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    dsimp only
    rw [polar_integrand_eq p]
    · ring
    · simpa only [polarCoord_target] using hp
  rw [hcongr, Measure.volume_eq_prod]
  rw [setIntegral_prod_mul
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    radialEnergy (fun _ : ℝ => (1 : ℝ))
    (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)]
  rw [integral_radialEnergy]
  rw [setIntegral_const]
  rw [Real.volume_real_Ioo_of_le
    (by linarith [Real.pi_pos])]
  simp only [smul_eq_mul, mul_one]
  ring

/-- The exact nonzero integral also rules out the conventionally-zero
Bochner integral assigned to a nonintegrable function. -/
theorem integrable_chartEnergyDensity :
    Integrable chartEnergyDensity := by
  by_contra h
  have hzero :
      ∫ z : ℂ, chartEnergyDensity z = 0 :=
    integral_undef h
  rw [integral_chartEnergyDensity] at hzero
  nlinarith [Real.pi_pos]

end SphereEnergy
end SdpBounds
