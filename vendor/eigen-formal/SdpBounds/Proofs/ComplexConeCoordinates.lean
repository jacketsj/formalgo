import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Analytic coordinates for Euclidean cones

If a polygonal vertex has total angle `α > 0`, its natural complex
coordinate has radial exponent `κ = 2π / α`.  On a single sector, after
rotating that sector away from the branch cut, the coordinate is a constant
unit rotation times `z ^ κ`.

This file isolates the complex-analysis facts used by the polygonal atlas.
It contains no polygonal quotient or combinatorial definitions.
-/

open scoped ContDiff Topology

namespace SdpBounds
namespace ComplexConeCoordinates

/-- The branchwise cone coordinate with positive radial exponent `κ` and
unwrapped angular offset `β`. -/
noncomputable def conePower (κ β : ℝ) (z : ℂ) : ℂ :=
  z ^ (κ : ℂ) * Complex.exp (Complex.I * (κ * β : ℝ))

@[simp]
theorem conePower_zero {κ β : ℝ} (hκ : κ ≠ 0) :
    conePower κ β 0 = 0 := by
  simp [conePower, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hκ),
    hκ]

/-- The cone coordinate changes the radius by the real power `κ` and its
offset factor has norm one. -/
theorem norm_conePower (κ β : ℝ) (z : ℂ) :
    ‖conePower κ β z‖ = ‖z‖ ^ κ := by
  rw [conePower, norm_mul, Complex.norm_cpow_real,
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- For a positive exponent the branchwise cone coordinate is continuous
at the cone point itself. -/
theorem continuousAt_conePower_zero
    {κ β : ℝ} (hκ : 0 < κ) :
    ContinuousAt (conePower κ β) 0 := by
  unfold conePower
  apply ContinuousAt.mul
  · apply Complex.continuousAt_cpow_const_of_re_pos
    · exact Or.inl (by simp)
    · simpa using hκ
  · exact continuousAt_const

/-- Away from the branch cut, a branchwise cone coordinate is analytic. -/
theorem analyticAt_conePower
    (κ β : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (conePower κ β) z := by
  unfold conePower
  fun_prop

/-- Away from the branch cut, a branchwise cone coordinate is complex
`C^ω`.  This is the form consumed by manifold chart compatibility. -/
theorem contDiffWithinAt_conePower
    (κ β : ℝ) {s : Set ℂ} {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    ContDiffWithinAt ℂ ω (conePower κ β) s z :=
  (analyticAt_conePower κ β hz).contDiffAt.contDiffWithinAt

theorem contDiffOn_conePower
    (κ β : ℝ) {s : Set ℂ}
    (hs : s ⊆ Complex.slitPlane) :
    ContDiffOn ℂ ω (conePower κ β) s :=
  fun z hz => contDiffWithinAt_conePower κ β (hs hz)

/-- A positive-exponent cone coordinate vanishes only at the cone point. -/
theorem conePower_eq_zero_iff
    {κ β : ℝ} (hκ : κ ≠ 0) (z : ℂ) :
    conePower κ β z = 0 ↔ z = 0 := by
  unfold conePower
  rw [mul_eq_zero]
  simp [Complex.cpow_eq_zero_iff, Complex.ofReal_ne_zero.mpr hκ,
    Complex.exp_ne_zero, hκ]

/-! ## A branch cut centered in the complementary angular gap -/

/-- Polar form of a complex power with real exponent. -/
theorem cpow_real_polar (κ : ℝ) (z : ℂ) :
    z ^ (κ : ℂ) =
      (‖z‖ ^ κ : ℝ) *
        Complex.exp ((Complex.arg z * κ : ℝ) * Complex.I) := by
  rw [Complex.cpow_ofReal,
    Complex.exp_eq_exp_re_mul_sin_add_cos]
  simp

/-- A powered cone coordinate whose branch cut is opposite the midpoint of
the sector of width `θ`.  Multiplication by
`exp (-I θ/2)` moves a sector with local angles `[0,θ]` to
`[-θ/2,θ/2]`, which lies in the principal branch whenever `θ < 2π`. -/
noncomputable def centeredConePower
    (κ β θ : ℝ) (z : ℂ) : ℂ :=
  (z * Complex.exp (-Complex.I * (θ / 2 : ℝ))) ^ (κ : ℂ) *
    Complex.exp
      (Complex.I * (κ * (β + θ / 2) : ℝ))

/-- Exact polar value of the centered branch once its norm and principal
argument have been identified.  This lemma keeps the analytic branch
calculation separate from polygon-specific convexity. -/
theorem centeredConePower_eq_of_norm_arg
    (κ β θ r φ : ℝ) (z : ℂ)
    (hnorm :
      ‖z * Complex.exp (-Complex.I * (θ / 2 : ℝ))‖ = r)
    (harg :
      Complex.arg
          (z * Complex.exp (-Complex.I * (θ / 2 : ℝ))) = φ) :
    centeredConePower κ β θ z =
      (r ^ κ : ℝ) *
        Complex.exp ((φ * κ : ℝ) * Complex.I) *
        Complex.exp
          (Complex.I * (κ * (β + θ / 2) : ℝ)) := by
  unfold centeredConePower
  rw [cpow_real_polar, hnorm, harg]

/-- The principal argument of a positive radial multiple of
`exp (I φ)` is `φ` throughout the principal interval. -/
theorem arg_pos_mul_exp_I
    {r φ : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg
        ((r : ℂ) * Complex.exp (Complex.I * (φ : ℝ))) = φ := by
  have hexp :
      Complex.arg (Complex.exp (Complex.I * (φ : ℝ))) = φ := by
    rw [mul_comm, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨hφ.1, by linarith [hφ.2]⟩
  have hsum :
      Complex.arg (r : ℂ) +
          Complex.arg (Complex.exp (Complex.I * (φ : ℝ))) ∈
        Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr.le, hexp, zero_add]
    exact hφ
  rw [Complex.arg_mul
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))
    (Complex.exp_ne_zero _) hsum]
  rw [Complex.arg_ofReal_of_nonneg hr.le, hexp, zero_add]

/-- Exact polar formula for the centered branch on a sector of angular
width `θ < 2π`.  This is the branch-safe version of the familiar identity
`(r e^{iφ})^κ = r^κ e^{iκφ}`. -/
theorem centeredConePower_polar
    (κ β θ r φ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ2 : θ < 2 * Real.pi)
    (hr : 0 ≤ r) (hφ0 : 0 ≤ φ) (hφθ : φ ≤ θ) :
    centeredConePower κ β θ
        ((r : ℂ) * Complex.exp (Complex.I * (φ : ℝ))) =
      (r ^ κ : ℝ) *
        Complex.exp (Complex.I * (κ * (β + φ) : ℝ)) := by
  by_cases hr0 : r = 0
  · subst r
    by_cases hκ : κ = 0
    · subst κ
      simp [centeredConePower, Complex.zero_cpow]
    · simp [centeredConePower,
        Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hκ), hκ]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    let ψ : ℝ := φ - θ / 2
    have hθhalf : θ / 2 < Real.pi := by linarith
    have hψlow : -Real.pi < ψ := by
      dsimp only [ψ]
      linarith
    have hψhigh : ψ ≤ Real.pi := by
      dsimp only [ψ]
      linarith
    have hrot :
        ((r : ℂ) * Complex.exp (Complex.I * (φ : ℝ))) *
            Complex.exp (-Complex.I * (θ / 2 : ℝ)) =
          (r : ℂ) * Complex.exp (Complex.I * (ψ : ℝ)) := by
      calc
        ((r : ℂ) * Complex.exp (Complex.I * (φ : ℝ))) *
              Complex.exp (-Complex.I * (θ / 2 : ℝ)) =
            (r : ℂ) *
              (Complex.exp (Complex.I * (φ : ℝ)) *
                Complex.exp (-Complex.I * (θ / 2 : ℝ))) := by
                  ring
        _ = (r : ℂ) *
              Complex.exp
                (Complex.I * (φ : ℝ) +
                  -Complex.I * (θ / 2 : ℝ)) := by
                    rw [Complex.exp_add]
        _ = (r : ℂ) * Complex.exp (Complex.I * (ψ : ℝ)) := by
              congr 2
              dsimp only [ψ]
              norm_num
              ring
    have hnorm :
        ‖((r : ℂ) * Complex.exp (Complex.I * (φ : ℝ))) *
            Complex.exp (-Complex.I * (θ / 2 : ℝ))‖ = r := by
      rw [hrot, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have harg :
        Complex.arg
            (((r : ℂ) * Complex.exp (Complex.I * (φ : ℝ))) *
              Complex.exp (-Complex.I * (θ / 2 : ℝ))) = ψ := by
      rw [hrot]
      exact arg_pos_mul_exp_I hrpos ⟨hψlow, hψhigh⟩
    rw [centeredConePower_eq_of_norm_arg κ β θ r ψ _ hnorm harg]
    calc
      (r ^ κ : ℝ) *
            Complex.exp ((ψ * κ : ℝ) * Complex.I) *
            Complex.exp
              (Complex.I * (κ * (β + θ / 2) : ℝ)) =
          (r ^ κ : ℝ) *
            Complex.exp
              (((ψ * κ : ℝ) * Complex.I) +
                Complex.I * (κ * (β + θ / 2) : ℝ)) := by
                  push_cast
                  rw [Complex.exp_add]
                  ring
      _ = (r ^ κ : ℝ) *
          Complex.exp (Complex.I * (κ * (β + φ) : ℝ)) := by
            congr 2
            dsimp only [ψ]
            norm_num
            ring

/-- The centered cone power is analytic wherever the rotated coordinate
avoids the nonpositive real branch cut. -/
theorem analyticAt_centeredConePower
    (κ β θ : ℝ) {z : ℂ}
    (hz :
      z * Complex.exp (-Complex.I * (θ / 2 : ℝ)) ∈
        Complex.slitPlane) :
    AnalyticAt ℂ (centeredConePower κ β θ) z := by
  unfold centeredConePower
  fun_prop

/-- The derivative of a positive-exponent centered cone branch is nonzero
away from its branch cut (and hence away from the cone point). -/
theorem deriv_centeredConePower_ne_zero
    {κ β θ : ℝ} (hκ : 0 < κ) {z : ℂ}
    (hz :
      z * Complex.exp (-Complex.I * (θ / 2 : ℝ)) ∈
        Complex.slitPlane) :
    deriv (centeredConePower κ β θ) z ≠ 0 := by
  let r : ℂ :=
    Complex.exp (-Complex.I * (θ / 2 : ℝ))
  let c : ℂ :=
    Complex.exp
      (Complex.I * (κ * (β + θ / 2) : ℝ))
  have hlin :
      HasDerivAt (fun w : ℂ => w * r) r z := by
    simpa using (hasDerivAt_id z).mul_const r
  have hpow :
      HasDerivAt
        (fun w : ℂ => (w * r) ^ (κ : ℂ))
        ((κ : ℂ) * (z * r) ^ ((κ : ℂ) - 1) * r) z :=
    hlin.cpow_const (by simpa [r] using hz)
  have hall :
      HasDerivAt (centeredConePower κ β θ)
        (((κ : ℂ) * (z * r) ^ ((κ : ℂ) - 1) * r) * c) z := by
    change
      HasDerivAt
        (fun w : ℂ =>
          (w * Complex.exp (-Complex.I * (θ / 2 : ℝ))) ^
              (κ : ℂ) *
            Complex.exp
              (Complex.I * (κ * (β + θ / 2) : ℝ)))
        (((κ : ℂ) *
          (z * Complex.exp (-Complex.I * (θ / 2 : ℝ))) ^
              ((κ : ℂ) - 1) *
            Complex.exp (-Complex.I * (θ / 2 : ℝ))) *
          Complex.exp
            (Complex.I * (κ * (β + θ / 2) : ℝ))) z
    simpa [r, c] using hpow.mul_const c
  rw [hall.deriv]
  have hz0 : z * r ≠ 0 := by
    simpa [r] using Complex.slitPlane_ne_zero hz
  have hr : r ≠ 0 := by
    exact Complex.exp_ne_zero _
  have hc : c ≠ 0 := by
    exact Complex.exp_ne_zero _
  have hκc : (κ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hκ)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hκc
    (by
      rw [Complex.cpow_ne_zero_iff]
      exact Or.inl hz0)) hr) hc

/-- For positive exponent, every centered branch is continuous at its cone
point. -/
theorem continuousAt_centeredConePower_zero
    {κ β θ : ℝ} (hκ : 0 < κ) :
    ContinuousAt (centeredConePower κ β θ) 0 := by
  unfold centeredConePower
  apply ContinuousAt.mul
  · apply
      (Complex.continuousAt_cpow_const_of_re_pos
        (Or.inl (by simp)) (by simpa using hκ)).comp
    fun_prop
  · exact continuousAt_const

@[simp] theorem centeredConePower_zero
    {κ β θ : ℝ} (hκ : κ ≠ 0) :
    centeredConePower κ β θ 0 = 0 := by
  simp [centeredConePower,
    Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hκ), hκ]

/-- A centered cone power with nonzero real exponent vanishes only at the
cone point. -/
theorem centeredConePower_eq_zero_iff
    {κ β θ : ℝ} (hκ : κ ≠ 0) (z : ℂ) :
    centeredConePower κ β θ z = 0 ↔ z = 0 := by
  have hκc : (κ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hκ
  unfold centeredConePower
  simp [Complex.cpow_eq_zero_iff, hκc,
    Complex.exp_ne_zero]

end ComplexConeCoordinates
end SdpBounds
