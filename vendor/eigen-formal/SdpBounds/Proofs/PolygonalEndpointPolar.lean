import SdpBounds.Proofs.PolygonalEndpointAngularSelection
import SdpBounds.Proofs.PolygonalEndpointConeTransition

/-!
# Polar inversion for the powered endpoint coordinate

The powered cone map sends the half-open unwrapped angular interval
`[0, α)` bijectively onto the punctured complex plane.  The lemmas here
record the exact real-power and exponential calculations independently of
the polygonal cells.
-/

namespace SdpBounds
namespace PolygonalEndpointPolar

open PolygonalEndpointAngles
open PolygonalEndpointConeTransition

/-- Principal argument lifted to the half-open interval `[0, 2π)`. -/
noncomputable def nonnegativeArg (z : ℂ) : ℝ :=
  if Complex.arg z < 0 then
    Complex.arg z + 2 * Real.pi
  else
    Complex.arg z

theorem nonnegativeArg_nonneg (z : ℂ) :
    0 ≤ nonnegativeArg z := by
  unfold nonnegativeArg
  split_ifs with h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  · exact le_of_not_gt h

theorem nonnegativeArg_lt_two_pi (z : ℂ) :
    nonnegativeArg z < 2 * Real.pi := by
  unfold nonnegativeArg
  split_ifs with h
  · linarith
  · linarith [Complex.arg_le_pi z, Real.pi_pos]

theorem exp_I_nonnegativeArg (z : ℂ) :
    Complex.exp (Complex.I * (nonnegativeArg z : ℝ)) =
      Complex.exp (Complex.I * (Complex.arg z : ℝ)) := by
  unfold nonnegativeArg
  split_ifs
  · rw [show
        Complex.I * ((Complex.arg z + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (Complex.arg z : ℝ) +
            2 * Real.pi * Complex.I by
          push_cast
          ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · rfl

theorem exp_I_nonnegativeArg_eq_unit
    (z : ℂ) (hz : z ≠ 0) :
    Complex.exp (Complex.I * (nonnegativeArg z : ℝ)) =
      (‖z‖ : ℂ)⁻¹ * z := by
  rw [exp_I_nonnegativeArg]
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  rw [mul_comm Complex.I (Complex.arg z : ℂ)]
  apply mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  rw [← mul_assoc]
  field_simp [norm_ne_zero_iff.mpr hz]
  simpa using hpolar

theorem norm_conePolarValue
    (κ A r : ℝ) (hr : 0 ≤ r) :
    ‖conePolarValue κ A r‖ = r ^ κ := by
  rw [conePolarValue, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr _),
    Complex.norm_exp_I_mul_ofReal, mul_one]

theorem rpow_injective_of_pos_exponent
    {κ r s : ℝ} (hκ : 0 < κ)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : r ^ κ = s ^ κ) :
    r = s := by
  rcases lt_trichotomy r s with hrs | hrs | hrs
  · exact False.elim
      ((Real.rpow_lt_rpow hr hrs hκ).ne h)
  · exact hrs
  · exact False.elim
      ((Real.rpow_lt_rpow hs hrs hκ).ne h.symm)

/-- Positive polar values are injective when the unwrapped angles are
restricted to one half-open cone turn. -/
theorem conePolarValue_injective
    {κ α A C r s : ℝ}
    (hκ : 0 < κ)
    (hκα : κ * α = 2 * Real.pi)
    (hA : A ∈ Set.Ico (0 : ℝ) α)
    (hC : C ∈ Set.Ico (0 : ℝ) α)
    (hr : 0 < r) (hs : 0 < s)
    (h :
      conePolarValue κ A r =
        conePolarValue κ C s) :
    A = C ∧ r = s := by
  have hnorm := congrArg norm h
  rw [norm_conePolarValue κ A r hr.le,
    norm_conePolarValue κ C s hs.le] at hnorm
  have hrs : r = s :=
    rpow_injective_of_pos_exponent hκ hr.le hs.le hnorm
  subst s
  have hrpow : 0 < r ^ κ :=
    Real.rpow_pos_of_pos hr κ
  have hexp :
      Complex.exp (Complex.I * (κ * A : ℝ)) =
        Complex.exp (Complex.I * (κ * C : ℝ)) := by
    apply mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hrpow))
    simpa [conePolarValue] using h
  obtain ⟨n, hn⟩ :=
    Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hnre := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_one,
    add_zero, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at hnre
  norm_num [Complex.mul_re, Complex.mul_im] at hnre
  have hA0 : 0 ≤ κ * A := mul_nonneg hκ.le hA.1
  have hC0 : 0 ≤ κ * C := mul_nonneg hκ.le hC.1
  have hA2 : κ * A < 2 * Real.pi := by
    have hpos : 0 < κ * (α - A) :=
      mul_pos hκ (sub_pos.mpr hA.2)
    nlinarith
  have hC2 : κ * C < 2 * Real.pi := by
    have hpos : 0 < κ * (α - C) :=
      mul_pos hκ (sub_pos.mpr hC.2)
    nlinarith
  have hn0 : (n : ℝ) = 0 := by
    have hpi : 0 < 2 * Real.pi :=
      mul_pos (by norm_num) Real.pi_pos
    by_contra hnzero
    rcases lt_or_gt_of_ne hnzero with hnneg | hnpos
    · have hnle : (n : ℝ) ≤ -1 := by
        have hnnegZ : n < 0 := by exact_mod_cast hnneg
        have hnleZ : n ≤ -1 := by omega
        exact_mod_cast hnleZ
      nlinarith
    · have hnge : 1 ≤ (n : ℝ) := by
        have hnposZ : 0 < n := by exact_mod_cast hnpos
        have hngeZ : 1 ≤ n := by omega
        exact_mod_cast hngeZ
      nlinarith
  have hAC : A = C := by
    have hnzero' : n = 0 := by exact_mod_cast hn0
    rw [hnzero'] at hnre
    norm_num at hnre
    exact hnre.resolve_right (ne_of_gt hκ)
  exact ⟨hAC, rfl⟩

/-- Inverse radial coordinate for a positive power. -/
noncomputable def unpoweredRadius (κ : ℝ) (z : ℂ) : ℝ :=
  ‖z‖ ^ κ⁻¹

theorem unpoweredRadius_pos
    {κ : ℝ} (z : ℂ) (hz : z ≠ 0) :
    0 < unpoweredRadius κ z :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _

theorem unpoweredRadius_rpow
    {κ : ℝ} (hκ : κ ≠ 0) (z : ℂ) :
    (unpoweredRadius κ z) ^ κ = ‖z‖ := by
  unfold unpoweredRadius
  rw [← Real.rpow_mul (norm_nonneg z)]
  rw [inv_mul_cancel₀ hκ, Real.rpow_one]

/-- Unwrapped inverse angle of a nonzero powered cone value. -/
noncomputable def unpoweredAngle
    (κ α : ℝ) (z : ℂ)
    (hκ : 0 < κ) (hκα : κ * α = 2 * Real.pi) :
    Set.Ico (0 : ℝ) α :=
  ⟨nonnegativeArg z / κ,
    div_nonneg (nonnegativeArg_nonneg z) hκ.le,
    by
      apply (div_lt_iff₀ hκ).mpr
      rw [mul_comm α κ, hκα]
      exact nonnegativeArg_lt_two_pi z⟩

theorem conePolarValue_unpowered
    {κ α : ℝ} (z : ℂ) (hz : z ≠ 0)
    (hκ : 0 < κ) (hκα : κ * α = 2 * Real.pi) :
    conePolarValue κ
        (unpoweredAngle κ α z hκ hκα : ℝ)
        (unpoweredRadius κ z) = z := by
  let r := unpoweredRadius κ z
  have hr : 0 < r := unpoweredRadius_pos z hz
  have hrpow : r ^ κ = ‖z‖ :=
    unpoweredRadius_rpow (ne_of_gt hκ) z
  have hangle :
      κ * (unpoweredAngle κ α z hκ hκα : ℝ) =
        nonnegativeArg z := by
    dsimp only [unpoweredAngle]
    field_simp [ne_of_gt hκ]
  rw [conePolarValue, hrpow, hangle,
    exp_I_nonnegativeArg_eq_unit z hz]
  push_cast
  field_simp [norm_ne_zero_iff.mpr hz]

end PolygonalEndpointPolar
end SdpBounds
