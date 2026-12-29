import BlockFlow.Ipm.Driver.PowerEstimates
import BlockFlow.Rbcd.Ellipsoid.Solver.Monotone
import BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe.Contract

/-! # WP1e: abstract polynomial arithmetic for the probe accuracy

Pure real inequalities, free of the call structure. -/
namespace BlockFlow.Ipm.Nonlinear.Cache.Live.ProbeSize
open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Oracle.ScaledProbe BlockFlow.Rbcd.Ellipsoid

section
variable {x : ℝ}

theorem one_le_pow' (hx : 2 ≤ x) (n : ℕ) : 1 ≤ x ^ n := one_le_pow₀ (by linarith)

/-- `ω ≥ x⁻ᵃ` and `T ≥ x⁻ᵗ` give a lower bound for the numerator of the accuracy. -/
theorem probe_core {ω T R A C : ℝ} {a t r s : ℕ} (hx : 2 ≤ x)
    (hω : 1 / x ^ a ≤ ω) (hω1 : ω ≤ 1) (hT : 1 / x ^ t ≤ T)
    (hR0 : 0 < R) (hR : R ≤ x ^ r) (hA0 : 0 ≤ A) (hA : A ≤ x ^ s)
    (hC0 : 0 ≤ C) (hC : C ≤ x ^ s) :
    1 / x ^ (a + t + r + s + 6) ≤ min (ω / 6) (T * ω / (12 * R)) / (1 + A + C * (ω / 3)) := by
  have hx0 : 0 < x := by linarith
  have hω0 : 0 < ω := lt_of_lt_of_le (by positivity) hω
  have h6 : (6 : ℝ) ≤ x ^ 3 := constant_le_power hx (by norm_num)
  have h12 : (12 : ℝ) ≤ x ^ 4 := constant_le_power hx (by norm_num)
  have hE1 : 1 / x ^ (a + t + r + 4) ≤ ω / 6 := by
    have := div_ge_inv_power (a := a) (b := 3) hx0 (by norm_num) hω h6
    exact (inv_power_le_of_le hx (by omega)).trans this
  have hE2 : 1 / x ^ (a + t + r + 4) ≤ T * ω / (12 * R) := by
    have h1 := mul_ge_inv_power hx0 hT hω
    have h2 : 12 * R ≤ x ^ (4 + r) := by
      have := mul_le_power (B := x) (x := 12) (y := R) (a := 4) (b := r) hx0.le h12 hR hR0.le
      exact this
    have h3 := div_ge_inv_power hx0 (by positivity) h1 h2
    exact (inv_power_le_of_le hx (by omega)).trans h3
  have hE := le_min hE1 hE2
  have hden : 1 + A + C * (ω / 3) ≤ x ^ (s + 2) := by
    have h1 : 1 ≤ x ^ s := one_le_pow' hx s
    have h2 : C * (ω / 3) ≤ x ^ s := by
      calc C * (ω / 3) ≤ C * 1 := mul_le_mul_of_nonneg_left (by linarith) hC0
        _ ≤ x ^ s := by linarith
    have h3 : 1 + A + C * (ω / 3) ≤ 3 * x ^ s := by linarith
    refine h3.trans ?_
    rw [pow_add]
    have : (3 : ℝ) ≤ x ^ 2 := constant_le_power hx (by norm_num)
    nlinarith [pow_pos hx0 s]
  have hpos : 0 < 1 + A + C * (ω / 3) := by positivity
  have := div_ge_inv_power hx0 hpos hE hden
  rw [show a + t + r + s + 6 = (a + t + r + 4) + (s + 2) by omega]
  exact this

/-- The retained radius is inverse polynomial. -/
theorem retained_lower {ρ K tol μ : ℝ} {p k q m : ℕ} (hx : 2 ≤ x)
    (hρ : 1 / x ^ p ≤ ρ) (hK0 : 0 < K) (hK : K ≤ x ^ k)
    (htol : 1 / x ^ q ≤ tol) (hμ : 1 / x ^ m ≤ μ) :
    1 / x ^ (m + p + q + 2 * k + 1) ≤
      Solver.monotoneRadius (min 1 ρ) K tol μ := by
  have hx0 : 0 < x := by linarith
  have hρ1 : 1 / x ^ p ≤ min 1 ρ :=
    le_min (by rw [div_le_one (pow_pos hx0 _)]; exact one_le_pow' hx p) hρ
  have hs : 1 / x ^ (p + q + k) ≤ separationDistance (min 1 ρ) K tol := by
    unfold separationDistance
    refine le_min ((inv_power_le_of_le hx (by omega)).trans hρ1) ?_
    exact (inv_power_le_of_le hx (by omega)).trans (div_ge_inv_power hx0 hK0 htol hK)
  have hs2 : 1 / x ^ (p + q + k + 1) ≤ separationDistance (min 1 ρ) K tol / 2 := by
    have := div_ge_inv_power hx0 (by norm_num) hs (show (2 : ℝ) ≤ x ^ 1 by simpa using hx)
    exact this
  unfold Solver.monotoneRadius
  refine le_min ((inv_power_le_of_le hx (by omega)).trans hs2) ?_
  have h1 := mul_ge_inv_power hx0 hμ hs2
  have h2 := div_ge_inv_power hx0 hK0 h1 hK
  exact (inv_power_le_of_le hx (by omega)).trans h2

variable {k : ℕ}

/-- The margin factor is polynomial when the step and margin are inverse polynomial. -/
theorem marginFactor_le (d : Oracle.Data ℝ k) {ρ : ℝ} {p : ℕ} (hx : 2 ≤ x)
    (hh : 1 / x ^ 85 ≤ d.h) (hρ : 1 / x ^ p ≤ ρ) :
    marginFactor d ρ ≤ x ^ (85 + p) := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < d.h := lt_of_lt_of_le (by positivity) hh
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  unfold marginFactor
  have h1 := inv_le_power hx0 hh
  have h2 := inv_le_power hx0 hρ
  rw [show 1 / (d.h * ρ) = (1 / d.h) * (1 / ρ) by ring]
  exact mul_le_power hx0.le h1 h2 (by positivity)

theorem marginFactor_nonneg (d : Oracle.Data ℝ k) {ρ : ℝ} (hh : 0 < d.h) (hρ : 0 < ρ) :
    0 ≤ marginFactor d ρ := by
  unfold marginFactor; positivity

/-- The relative fee is polynomial. -/
theorem relFee_le (d : Oracle.Data ℝ k) {R ρ : ℝ} {p r l : ℕ} (hx : 2 ≤ x)
    (hh : 1 / x ^ 85 ≤ d.h) (hh4 : d.h ≤ x ^ 4) (hρ : 1 / x ^ p ≤ ρ)
    (hR0 : 0 ≤ R) (hR : R ≤ x ^ r) (hk : (k : ℝ) ≤ x ^ l) :
    relFee d R ρ 1 ≤ x ^ (89 + p + l + r) := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < d.h := lt_of_lt_of_le (by positivity) hh
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hmf := marginFactor_le d hx hh hρ
  have hdisp : displacement d R ≤ x ^ (4 + r) := mul_le_power hx0.le hh4 hR hR0
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkd : (k : ℝ) * displacement d R ≤ x ^ (l + (4 + r)) :=
    mul_le_power hx0.le hk hdisp (by unfold displacement; positivity)
  unfold relFee
  rw [one_mul, mul_assoc]
  have := mul_le_power hx0.le hmf hkd (by unfold displacement; positivity)
  refine this.trans (le_of_eq ?_)
  congr 1; omega

/-- The absolute fee is polynomial, uniformly in the rate (which is at least one). -/
theorem absFee_le (d : Oracle.Data ℝ k) {rate R ρ G A P T D : ℝ} {p r l g : ℕ} (hx : 2 ≤ x)
    (hh : 1 / x ^ 85 ≤ d.h) (hh4 : d.h ≤ x ^ 4) (hα : 1 ≤ d.alpha) (hrate : 1 ≤ rate)
    (hρ : 1 / x ^ p ≤ ρ) (hR0 : 0 ≤ R) (hR : R ≤ x ^ r) (hk : (k : ℝ) ≤ x ^ l)
    (hG0 : 0 ≤ G) (hG : G ≤ x ^ g) (hA0 : 0 ≤ A) (hA : A ≤ x ^ g)
    (hP0 : 0 ≤ P) (hP : P ≤ x ^ g) (hT0 : 0 ≤ T) (hT : T ≤ x ^ g)
    (hD0 : 0 ≤ D) (hD : D ≤ x ^ g) :
    absFee d rate R ρ G A P T D 1 ≤ x ^ (263 + 2 * p + g + l + r) := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < d.h := lt_of_lt_of_le (by positivity) hh
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hmf := marginFactor_le d hx hh hρ
  have hmf0 := marginFactor_nonneg d hh0 hρ0
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdisp0 : 0 ≤ displacement d R := by unfold displacement; positivity
  have hdisp : displacement d R ≤ x ^ (4 + r) := mul_le_power hx0.le hh4 hR hR0
  have hkd : (k : ℝ) * displacement d R ≤ x ^ (l + (4 + r)) :=
    mul_le_power hx0.le hk hdisp hdisp0
  have hkd0 : 0 ≤ (k : ℝ) * displacement d R := by positivity
  have hden : d.h ≤ den d rate := by
    unfold den
    have : 1 ≤ d.alpha * rate := by nlinarith
    nlinarith
  have hden0 : 0 < den d rate := lt_of_lt_of_le hh0 hden
  have hinv : 1 / den d rate ≤ x ^ 85 :=
    (one_div_le_one_div_of_le hh0 hden).trans (inv_le_power hx0 hh)
  have hmfT : marginFactor d ρ * T ≤ x ^ (85 + p + g) := mul_le_power hx0.le hmf hT hT0
  have hlift : ∀ {y : ℝ} {e : ℕ}, y ≤ x ^ e → e ≤ 85 + p + g → y ≤ x ^ (85 + p + g) :=
    fun hy he => hy.trans (pow_le_pow_right₀ (by linarith) he)
  have hoth : otherBound d ρ A P T ≤ x ^ (87 + p + g) := by
    unfold otherBound
    have h1 := add_le_power_succ hx (hlift hA (by omega)) (hlift hP (by omega))
    have h2 := add_le_power_succ hx (h1.trans (pow_le_pow_right₀ (by linarith) (by omega)) :
      A + P ≤ x ^ (85 + p + g + 1)) (hmfT.trans (pow_le_pow_right₀ (by linarith) (by omega)))
    exact h2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hoth0 : 0 ≤ otherBound d ρ A P T := by unfold otherBound; positivity
  have heq : absFee d rate R ρ G A P T D 1 =
      (marginFactor d ρ * G + marginFactor d ρ * ((k : ℝ) * displacement d R) *
        otherBound d ρ A P T) * (1 / den d rate) +
      marginFactor d ρ * ((k : ℝ) * displacement d R) * D := by
    unfold absFee
    field_simp
    ring
  rw [heq]
  have t1 : marginFactor d ρ * G ≤ x ^ (85 + p + g) := mul_le_power hx0.le hmf hG hG0
  have t2 : marginFactor d ρ * ((k : ℝ) * displacement d R) * otherBound d ρ A P T ≤
      x ^ ((85 + p + (l + (4 + r))) + (87 + p + g)) :=
    mul_le_power hx0.le (mul_le_power hx0.le hmf hkd hkd0) hoth hoth0
  have t12 : marginFactor d ρ * G + marginFactor d ρ * ((k : ℝ) * displacement d R) *
      otherBound d ρ A P T ≤ x ^ (177 + 2 * p + g + l + r) := by
    have := add_le_power_succ (B := x) (a := 176 + 2 * p + g + l + r) hx
      (t1.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (t2.trans (le_of_eq (by congr 1; omega)))
    exact this.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have t12' : (marginFactor d ρ * G + marginFactor d ρ * ((k : ℝ) * displacement d R) *
      otherBound d ρ A P T) * (1 / den d rate) ≤ x ^ ((177 + 2 * p + g + l + r) + 85) := by
    refine mul_le_power hx0.le t12 hinv (by positivity)
  have t3 : marginFactor d ρ * ((k : ℝ) * displacement d R) * D ≤
      x ^ ((85 + p + (l + (4 + r))) + g) :=
    mul_le_power hx0.le (mul_le_power hx0.le hmf hkd hkd0) hD hD0
  have := add_le_power_succ (B := x) (a := 262 + 2 * p + g + l + r) hx
    (t12'.trans (le_of_eq (by congr 1; omega)))
    (t3.trans (pow_le_pow_right₀ (by linarith) (by omega)))
  exact this.trans (pow_le_pow_right₀ (by linarith) (by omega))

end
end BlockFlow.Ipm.Nonlinear.Cache.Live.ProbeSize
