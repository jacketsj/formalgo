import Mathlib

/-!
# L1: dyadic enlargement of the input scale

Paper §6 uses inverse-polynomial accuracy and logarithmically many
scale changes and refinements. Round the input scale R up to the
least power of two B≥R. Powers of B then give polynomial bounds and
inverse-polynomial precision with explicit logarithmic exponents.
-/

namespace BlockFlow.Gen

/-- The number of binary doublings needed to reach R from 1. -/
noncomputable def scaleBits (R : ℝ) : ℕ := Nat.clog 2 ⌈R⌉₊

/-- The dyadic scale B. -/
noncomputable def dyadicScale (R : ℝ) : ℝ := 2 ^ scaleBits R

/-- The dyadic scale dominates R. -/
-- Sketch: Nat.le_pow_clog bounds the ceil-rounded R.
theorem le_dyadicScale (R : ℝ) : R ≤ dyadicScale R := by
  apply (Nat.le_ceil R).trans
  unfold dyadicScale scaleBits
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈R⌉₊

/-- For the input scales R≥2, the doubling count is positive. -/
-- Sketch: If the count were zero, the dominating dyadic scale would be 1.
theorem scaleBits_pos {R : ℝ} (hR : 2 ≤ R) : 0 < scaleBits R := by
  have h := le_dyadicScale R
  by_contra! hnot
  have hzero : scaleBits R = 0 := by omega
  simp [dyadicScale, hzero] at h
  linarith

/-- The dyadic enlargement is within a factor two of the input scale. -/
-- Sketch: By minimality of the ceiling logarithm, the previous power
-- of two lies below ceil(R), hence strictly below R.
theorem dyadicScale_lt_twice {R : ℝ} (hR : 2 ≤ R) : dyadicScale R < 2 * R := by
  have hp := scaleBits_pos hR
  have hk : scaleBits R - 1 < Nat.clog 2 ⌈R⌉₊ := by
    change scaleBits R - 1 < scaleBits R
    omega
  have hn := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hk
  have hnt : (2 : ℕ) ^ (scaleBits R - 1) + 1 ≤ ⌈R⌉₊ := by omega
  have hcast : (2 : ℝ) ^ (scaleBits R - 1) + 1 ≤ (⌈R⌉₊ : ℝ) := by exact_mod_cast hnt
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ R by linarith)
  have hprev : (2 : ℝ) ^ (scaleBits R - 1) < R := by linarith
  unfold dyadicScale
  have heq : (2 : ℝ) ^ scaleBits R = 2 ^ (scaleBits R - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [heq]
  linarith

/-- Any integer power of B has the corresponding count of binary doublings. -/
-- Sketch: Expand B and use the power multiplication identity.
theorem dyadicScale_pow (R : ℝ) (k : ℕ) :
    dyadicScale R ^ k = (2 : ℝ) ^ (k * scaleBits R) := by
  rw [dyadicScale, ← pow_mul, Nat.mul_comm]

/-- The doubling count is logarithmic in the data scale. -/
-- Sketch: Take base-two logarithms of B<2R and expand both sides.
theorem scaleBits_log {R : ℝ} (hR : 2 ≤ R) : (scaleBits R : ℝ) ≤ Real.logb 2 R + 1 := by
  have hB : 0 < dyadicScale R := by unfold dyadicScale; positivity
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hB
    (dyadicScale_lt_twice hR).le
  rw [dyadicScale, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    Real.logb_mul (by norm_num) (by linarith : R ≠ 0),
    Real.logb_self_eq_one (by norm_num)] at hle
  linarith

end BlockFlow.Gen
