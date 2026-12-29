import BlockFlow.Gen.BregGrid.ScalarRoot
import Engine.FixedGridEquationBracket

/-! Quantitative interpretation of the computed finite bracket. The
positive endpoint is exact when its capped power fits. The negative
endpoint is rounded toward the interior of the represented domain;
its displacement from the true domain bracket is bounded using the
error in h and its reciprocal margin. -/

namespace BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Equation Engine.GridBracket

namespace EquationParams

noncomputable def idealLo (h : ℝ) (k : Nat) : ℝ := -(1 - 1 / (2 : ℝ) ^ k) / h

noncomputable def bracketError (S : Nat) (e alpha : ℝ) : ℝ := 1 / (S : ℝ) + e / (alpha * alpha)

theorem bracket_eq (x : BracketInput) (hu : 2 ^ up x ≤ powerCap x)
    (hd : 2 ^ down x ≤ powerCap x) : bracket x = bracketWith x (2 ^ up x) (2 ^ down x) := by
  simp only [bracket, Engine.Library.cappedPower_of_le hu, Engine.Library.cappedPower_of_le hd]

theorem bracket_hi (x : BracketInput) (hS : 0 < x.1) (hu : 2 ^ up x ≤ powerCap x) :
    hi (bracket x) = (2 : ℝ) ^ up x := by
  have hs : (x.1 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  unfold hi lo bracket bracketWith lower span
  rw [Engine.Library.cappedPower_of_le hu]
  simp only [value, raw, Nat.cast_zero, zero_sub, point, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp
  ring

/-- With an adequate down power and positive represented h, the lower
endpoint lies at most one grid unit inside the exact represented bracket. -/
theorem bracket_lo_round (x : BracketInput) (hS : 0 < x.1)
    (hd : 2 ^ down x ≤ powerCap x) (hh : 0 < value x.1 x.2.1.2.2.2.1) :
    0 ≤ lo (bracket x) - idealLo (value x.1 x.2.1.2.2.2.1) (down x) ∧
      lo (bracket x) - idealLo (value x.1 x.2.1.2.2.2.1) (down x) ≤ 1 / (x.1 : ℝ) := by
  let S := x.1
  let k : Nat := 2 ^ down x
  let Hn := hNumerator x
  let numer := S * S * (k - 1)
  let denom := Hn * k
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hp : 0 < k := by positivity
  have hk : (0 : ℝ) < k := by exact_mod_cast hp
  have hHn := Dyadic.point_normalized_magnitude x.1 x.2.1.2.2.2.1
  change point S Hn = |value x.1 x.2.1.2.2.2.1| at hHn
  rw [abs_of_pos hh] at hHn
  have hnum : (0 : ℝ) < Hn := by
    unfold point at hHn
    rw [← hHn] at hh
    by_contra! h
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg h hs.le)) hh
  have hden : 0 < denom := Nat.mul_pos (by exact_mod_cast hnum) hp
  have hlo : lo (bracket x) = -(↑(numer / denom) : ℝ) / S := by
    unfold lo bracket bracketWith lower
    rw [Engine.Library.cappedPower_of_le hd]
    change value S (0,numer / denom) = _
    simp [value, raw]
  have heval : idealLo (value x.1 x.2.1.2.2.2.1) (down x) =
      -((numer : ℝ) / denom) / S := by
    rw [← hHn]
    unfold idealLo point numer denom
    have hk1 : 1 ≤ k := hp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one, Nat.cast_mul]
    rw [← show (k : ℝ) = (2 : ℝ) ^ down x by simp [k]]
    field_simp
  rw [hlo, heval]
  have hdiff := natDiv_remainder numer denom hden
  rw [show -(↑(numer / denom) : ℝ) / S - -((numer : ℝ) / denom) / S =
    (((numer : ℝ) / denom) - (↑(numer / denom) : ℝ)) / S by ring, hdiff]
  constructor
  · positivity
  · apply div_le_div_of_nonneg_right _ hs.le
    exact (div_le_one (show (0 : ℝ) < denom by exact_mod_cast hden)).2
      (by exact_mod_cast (Nat.mod_lt numer hden).le)

theorem bracket_lo_nonpos (x : BracketInput) : lo (bracket x) ≤ 0 := by
  unfold lo bracket bracketWith lower value raw
  exact div_nonpos_of_nonpos_of_nonneg (by simp) (Nat.cast_nonneg _)

/-- Perturbing h affects the negative endpoint through reciprocal error.
The true endpoint and computed endpoint are both finite. -/
theorem bracket_lo_error (x : BracketInput) {h e alpha : ℝ} (hS : 0 < x.1)
    (hd : 2 ^ down x ≤ powerCap x) (ha : 0 < alpha)
    (hh : alpha ≤ h) (hh' : alpha ≤ value x.1 x.2.1.2.2.2.1)
    (he : |value x.1 x.2.1.2.2.2.1 - h| ≤ e) :
    |lo (bracket x) - idealLo h (down x)| ≤ bracketError x.1 e alpha := by
  let q := 1 - 1 / (2 : ℝ) ^ down x
  have hpow : (1 : ℝ) ≤ 2 ^ down x := one_le_pow₀ (by norm_num)
  have hq : 0 ≤ q := by
    unfold q
    exact sub_nonneg.mpr (div_le_one (by positivity) |>.2 hpow)
  have hq' : q ≤ 1 := by
    unfold q
    linarith [show 0 ≤ 1 / (2 : ℝ) ^ down x by positivity]
  have hr := bracket_lo_round x hS hd (ha.trans_le hh')
  have hr' : |lo (bracket x) - idealLo (value x.1 x.2.1.2.2.2.1) (down x)| ≤ 1 / (x.1 : ℝ) := by
    rw [abs_of_nonneg hr.1]
    exact hr.2
  have hp := Engine.RealQuotientBounds.error (show |-q - -q| ≤ 0 by simp) he ha ha hh hh'
  simp only [zero_div, zero_add, abs_neg,abs_of_nonneg hq] at hp
  have hp' : |idealLo (value x.1 x.2.1.2.2.2.1) (down x) - idealLo h (down x)| ≤
      e / (alpha * alpha) := by
    change |-q / value x.1 x.2.1.2.2.2.1 - -q / h| ≤ _
    exact hp.trans (div_le_div_of_nonneg_right (by
      simpa using mul_le_mul_of_nonneg_right hq' ((abs_nonneg _).trans he)) (by positivity))
  exact (abs_sub_le _ _ _).trans (add_le_add hr' hp')

/-- The computed lower point's magnitude is bounded by the reciprocal
margin of the represented h. -/
theorem bracket_lo_abs (x : BracketInput) {alpha : ℝ} (hS : 0 < x.1)
    (hd : 2 ^ down x ≤ powerCap x) (ha : 0 < alpha)
    (hh' : alpha ≤ value x.1 x.2.1.2.2.2.1) : |lo (bracket x)| ≤ 1 / alpha := by
  have hr := bracket_lo_round x hS hd (ha.trans_le hh')
  rw [abs_of_nonpos (bracket_lo_nonpos x)]
  have hq : 1 - 1 / (2 : ℝ) ^ down x ≤ 1 := by
    linarith [show 0 ≤ 1 / (2 : ℝ) ^ down x by positivity]
  calc
    _ ≤ (1 - 1 / (2 : ℝ) ^ down x) / value x.1 x.2.1.2.2.2.1 := by
      unfold idealLo at hr
      rw [neg_div] at hr
      linarith [hr.1]
    _ ≤ 1 / value x.1 x.2.1.2.2.2.1 := div_le_div_of_nonneg_right hq (ha.trans_le hh').le
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_one ha hh'

end EquationParams
end BlockFlow.Gen.BregGrid
