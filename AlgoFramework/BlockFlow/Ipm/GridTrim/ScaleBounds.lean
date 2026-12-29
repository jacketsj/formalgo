import BlockFlow.Gen.Dyadic
import Mathlib.Tactic

/-! A concrete polynomial grid for the approximate trim. The active
state bounds are coefficients ≤ B, flows ≤ B ^ 10, group loads ≤ B ^ 12,
and lifted load ≥ B^-25. A grid of resolution B^-52 leaves the stated
comparison and bisection margins. -/

namespace BlockFlow.Ipm.GridTrim

open BlockFlow.Gen

/-- The common integer denominator at the public dyadic scale. -/
noncomputable def gridScale (R : ℝ) : Nat := 2 ^ (52 * scaleBits R)

theorem gridScale_pos (R : ℝ) : 0 < gridScale R := Nat.pow_pos (by decide : 0 < 2)

theorem gridScale_cast (R : ℝ) : (gridScale R : ℝ) = dyadicScale R ^ 52 := by
  unfold gridScale
  rw [Nat.cast_pow, Nat.cast_ofNat, ← dyadicScale_pow]

private theorem two_pow_le (B : ℝ) (hB : 2 ≤ B) (n : Nat) : (2 : ℝ) ^ n ≤ B ^ n :=
  pow_le_pow_left₀ (by norm_num) hB n

private theorem eight_le_cube (B : ℝ) (hB : 2 ≤ B) : 8 ≤ B ^ 3 := by
  have h := two_pow_le B hB 3
  norm_num at h
  exact h

private theorem four_le_square (B : ℝ) (hB : 2 ≤ B) : 4 ≤ B ^ 2 := by
  have h := two_pow_le B hB 2
  norm_num at h
  exact h

private theorem one_le_power (B : ℝ) (hB : 2 ≤ B) (n : Nat) : 1 ≤ B ^ n :=
  one_le_pow₀ (by linarith)

theorem grid_load_error (B : ℝ) (hB : 2 ≤ B) :
    1 / B ^ 52 ≤ (1 / B ^ 25) / 10 := by
  have hpos : 0 < B := by linarith
  have h4 : 10 ≤ B ^ 4 := by
    have h := two_pow_le B hB 4
    norm_num at h
    linarith
  have hpow : 10 * B ^ 25 ≤ B ^ 52 := calc
    _ ≤ B ^ 4 * B ^ 25 := mul_le_mul_of_nonneg_right h4 (pow_nonneg hpos.le _)
    _ = B ^ 29 := by ring
    _ ≤ B ^ 52 := pow_le_pow_right₀ (by linarith) (by decide)
  rw [show (1 / B ^ 25) / 10 = 1 / (10 * B ^ 25) by ring]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hpow

private theorem one_over_28 (B : ℝ) (hB : 2 ≤ B) : 1 / B ^ 28 ≤ (1 / B ^ 25) / 8 := by
  have hpos : 0 < B := by linarith
  have hpow : 8 * B ^ 25 ≤ B ^ 28 := calc
    _ ≤ B ^ 3 * B ^ 25 := mul_le_mul_of_nonneg_right (eight_le_cube B hB) (pow_nonneg hpos.le _)
    _ = _ := by ring
  rw [show (1 / B ^ 25) / 8 = 1 / (8 * B ^ 25) by ring]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hpow

/-- The grid spacing controls a whole group's Lipschitz factor. -/
theorem grid_spacing (B : ℝ) (hB : 2 ≤ B) :
    B ^ 24 / B ^ 52 ≤ (1 / B ^ 25) / 8 := by
  have hpos : 0 < B := by linarith
  rw [show B ^ 24 / B ^ 52 = 1 / B ^ 28 by field_simp]
  exact one_over_28 B hB

/-- The coefficient, flow and multiplication rounding errors yield
a common product error B ^ 12 / S. -/
theorem grid_product_error (B : ℝ) (hB : 2 ≤ B) :
    1 / B ^ 52 + (1 / B ^ 52) * (1 / B ^ 52) + B * (1 / B ^ 52) +
      (1 / B ^ 52) * B ^ 10 ≤ B ^ 12 / B ^ 52 := by
  let q := 1 / B ^ 52
  have hpos : 0 < B := by linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := (div_le_one (pow_pos hpos _)).mpr (one_le_power B hB 52)
  have hq2 : q * q ≤ q := by simpa using mul_le_mul_of_nonneg_left hq1 hq
  have hB10 : 1 ≤ B ^ 10 := one_le_power B hB 10
  have hb : B ≤ B ^ 10 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ B by linarith) (show 1 ≤ (10:Nat) by decide)
  have h₁ := mul_le_mul_of_nonneg_right hB10 hq
  have h₂ := mul_le_mul_of_nonneg_right hb hq
  change q + q * q + B * q + q * B ^ 10 ≤ _
  have hmain : q + q * q + B * q + q * B ^ 10 ≤ 4 * B ^ 10 * q := by nlinarith
  apply hmain.trans
  have hmul := mul_le_mul_of_nonneg_right (four_le_square B hB) (pow_nonneg hpos.le 10)
  have hmul' := mul_le_mul_of_nonneg_right hmul hq
  calc
    4 * B ^ 10 * q ≤ B ^ 2 * B ^ 10 * q := hmul'
    _ = _ := by unfold q; ring

/-- The represented product itself fits the cap B ^ 12. -/
theorem grid_product_cap (B : ℝ) (hB : 2 ≤ B) :
    B ^ 11 + B ^ 12 / B ^ 52 ≤ B ^ 12 := by
  have hpos : 0 < B := by linarith
  have hsm : B ^ 12 / B ^ 52 ≤ 1 :=
    (div_le_one (pow_pos hpos _)).mpr (pow_le_pow_right₀ (by linarith) (by decide))
  calc
    _ ≤ B ^ 11 + 1 := add_le_add le_rfl hsm
    _ ≤ 2 * B ^ 11 := by linarith [one_le_power B hB 11]
    _ ≤ B * B ^ 11 := mul_le_mul_of_nonneg_right hB (pow_nonneg hpos.le _)
    _ = _ := by ring

/-- At most B rows contribute to a group. The sum-rounding error is
smaller than one eighth of the minimum lifted load. -/
theorem grid_sum_error (B : ℝ) (hB : 2 ≤ B) :
    B * (B ^ 12 / B ^ 52 + (1 + B ^ 12) / B ^ 52) ≤ (1 / B ^ 25) / 8 := by
  have hpos : 0 < B := by linarith
  have hnum : 1 + 2 * B ^ 12 ≤ B ^ 14 := calc
    _ ≤ 3 * B ^ 12 := by linarith [one_le_power B hB 12]
    _ ≤ B ^ 2 * B ^ 12 := mul_le_mul_of_nonneg_right
      (by linarith [four_le_square B hB]) (pow_nonneg hpos.le _)
    _ = _ := by ring
  calc
    _ = B * (1 + 2 * B ^ 12) / B ^ 52 := by ring
    _ ≤ B * B ^ 14 / B ^ 52 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum hpos.le) (pow_nonneg hpos.le _)
    _ = 1 / B ^ 37 := by field_simp
    _ ≤ 1 / B ^ 28 := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by linarith) (by decide))
    _ ≤ _ := one_over_28 B hB

end BlockFlow.Ipm.GridTrim
