import BlockFlow.Ipm.Driver.ScalarGridSettings
import BlockFlow.Gen.BregGrid.PricePrecision

/-! Public working precision for the nested predictor and block
coefficient construction. The primitive error is smaller than the
scalar-root coefficient allowance by the full conservative nested
amplification. These choices depend only on the data scale and k. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Ipm.GridTrim

noncomputable def blockMagnitude (R : ℝ) (k : Nat) : ℝ := dyadicScale R ^ (4 * k + 100)

/-- Static coefficient error and one grid unit are bounded by this
reference precision. A finer physical grid can accommodate prior
finite arithmetic when needed. -/
noncomputable def blockGridError (R : ℝ) (k : Nat) : ℝ := 1 / dyadicScale R ^ (106 * k + 3286)
noncomputable def blockGridMin (R : ℝ) (k : Nat) : Nat := gridAt R (106 * k + 3286)

/-- Error allowed in a computed predictor before the next sparse row
reduction. -/
noncomputable def predictedError (R : ℝ) (k : Nat) : ℝ :=
  16384 * (blockMagnitude R k) ^ 6 * blockGridError R k

noncomputable def blockCoeffsError (R : ℝ) (k : Nat) : ℝ :=
  4096 * (blockMagnitude R k) ^ 5 * predictedError R k

/-- Public inverse cap for prices and public numerator cap for the
cached predictor call. The latter is chosen from the physical grid
exponent g and bounds the actual represented current price. -/
noncomputable def blockPriceCap (R : ℝ) (k : Nat) : Nat := gridAt R (4 * k + 102)
noncomputable def blockNumeratorCap (R : ℝ) (k g : Nat) : Nat := gridAt R (g + 4 * k + 101)

theorem blockGridError_of_scale {R : ℝ} {k Sg : Nat} (hR : 2 ≤ R)
    (hS : blockGridMin R k ≤ Sg) : 1 / (Sg : ℝ) ≤ blockGridError R k := by
  have hB : 0 < dyadicScale R := by linarith [le_dyadicScale R]
  have hh : dyadicScale R ^ (106 * k + 3286) ≤ (Sg : ℝ) := by
    change gridAt R (106 * k + 3286) ≤ Sg at hS
    rw [← gridAt_cast]
    exact_mod_cast hS
  exact div_le_div_of_nonneg_left zero_le_one (pow_pos hB _) hh

theorem blockGridMin_finer (R : ℝ) (k : Nat) : scalarGridMin R k ≤ blockGridMin R k :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

theorem blockMagnitude_ge {R : ℝ} (hR : 2 ≤ R) (k : Nat) : 1 ≤ blockMagnitude R k :=
  one_le_pow₀ (by linarith [le_dyadicScale R])

theorem blockPriceCap_enough {R : ℝ} (hR : 2 ≤ R) (k : Nat) :
    2 * (1 + blockMagnitude R k) ≤ (blockPriceCap R k : ℝ) := by
  let B := dyadicScale R
  let M := blockMagnitude R k
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hM : 1 ≤ M := blockMagnitude_ge hR k
  rw [blockPriceCap,gridAt_cast]
  calc
    _ ≤ 4 * M := by linarith
    _ ≤ B ^ 2 * M := mul_le_mul_of_nonneg_right (constant_le_power hB (by norm_num)) (by linarith)
    _ = _ := by unfold M blockMagnitude B; rw [← pow_add]; congr 1; omega

/-- All nested coefficient errors fit the earlier scalar root budget.
The primitive and observed error scales are both at most one. -/
theorem blockGrid_budget {R : ℝ} (hR : 2 ≤ R) (k : Nat) :
    blockCoeffsError R k ≤ scalarGridError R k ∧ predictedError R k ≤ 1 ∧
      blockGridError R k ≤ predictedError R k ∧ blockGridError R k ≤ 1 ∧
      4096 * (blockMagnitude R k) ^ 5 * blockGridError R k ≤ 1 / 4 := by
  let B := dyadicScale R
  let M := blockMagnitude R k
  let q := blockGridError R k
  let y := predictedError R k
  let e := blockCoeffsError R k
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hM : 1 ≤ M := blockMagnitude_ge hR k
  have hq : 0 ≤ q := by unfold q blockGridError; positivity
  have hM0 : 0 ≤ M := by linarith
  have hy : 0 ≤ y := by change 0 ≤ 16384 * M ^ 6 * q; positivity
  have he : e ≤ scalarGridError R k := by
    change 4096 * M ^ 5 * (16384 * M ^ 6 * q) ≤ _
    rw [show 4096 * M ^ 5 * (16384 * M ^ 6 * q) = (2 : ℝ) ^ 26 * M ^ 11 * q by ring]
    have hconst : (2 : ℝ) ^ 26 ≤ B ^ 26 := pow_le_pow_left₀ (by norm_num) hB _
    calc
      _ ≤ B ^ 26 * M ^ 11 * q := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hconst (by positivity)) hq
      _ = _ := by
        have eq : B ^ 26 * M ^ 11 = B ^ (44 * k + 1126) := by
          unfold M blockMagnitude B
          rw [← pow_mul,← pow_add,show 26 + (4 * k + 100) * 11 = 44 * k + 1126 by omega]
        rw [eq]
        change B ^ (44 * k + 1126) * (1 / B ^ (106 * k + 3286)) = 1 / B ^ (62 * k + 2160)
        rw [show B ^ (106 * k + 3286) = B ^ (44 * k + 1126) * B ^ (62 * k + 2160) by
          rw [← pow_add, show 106 * k + 3286 = (44 * k + 1126) + (62 * k + 2160) by omega]]
        field_simp
  have hyE : y ≤ e := by
    change y ≤ 4096 * M ^ 5 * y
    have hpow : 1 ≤ M ^ 5 := one_le_pow₀ hM
    nlinarith [mul_le_mul_of_nonneg_right hpow hy]
  have he1 : scalarGridError R k ≤ 1 := by
    unfold scalarGridError
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by linarith))
  have hy1 := hyE.trans (he.trans he1)
  have hqy : q ≤ y := by
    change q ≤ 16384 * M ^ 6 * q
    have hp : 1 ≤ M ^ 6 := one_le_pow₀ hM
    nlinarith [mul_le_mul_of_nonneg_right hp hq]
  have hsmall : 4096 * M ^ 5 * q ≤ 1 / 4 := by
    have hp : M ^ 5 ≤ M ^ 6 := pow_le_pow_right₀ hM (by decide)
    have hh := mul_le_mul_of_nonneg_right hp hq
    change 16384 * M ^ 6 * q ≤ 1 at hy1
    linarith
  exact ⟨he,hy1,hqy,hqy.trans hy1,hsmall⟩

end BlockFlow.Ipm.Driver
