import BlockFlow.Approx.Level.AuxBoundsWork

/-!
# Polynomial logarithmic response envelope

Combine the explicit response budgets of D26. The count of residual
calls is linear in logCount and the logarithm of r+8, and we use a
coarser bound linear in (r+8)·logCount. The inverse accuracy contributes
one such factor, the auxiliary quality, and the inverse fairness error.
Squaring it for MWU and multiplying by the call count gives logarithmic
exponent 74. The symmetric corrections have the smaller exponent 64.
-/

namespace BlockFlow.Approx.Level

/-- Fixed numerical coefficient of the auxiliary quality envelope. -/
def auxQualityCoeff : ℕ := 11 * 364 * 256 * 3234816 * 360 * 36 * 14976 * 829440 ^ 12

/-- Fixed numerical coefficient of the inverse-accuracy envelope. -/
def invFairAccuracyCoeff : ℕ := 24 * 729 * auxQualityCoeff * 18 * 829440 ^ 2

-- Sketch: The logarithm of r+8 is at most r+8. All constant, logarithmic,
-- and error-exponent terms in the call bound are absorbed by 729(r+8)logCount.
theorem fairCallsBound_monomial (B r : ℕ) : fairCallsBound B r ≤ 729 * (r + 8) * logCount B := by
  have hL : 1 ≤ logCount B := logCount_pos B
  have hR : 1 ≤ r + 8 := by omega
  have h1 : 1 ≤ (r + 8) * logCount B := Nat.mul_le_mul hR hL
  have hL' : logCount B ≤ (r + 8) * logCount B := by
    simpa using Nat.mul_le_mul_right (logCount B) hR
  have hR' : r + 8 ≤ (r + 8) * logCount B := by
    simpa using Nat.mul_le_mul_left (r + 8) hL
  have hclog : Nat.clog 2 (r + 8) ≤ r + 8 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    _ ≤ 4 * (160 + 16 * logCount B + 6 * Nat.clog 2 (r + 8)) + 1 := fairCallsBound_polylog B r
    _ ≤ 729 * ((r + 8) * logCount B) := by omega
    _ = _ := by ring

-- Sketch: Multiply the call count, quality envelope, and inverse ε bounds.
-- Their logarithmic exponents add to 1+31+4=36.
theorem invFairAccuracyBound_polylog (B r : ℕ) :
    invFairAccuracyBound B r ≤ invFairAccuracyCoeff * (r + 8) ^ 15 * logCount B ^ 36 := by
  unfold invFairAccuracyBound
  calc
    _ ≤ 24 * (729 * (r + 8) * logCount B) * (auxQualityCoeff * (r + 8) ^ 12 * logCount B ^ 31) *
        (18 * 829440 ^ 2 * (r + 8) ^ 2 * logCount B ^ 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (fairCallsBound_monomial B r))
        (auxQualityBound_polylog B r)) (invEpsBound_polylog B r).le
    _ = _ := by unfold invFairAccuracyCoeff; ring

-- Sketch: Square the inverse accuracy and multiply by 8 logCount. The outer
-- budget multiplies by one more error-exponent and logarithmic factor. The
-- correction term squares q and multiplies by the logarithmic depth.
theorem fairResponsesBound_polylog (B r : ℕ) : fairResponsesBound B r ≤
    (729 * 8 * 36 ^ 2 * invFairAccuracyCoeff ^ 2) * (r + 8) ^ 31 * logCount B ^ 74 +
      (16 * 72 ^ 2 * auxQualityCoeff ^ 2) * (r + 8) ^ 24 * logCount B ^ 64 := by
  unfold fairResponsesBound residualMWUBound correctionMWUBound
  apply Nat.add_le_add
  · calc
      _ ≤ (729 * (r + 8) * logCount B) *
          (8 * logCount B * (36 * (invFairAccuracyCoeff * (r + 8) ^ 15 * logCount B ^ 36)) ^ 2) :=
        Nat.mul_le_mul (fairCallsBound_monomial B r) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (invFairAccuracyBound_polylog B r)) _))
      _ = _ := by ring
  · calc
      _ ≤ 2 * logCount B * (8 * logCount B * (72 * (auxQualityCoeff * (r + 8) ^ 12 * logCount B ^ 31)) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.mul_le_mul_left _ (auxQualityBound_polylog B r)) _))
      _ = _ := by ring

end BlockFlow.Approx.Level
