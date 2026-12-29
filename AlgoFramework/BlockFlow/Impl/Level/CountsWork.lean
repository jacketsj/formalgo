import BlockFlow.Impl.Level.Counts

/-!
# Explicit integer schedule setup bound

The natural ratios used by the level setup have polynomial envelopes
in the public size. Their logarithms cost only the public error exponent
times the logarithm of that size. The retained round and recursion
counts can therefore be computed before any recursive parent.
-/

namespace BlockFlow.Impl.Level

open BlockFlow.Approx.Level

-- Sketch: Bound each factor in the natural ratio by B+1, then
-- raise the common dyadic envelope to the sum of the exponents.
theorem roundRatio_log (B r n m : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    Nat.clog 2 (roundRatio n m B r) ≤ 2 + Nat.clog 2 (B + 1) * (r + 6) := by
  let X := B + 1
  let k := Nat.clog 2 X
  have hX : X ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
  have hn' : n ≤ X := by dsimp [X]; omega
  have hm' : m ≤ X := by dsimp [X]; omega
  have hnp : n + 1 ≤ X := by dsimp [X]; omega
  apply Nat.clog_le_of_le_pow
  unfold roundRatio
  calc
    _ ≤ 4 * X ^ 2 * X * X ^ 2 * X ^ (r + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn' 2)) hm')
        (Nat.pow_le_pow_left hnp 2)) le_rfl
    _ = 4 * X ^ (r + 6) := by rw [show r + 6 = 5 + (r + 1) by omega, pow_add]; ring
    _ ≤ 4 * (2 ^ k) ^ (r + 6) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _)
    _ = _ := by
      change _ = 2 ^ (2 + k * (r + 6))
      rw [pow_add (2 : ℕ) 2, pow_mul]
      rfl

-- Sketch: The natural depth ratio has three public-size factors.
-- Substitute their shared power-of-two envelope.
theorem depthRatio_log (B n m : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    Nat.clog 2 (depthRatio n m B) ≤ 1 + 3 * Nat.clog 2 (B + 1) := by
  let k := Nat.clog 2 (B + 1)
  have hX : B + 1 ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
  have hn' : n ≤ 2 ^ k := (show n ≤ B + 1 by omega).trans hX
  have hm' : m ≤ 2 ^ k := (show m ≤ B + 1 by omega).trans hX
  apply Nat.clog_le_of_le_pow
  unfold depthRatio
  calc
    _ ≤ 2 * 2 ^ k * 2 ^ k * 2 ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn') hm') hX
    _ = 2 * (2 ^ k) ^ 3 := by ring
    _ = _ := by
      change _ = 2 ^ (1 + 3 * k)
      rw [show 3 * k = k * 3 by omega, pow_add, pow_mul]
      rfl

-- Sketch: Substitute the three ceiling-log bounds into the actual
-- plan's integer operation count, collecting their logarithmic factors.
theorem levelCountsPlan_poly (B r n m : ℕ) (hn : n ≤ B) (hm : m ≤ B) :
    (levelCountsPlan n m B r).cost ≤ 54 + r + 2 * (r + 10) * logCount B := by
  have h₁ := Nat.clog_mono_right 2 (Nat.add_le_add_right hn 1)
  have h₂ := roundRatio_log B r n m hn hm
  have h₃ := depthRatio_log B n m hn hm
  calc
    _ ≤ 48 + r + 2 * Nat.clog 2 (n + 1) +
      2 * Nat.clog 2 (roundRatio n m B r) + 2 * Nat.clog 2 (depthRatio n m B) :=
        levelCountsPlan_cost B r n m
    _ ≤ 48 + r + 2 * Nat.clog 2 (B + 1) +
        2 * (2 + Nat.clog 2 (B + 1) * (r + 6)) +
        2 * (1 + 3 * Nat.clog 2 (B + 1)) := by omega
    _ = 54 + r + 2 * (r + 10) * Nat.clog 2 (B + 1) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _
      (by unfold logCount; omega)) _

end BlockFlow.Impl.Level
