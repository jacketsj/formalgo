import BlockFlow.Gen.Dyadic

/-!
# Polynomial-scale estimates for L5/L6

Paper §§5.2–6. The precision analysis uses powers of a public
base B≥2. Multiplication adds exponents, addition costs one power
when both terms have the same bound, and dividing by a positive
polynomially bounded quantity transfers a reciprocal bound.
The following elementary lemmas keep the exponents explicit.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen

/-- Products of nonnegative quantities obey the sum-of-exponents bound. -/
-- Sketch: Multiply the two upper bounds and use pow_add.
theorem mul_le_power {B x y : ℝ} {a b : ℕ}
    (hB : 0 ≤ B) (hx : x ≤ B ^ a) (hy : y ≤ B ^ b) (hy0 : 0 ≤ y) :
    x * y ≤ B ^ (a + b) := by
  rw [pow_add]
  exact mul_le_mul hx hy hy0 (pow_nonneg hB _)

/-- A sum of two quantities bounded by the same power costs one extra power. -/
-- Sketch: x+y≤2B^a≤B^(a+1).
theorem add_le_power_succ {B x y : ℝ} {a : ℕ} (hB : 2 ≤ B)
    (hx : x ≤ B ^ a) (hy : y ≤ B ^ a) : x + y ≤ B ^ (a + 1) := by
  have hB0 : 0 ≤ B := by linarith
  calc
    x + y ≤ 2 * B ^ a := by linarith
    _ ≤ B ^ (a + 1) := by
      rw [pow_succ, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hB (pow_nonneg hB0 a)

/-- Lower reciprocal bounds multiply with the same exponent addition. -/
-- Sketch: Multiply nonnegative reciprocal bounds and simplify.
theorem mul_ge_inv_power {B x y : ℝ} {a b : ℕ} (hB : 0 < B)
    (hx : 1 / B ^ a ≤ x) (hy : 1 / B ^ b ≤ y) :
    1 / B ^ (a + b) ≤ x * y := by
  have hx0 : 0 ≤ x := (by positivity : 0 ≤ 1 / B ^ a).trans hx
  calc
    1 / B ^ (a + b) = (1 / B ^ a) * (1 / B ^ b) := by
      rw [div_mul_div_comm, one_mul, ← pow_add]
    _ ≤ x * y := mul_le_mul hx hy (by positivity) hx0

/-- Division by a positive polynomially bounded quantity adds the
denominator exponent to the reciprocal lower bound. -/
-- Sketch: Multiply the inverse lower bound by the divisor's bound
-- and simplify.
theorem div_ge_inv_power {B x y : ℝ} {a b : ℕ} (hB : 0 < B) (hy0 : 0 < y)
    (hx : 1 / B ^ a ≤ x) (hy : y ≤ B ^ b) :
    1 / B ^ (a + b) ≤ x / y := by
  calc
    1 / B ^ (a + b) = (1 / B ^ a) / B ^ b := by rw [div_div, ← pow_add]
    _ ≤ (1 / B ^ a) / y := div_le_div_of_nonneg_left (by positivity) hy0 hy
    _ ≤ x / y := div_le_div_of_nonneg_right hx hy0.le

/-- The reciprocal of a positive inverse-polynomial quantity has
the corresponding polynomial upper bound. -/
-- Sketch: Take reciprocals of the lower bound.
theorem inv_le_power {B x : ℝ} {k : ℕ} (hB : 0 < B) (hx : 1 / B ^ k ≤ x) :
    1 / x ≤ B ^ k := by
  have h := one_div_le_one_div_of_le (by positivity : 0 < 1 / B ^ k) hx
  simpa using h

/-- A numerical constant bounded by 2^k is bounded by B^k for B≥2. -/
-- Sketch: Monotonicity of powers of nonnegative bases.
theorem constant_le_power {B x : ℝ} {k : ℕ} (hB : 2 ≤ B)
    (hx : x ≤ (2 : ℝ) ^ k) : x ≤ B ^ k :=
  hx.trans (pow_le_pow_left₀ (by norm_num) hB k)

/-- A larger exponent gives a weaker reciprocal lower bound. -/
-- Sketch: Compare denominators using B≥2 and take reciprocals.
theorem inv_power_le_of_le {B : ℝ} (hB : 2 ≤ B) {a b : ℕ}
    (hab : a ≤ b) : 1 / B ^ b ≤ 1 / B ^ a := by
  apply one_div_le_one_div_of_le (pow_pos (by linarith) _)
  exact pow_le_pow_right₀ (by linarith) hab

/-- A real quantity bounded by B^k needs at most k·scaleBits R doublings. -/
-- Sketch: The rounded-up value is bounded by the integer power of two.
theorem scaleBits_le_mul_of_le_power {R x : ℝ} {k : ℕ} (hx : x ≤ dyadicScale R ^ k) :
    scaleBits x ≤ k * scaleBits R := by
  unfold scaleBits at *
  apply Nat.clog_le_of_le_pow
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_ofNat]
  change x ≤ (2 : ℝ) ^ (k * scaleBits R)
  rw [← dyadicScale_pow]
  exact hx

end BlockFlow.Ipm.Driver
