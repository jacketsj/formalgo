import BlockFlow.Ipm.Driver.CutSize

/-!
# I1: polynomial envelopes for the scalar precision caps

Use these coarser estimates only for logarithmic iteration and bit
counts. The leading work estimate keeps the polylogarithmic quality
and overlap proved in CutSize.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen

/-- A degree depending only on the desired failure exponent. -/
def cutDegree (a : ℕ) : ℕ := 317 + 6 * a

-- The numerical coefficient is compared with a 300-bit power of two.
set_option exponentiation.threshold 320 in
-- Sketch: Bound 2a+50 by 50·2^a and combine the fixed factors.
theorem qualityFactor_pow (a : ℕ) : qualityFactor a ≤ 2 ^ (300 + 6 * a) := by
  let K := 256 * 3234816 * 360 * 829440 ^ 6
  have ha : 2 * a + 50 ≤ 50 * 2 ^ a := by
    have := Nat.lt_two_pow_self (n := a)
    omega
  have hk : K * 50 ^ 6 * 37 ^ 17 ≤ 2 ^ 300 := by unfold K; decide
  calc
    _ ≤ K * (50 * 2 ^ a) ^ 6 * 37 ^ 17 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K (Nat.pow_le_pow_left ha _))
    _ = K * 50 ^ 6 * 37 ^ 17 * 2 ^ (6 * a) := by
      rw [mul_pow, Nat.mul_comm 6 a, pow_mul]
      ring
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ hk

variable {R : ℝ}

-- Sketch: The dyadic scale is two raised to this bit count.
theorem bits_le_dyadic (R : ℝ) : (scaleBits R : ℝ) ≤ dyadicScale R := by
  unfold dyadicScale
  exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := scaleBits R))

-- Sketch: Absorb the coefficient using B≥2 and reserve 17
-- powers of B for the logarithmic part of the quality.
theorem cutQuality_pow (hR : 2 ≤ R) (a : ℕ) :
    cutQuality R a ≤ dyadicScale R ^ cutDegree a := by
  have hB := hR.trans (le_dyadicScale R)
  have hq : (qualityFactor a : ℝ) ≤ (2 : ℝ) ^ (300 + 6 * a) := by
    exact_mod_cast qualityFactor_pow a
  rw [show cutDegree a = (300 + 6 * a) + 17 by unfold cutDegree; omega, pow_add]
  exact (cutQuality_le hR a).trans (mul_le_mul
    (hq.trans (pow_le_pow_left₀ (by norm_num) hB _))
    (pow_le_pow_left₀ (by positivity) (bits_le_dyadic R) _) (by positivity)
    (pow_nonneg (by linarith) _))

-- Sketch: Eight powers suffice for the linear overlap estimate.
theorem cutOverlap_pow (hR : 2 ≤ R) (a : ℕ) :
    (cutOverlap R : ℝ) ≤ dyadicScale R ^ cutDegree a := by
  have hB := hR.trans (le_dyadicScale R)
  have ho : (cutOverlap R : ℝ) ≤ 112 * (scaleBits R : ℝ) := by
    exact_mod_cast cutOverlap_le hR
  have hk : (112 : ℝ) ≤ dyadicScale R ^ 7 :=
    (by norm_num : (112 : ℝ) ≤ 2 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hB _)
  refine ho.trans ((mul_le_mul hk (bits_le_dyadic R) (by positivity) (by linarith)).trans ?_)
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by unfold cutDegree; omega)

end BlockFlow.Ipm.Driver
