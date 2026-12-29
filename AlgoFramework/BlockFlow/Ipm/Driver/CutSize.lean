import BlockFlow.Ipm.Driver.HierarchyOracle

/-!
# I1: uniform quality and overlap in the IPM's own scale

Each split call uses B³⁵ where B is the dyadic input scale.
Translate the hierarchy envelopes into a degree-17 polynomial in
the input bit count for quality and a linear one for overlap.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Approx.Level BlockFlow.Gen

variable {R : ℝ}

/-- The quality coefficient depends only on the target probability exponent. -/
def qualityFactor (a : ℕ) : ℕ :=
  256 * 3234816 * 360 * 829440 ^ 6 * (2 * a + 50) ^ 6 * 37 ^ 17

-- Sketch: One extra binary digit covers the increment in B³⁵+1.
theorem cut_logCount_le (hR : 2 ≤ R) : logCount (cutSize R) ≤ 37 * scaleBits R := by
  have h1 : 1 ≤ cutSize R := by unfold cutSize; exact Nat.one_le_pow _ _ (by decide)
  have hl : Nat.clog 2 (cutSize R + 1) ≤ 35 * scaleBits R + 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide), pow_succ]
    change cutSize R + 1 ≤ cutSize R * 2
    omega
  unfold logCount
  have := scaleBits_pos hR
  omega

-- Sketch: Three times the logarithmic envelope plus the singleton level.
theorem cutOverlap_le (hR : 2 ≤ R) : cutOverlap R ≤ 112 * scaleBits R := by
  unfold cutOverlap levelCountBound
  have := scaleBits_pos hR
  have := cut_logCount_le hR
  omega

-- Sketch: Substitute the logarithm bound and collect the constant factors.
theorem cutQuality_le (hR : 2 ≤ R) (a : ℕ) :
    cutQuality R a ≤ qualityFactor a * (scaleBits R : ℝ) ^ 17 := by
  have hn : qualityBound (cutSize R) (gameExponent (a + 1)) ≤
      qualityFactor a * scaleBits R ^ 17 := by
    refine (qualityBound_polylog _ _).trans ?_
    rw [show gameExponent (a + 1) + 8 = 2 * a + 50 by unfold gameExponent; omega]
    unfold qualityFactor
    rw [mul_assoc _ (37 ^ 17), ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cut_logCount_le hR) 17)
  unfold cutQuality
  exact_mod_cast hn

-- Sketch: The quality formula is a natural product with two
-- congestion envelopes each at least one.
theorem cutQuality_one (R : ℝ) (a : ℕ) : 1 ≤ cutQuality R a := by
  have hp : 0 < qualityBound (cutSize R) (gameExponent (a + 1)) := by
    unfold qualityBound levelCountBound alphaBound betaBound
    positivity
  unfold cutQuality
  exact_mod_cast hp

end BlockFlow.Ipm.Driver
