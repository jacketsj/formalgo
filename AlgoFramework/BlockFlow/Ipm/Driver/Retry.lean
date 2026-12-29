import BlockFlow.Ipm.Driver.ChosenSchedule

/-!
# L6: an explicit retry length

Paper §6, final union bound. The action count is O(log² R).
For R≥2 and desired exponent c, choose (c+15)·ceil(log₂ R)
solver trials per call. Every call fails with probability ≤4⁻ᵗ;
their sum over all driver actions is at most R⁻ᶜ/2, leaving the
other half of the risk budget for the cut oracle.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen
open scoped ENNReal

variable {I : BlockInstance}

/-- Number of actions allowed from the initial point. -/
def actionLimit (a : Schedule I) : ℕ :=
  (a.halvings + a.doublings + 2) * (a.refinements + 1)

/-- Retry length for the requested polynomial failure exponent. -/
noncomputable def chosenRetries (R : ℝ) (c : ℕ) : ℕ := (c + 15) * scaleBits R

/-- The retry count is at most a constant times log₂ R for fixed c. -/
-- Sketch: Apply scaleBits_log and multiply by c+15.
theorem chosenRetries_log {R : ℝ} (hR : 2 ≤ R) (c : ℕ) :
    (chosenRetries R c : ℝ) ≤ (c + 15) * (Real.logb 2 R + 1) := by
  unfold chosenRetries
  push_cast
  exact mul_le_mul_of_nonneg_left (scaleBits_log hR) (by positivity)

/-- The initial driver action count is bounded by B¹⁴. -/
-- Sketch: It is at most 4000ℓ² for ℓ=scaleBits R≥1. Since ℓ≤B,
-- B≥2 and B¹²≥4096, the claimed polynomial bound follows.
theorem actionLimit_le_dyadic {f0 : Fin I.m → ℝ} {L R : ℝ} (hR : 2 ≤ R) :
    (actionLimit (chosenSchedule I f0 L R) : ℝ) ≤ dyadicScale R ^ 14 := by
  let B := dyadicScale R
  let ell := scaleBits R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have he1 : (1 : ℝ) ≤ ell := by exact_mod_cast scaleBits_pos hR
  have heB : (ell : ℝ) ≤ B := by
    change (ell : ℝ) ≤ (2 : ℝ) ^ ell
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := ell))
  have h4000 : (4000 : ℝ) ≤ B ^ 12 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB 12
    norm_num at hh
    linarith
  calc
    (actionLimit (chosenSchedule I f0 L R) : ℝ) ≤ 4000 * (ell : ℝ) ^ 2 := by
      unfold actionLimit chosenSchedule
      push_cast
      change (8 * (ell : ℝ) + 12 * ell + 2) * (169 * ell + 1) ≤ _
      have ha := mul_le_mul (show 8 * (ell : ℝ) + 12 * ell + 2 ≤ 22 * ell by linarith)
        (show 169 * (ell : ℝ) + 1 ≤ 170 * ell by linarith) (by positivity) (by positivity)
      nlinarith only [ha, sq_nonneg (ell : ℝ)]
    _ ≤ B ^ 12 * B ^ 2 := mul_le_mul h4000 (pow_le_pow_left₀ (by positivity) heB 2)
      (sq_nonneg _) (by positivity)
    _ = B ^ 14 := by ring

/-- The sum of all per-solve retry failure probabilities is at most
half the requested polynomial failure bound. -/
-- Sketch: The action count is ≤B¹⁴, while 4⁻ᵗ≤2⁻ᵗ=B⁻⁽ᶜ⁺¹⁵⁾.
-- Their product is ≤B⁻⁽ᶜ⁺¹⁾≤R⁻ᶜ/2.
theorem chosenRetries_failure {f0 : Fin I.m → ℝ} {L R : ℝ} (hR : 2 ≤ R) (c : ℕ) :
    (actionLimit (chosenSchedule I f0 L R) : ℝ) * (1 / 4 : ℝ) ^ chosenRetries R c ≤
      (1 / R ^ c) / 2 := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hR0 : 0 < R := by linarith
  have hcount := actionLimit_le_dyadic (f0 := f0) (L := L) hR
  have hquarter : (1 / 4 : ℝ) ^ chosenRetries R c ≤ 1 / B ^ (c + 15) := by
    calc
      (1 / 4 : ℝ) ^ chosenRetries R c ≤ (1 / 2 : ℝ) ^ chosenRetries R c :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 1 / B ^ (c + 15) := by rw [div_pow, one_pow, chosenRetries, ← dyadicScale_pow]
  calc
    (actionLimit (chosenSchedule I f0 L R) : ℝ) * (1 / 4 : ℝ) ^ chosenRetries R c ≤
        B ^ 14 * (1 / B ^ (c + 15)) :=
      mul_le_mul hcount hquarter (by positivity) (pow_nonneg hB0.le _)
    _ = 1 / B ^ (c + 1) := by
      rw [show c + 15 = c + 1 + 14 by omega, pow_add]
      field_simp
    _ = (1 / B ^ c) * (1 / B) := by rw [pow_succ, div_mul_div_comm, one_mul]
    _ ≤ (1 / R ^ c) * (1 / 2) := by
      apply mul_le_mul
      · exact one_div_le_one_div_of_le (pow_pos hR0 c) (pow_le_pow_left₀ hR0.le
          (le_dyadicScale R) c)
      · exact one_div_le_one_div_of_le (by norm_num) hB
      · positivity
      · positivity
    _ = (1 / R ^ c) / 2 := by ring

/-- The retry sum bound in the framework's probability type. -/
-- Sketch: Cast the real product to ENNReal, using nonnegativity.
theorem chosenRetries_failure_ennreal {f0 : Fin I.m → ℝ} {L R : ℝ} (hR : 2 ≤ R) (c : ℕ) :
    (actionLimit (chosenSchedule I f0 L R) : ℝ≥0∞) *
      ENNReal.ofReal ((1 / 4 : ℝ) ^ chosenRetries R c) ≤ ENNReal.ofReal ((1 / R ^ c) / 2) := by
  have h := ENNReal.ofReal_le_ofReal (chosenRetries_failure (f0 := f0) (L := L) hR c)
  rw [ENNReal.ofReal_mul (by positivity)] at h
  simpa using h

end BlockFlow.Ipm.Driver
