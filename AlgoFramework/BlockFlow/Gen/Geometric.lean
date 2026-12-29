import Mathlib

/-!
# L1: explicit counts for geometric contraction

The stopped solver in §5.2 and the cut-matching process in LRW Appendix A
both group steps into batches long enough to halve a nonnegative potential.
Use integer ceiling logarithms so the counts can be computed by doubling.
-/

namespace BlockFlow.Gen

/-- Each full batch halves the geometric factor. This includes κ = 1 and r = 0. -/
-- Sketch: Bernoulli gives (1+κ)^b ≥ 2. Its product with (1-κ)^b is at most one.
theorem geometric_halvings {κ : ℝ} (hk0 : 0 < κ) (hk1 : κ ≤ 1) (b r t : ℕ)
    (hb : 1 ≤ b * κ) (ht : b * r ≤ t) : (1 - κ) ^ t ≤ (1 / 2 : ℝ) ^ r := by
  have h0 : 0 ≤ 1 - κ := sub_nonneg.mpr hk1
  have h2 : 2 ≤ (1 + κ) ^ b :=
    le_trans (by linarith) (one_add_mul_le_pow (show -2 ≤ κ by linarith) b)
  have hhalf : (1 - κ) ^ b ≤ 1 / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (1 - κ) ^ b * (1 + κ) ^ b :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg h0 _)
      _ ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (mul_nonneg h0 (by positivity)) (by nlinarith [sq_nonneg κ])
  calc
    _ ≤ (1 - κ) ^ (b * r) := pow_le_pow_of_le_one h0 (by linarith) ht
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg h0 _) hhalf _

/-- A number of halvings sufficient to take an upper bound u down to z. -/
noncomputable def halvingsFor (u z : ℝ) : ℕ := Nat.clog 2 ⌈u / z⌉₊

-- Sketch: The integer power of two dominates the rounded-up ratio u/z.
theorem halvingsFor_spec {u z : ℝ} (hz : 0 < z) :
    (1 / 2 : ℝ) ^ halvingsFor u z * u ≤ z := by
  have h : u / z ≤ (2 : ℝ) ^ halvingsFor u z := by
    apply le_trans (Nat.le_ceil _)
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈u / z⌉₊
  rw [div_le_iff₀ hz] at h
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm z]
  exact h

/-- An explicit count, also valid for every larger number of steps. -/
-- Sketch: Round 1/κ up to a batch length and apply the two dyadic bounds.
theorem geometric_target {κ u z : ℝ} (hk0 : 0 < κ) (hk1 : κ ≤ 1)
    (hu : 0 ≤ u) (hz : 0 < z) {t : ℕ} (ht : ⌈1 / κ⌉₊ * halvingsFor u z ≤ t) :
    (1 - κ) ^ t * u ≤ z := by
  have hb : 1 ≤ (⌈1 / κ⌉₊ : ℝ) * κ := (div_le_iff₀ hk0).mp (Nat.le_ceil _)
  exact (mul_le_mul_of_nonneg_right (geometric_halvings hk0 hk1 _ _ _ hb ht) hu).trans
    (halvingsFor_spec hz)

end BlockFlow.Gen
