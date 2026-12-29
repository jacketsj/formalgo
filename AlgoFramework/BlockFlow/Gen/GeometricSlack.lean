import BlockFlow.Gen.Geometric
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Slack in the public geometric contraction budget

A full batch with bκ≥1 multiplies the potential by at most e⁻¹.
Reserve one quarter of the target for additive errors while keeping
exactly the public count of halving batches, provided at least one
batch was necessary.
-/

namespace BlockFlow.Gen

-- Sketch: The exponential bound gives (1−κ)^b≤exp(−bκ)≤e⁻¹≤3/8.
theorem geometric_batch_slack {κ : ℝ} (hk0 : 0 < κ) (hk1 : κ ≤ 1)
    (b : ℕ) (hb : 1 ≤ (b : ℝ) * κ) : (1 - κ) ^ b ≤ 3 / 8 := by
  calc
    _ ≤ Real.exp (-κ) ^ b := pow_le_pow_left₀ (sub_nonneg.mpr hk1)
      (by linarith [Real.add_one_le_exp (-κ)]) b
    _ = Real.exp ((b : ℝ) * (-κ)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ 3 / 8 := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      nlinarith [Real.exp_one_gt_d9]

-- Sketch: Split off one batch and use the ordinary halving bound on
-- all remaining batches. Extra steps can only reduce the factor.
theorem geometric_halvings_slack {κ : ℝ} (hk0 : 0 < κ) (hk1 : κ ≤ 1)
    (b r t : ℕ) (hb : 1 ≤ (b : ℝ) * κ) (hr : 0 < r) (ht : b * r ≤ t) :
    (1 - κ) ^ t ≤ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ r := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hh := geometric_halvings hk0 hk1 b r (b * r) hb le_rfl
  have h0 := sub_nonneg.mpr hk1
  calc
    _ ≤ (1 - κ) ^ (b * (r + 1)) := pow_le_pow_of_le_one h0 (by linarith) ht
    _ = (1 - κ) ^ (b * r) * (1 - κ) ^ b := by rw [Nat.mul_succ, pow_add]
    _ ≤ (1 / 2 : ℝ) ^ r * (3 / 8 : ℝ) :=
      mul_le_mul hh (geometric_batch_slack hk0 hk1 b hb) (pow_nonneg h0 _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

-- Sketch: A ratio strictly above one has a positive ceiling logarithm.
-- Consume the same public batch count with the strengthened factor.
theorem geometric_target_slack {κ u z : ℝ} (hk0 : 0 < κ) (hk1 : κ ≤ 1)
    (hz : 0 < z) (hu : z < u) {t : ℕ} (ht : ⌈1 / κ⌉₊ * halvingsFor u z ≤ t) :
    (1 - κ) ^ t * u ≤ (3 / 4 : ℝ) * z := by
  have hpos : 0 < halvingsFor u z := by
    by_contra hn
    have he : halvingsFor u z = 0 := by omega
    have hh := halvingsFor_spec (u := u) hz
    simp [he] at hh
    linarith
  have hb : 1 ≤ (⌈1 / κ⌉₊ : ℝ) * κ := (div_le_iff₀ hk0).mp (Nat.le_ceil _)
  have h := geometric_halvings_slack hk0 hk1 _ _ _ hb hpos ht
  calc
    _ ≤ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ halvingsFor u z * u :=
      mul_le_mul_of_nonneg_right h (hz.trans hu).le
    _ = (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ halvingsFor u z * u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (halvingsFor_spec hz) (by norm_num)

end BlockFlow.Gen
