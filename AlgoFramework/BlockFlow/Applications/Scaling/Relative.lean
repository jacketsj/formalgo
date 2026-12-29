import BlockFlow.Applications.Scaling.Clip

/-! # Relative error from two trials

A rejected lower scale and an accepted nearby upper scale suffice.
No monotonicity assumption on the approximate solver is needed.
-/
namespace BlockFlow.Applications.Scaling

variable {ι : Type*} [Fintype ι] {p : ℕ} {a b ε : ℝ} {x y z : ι → ℝ}

-- Sketch: Bernoulli at a/b bounds the loss in the p-th power by
-- p times the fractional loss, which is at most one half.
theorem nearby (ha : 0 < a) (hb : 0 < b) (hp : 1 ≤ p)
    (h : b / a ≤ 1 + 1 / (2 * (p : ℝ))) : b ^ p ≤ 2 * a ^ p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p from hp)
  have ht : 2 * (p : ℝ) * (b - a) ≤ a := by
    rw [div_le_iff₀ ha] at h
    field_simp at h
    linarith
  have hs : 2 * (p : ℝ) * (b - a) ≤ b := by
    rcases le_total a b with hab | hab
    · exact ht.trans hab
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hab)).trans hb.le
  have hl : 1 / 2 ≤ 1 + (p : ℝ) * (a / b - 1) := by
    field_simp
    linarith
  have hu := hl.trans (one_add_mul_sub_le_pow
    (show -1 ≤ a / b by linarith [div_pos ha hb]) p)
  rw [div_pow, le_div_iff₀ (pow_pos hb p)] at hu
  linarith

-- Sketch: At normalized cost ≤ 1/4 the solver must return at most
-- 3/8 + 1/16, contradicting rejection.
theorem rejected (ha : 0 < a) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hz : ∀ i, 0 ≤ z i)
    (hs : trial p a x ≤ (1 + ε / 2) * trial p a z + ε / 16)
    (hr : 1 / 2 < trial p a x) : a ^ p < 4 * energy p z := by
  by_contra! hn
  have hb : energy p z / a ^ p ≤ 1 / 4 := by
    rw [div_le_iff₀ (pow_pos ha p)]
    linarith
  have ht := mul_le_mul_of_nonneg_left ((trial_le p ha hz).trans hb)
    (by linarith : 0 ≤ 1 + ε / 2)
  linarith

-- Sketch: At b, acceptance removes the clipping. The lower trial
-- forces b^p ≤ 8 times the comparison cost, absorbing the additive error.
theorem relative (ha : 0 < a) (hb : 0 < b) (hp : 1 ≤ p)
    (h : b / a ≤ 1 + 1 / (2 * (p : ℝ))) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hs : trial p a x ≤ (1 + ε / 2) * trial p a z + ε / 16)
    (ht : trial p b y ≤ (1 + ε / 2) * trial p b z + ε / 16)
    (hr : 1 / 2 < trial p a x) (hac : trial p b y ≤ 1 / 2) :
    energy p y ≤ (1 + ε) * energy p z := by
  have hc : b ^ p ≤ 8 * energy p z := by
    linarith only [nearby ha hb hp h, rejected ha he he' hz hs hr]
  rw [accepted_exact hb hy (by linarith : trial p b y < 1)] at ht
  have hu := ht.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (trial_le p hb hz) (by linarith : 0 ≤ 1 + ε / 2)) _)
  have hbp := pow_pos hb p
  field_simp at hu
  linarith only [hu, mul_le_mul_of_nonneg_left hc he]

end BlockFlow.Applications.Scaling
