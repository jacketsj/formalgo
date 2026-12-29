import BlockFlow.Applications.Scaling.Relative

/-! # Clipped solver and positive scale bounds

The scale bound is expressed directly in powers. A lower bound
applies to every feasible competitor; an upper bound supplies
one feasible witness with a small multiplicative allowance.
This also accommodates an unattained positive infimum.
-/
namespace BlockFlow.Applications.Scaling.Search

variable {α ι : Type*} [Fintype ι]

def Good (Feasible : α → Prop) (base : α → ι → ℝ) (p : ℕ)
    (ε r : ℝ) (y : α) : Prop :=
  Feasible y ∧ ∀ z, Feasible z →
    trial p r (base y) ≤ (1 + ε / 2) * trial p r (base z) + ε / 16

def Relative (Feasible : α → Prop) (base : α → ι → ℝ)
    (p : ℕ) (ε : ℝ) (y : α) : Prop :=
  Feasible y ∧ ∀ z, Feasible z → energy p (base y) ≤ (1 + ε) * energy p (base z)

structure ScaleBounds (Feasible : α → Prop) (base : α → ι → ℝ)
    (p : ℕ) (lower upper : ℝ) : Prop where
  lower_pos : 0 < lower
  order : lower ≤ upper
  lower_bound : ∀ z, Feasible z → lower ^ p ≤ energy p (base z)
  upper_witness : ∃ z, Feasible z ∧ energy p (base z) ≤ (9 / 8) * upper ^ p

variable {Feasible : α → Prop} {base : α → ι → ℝ} {p : ℕ}
  {ε lower upper : ℝ}

-- Sketch: If the first lower trial were accepted, its true cost
-- would be at most half the lower scale's power. This contradicts
-- the positive lower bound on every feasible competitor.
theorem reject_lower (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    {x : α} (hx : Good Feasible base p ε (lower / 2) x) :
    1 / 2 < trial p (lower / 2) (base x) := by
  have hl : 0 < lower / 2 := by linarith [h.lower_pos]
  by_contra! ha
  have he := accepted_exact hl (hn x hx.1) (by linarith : trial p (lower / 2) (base x) < 1)
  rw [he,div_le_iff₀ (pow_pos hl p)] at ha
  have hlp := pow_pos h.lower_pos p
  have hle : (lower / 2) ^ p ≤ lower ^ p :=
    pow_le_pow_left₀ hl.le (by linarith [h.lower_pos]) p
  linarith [h.lower_bound x hx.1]

-- Sketch: At four times the upper scale the witness's normalized
-- cost is at most 9/32 (one quarter for an attained optimum).
-- Even the maximal allowed error leaves the reply below one half.
theorem accept_upper (h : ScaleBounds Feasible base p lower upper)
    (hn : ∀ z, Feasible z → ∀ i, 0 ≤ base z i)
    (hp : 1 ≤ p) (he : 0 ≤ ε) (he' : ε ≤ 1)
    {y : α} (hy : Good Feasible base p ε (4 * upper) y) :
    trial p (4 * upper) (base y) ≤ 1 / 2 := by
  obtain ⟨z,hz,hzu⟩ := h.upper_witness
  have hu : 0 < upper := h.lower_pos.trans_le h.order
  have hr : 0 < 4 * upper := by positivity
  have hp4 : (4 : ℝ) ≤ 4 ^ p := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hp
  have hfour : 4 * upper ^ p ≤ (4 * upper) ^ p := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hp4 (pow_nonneg hu.le _)
  have ht : trial p (4 * upper) (base z) ≤ 9 / 32 := by
    apply (trial_le p hr (hn z hz)).trans
    rw [div_le_iff₀ (pow_pos hr _)]
    linarith
  have hret := (hy.2 z hz).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1 + ε / 2)) _)
  linarith

end BlockFlow.Applications.Scaling.Search
