import Engine.FixedGridTrimApply

/-! Conservative one-sided grid operations for nonnegative quantities.
A nearest or otherwise two-sided grid error of one numerator unit can
be converted into a lower or upper enclosure by one integer step. -/

namespace Engine.FixedGrid

open GridBracket FixedGridFraction

/-- Lower a nonnegative grid coordinate by one unit, saturating at zero. -/
def lower (n : Nat) : Nat := n - 1

private theorem point_succ (S n : Nat) : point S (n + 1) = point S n + 1 / (S : ℝ) := by
  rw [point_add]
  simp [point]

/-- A two-sided one-unit enclosure gives a downward perturbation of at
most two grid units. -/
theorem lower_good (S n : Nat) {v : ℝ} (hv : 0 ≤ v)
    (h : |point S n - v| ≤ 1 / (S : ℝ)) :
    point S (lower n) ≤ v ∧ |point S (lower n) - v| ≤ 2 / (S : ℝ) := by
  rw [show (2:ℝ) / S = 2 * (1 / (S : ℝ)) by ring]
  have hq : 0 ≤ 1 / (S : ℝ) := by positivity
  obtain ⟨ha,hb⟩ := abs_le.mp h
  cases n with
  | zero =>
    simp only [lower, Nat.zero_sub, point, Nat.cast_zero, zero_div] at *
    rw [abs_sub_comm, sub_zero, abs_of_nonneg hv]
    constructor <;> linarith
  | succ n =>
    rw [point_succ] at ha hb
    have hl : point S (lower (n + 1)) = point S n := rfl
    rw [hl]
    have hle : point S n ≤ v := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    exact ⟨hle, by linarith⟩

/-- A supplied one-unit upper enclosure can be turned into a lower
one-unit enclosure. -/
theorem lower_of_upper (S n : Nat) {v : ℝ} (hv : 0 ≤ v)
    (hlo : v ≤ point S n) (hhi : point S n ≤ v + 1 / (S : ℝ)) :
    point S (lower n) ≤ v ∧ |point S (lower n) - v| ≤ 1 / (S : ℝ) := by
  have hq : 0 ≤ 1 / (S : ℝ) := by positivity
  cases n with
  | zero =>
    simp only [lower, Nat.zero_sub, point, Nat.cast_zero, zero_div] at *
    rw [abs_sub_comm, sub_zero, abs_of_nonneg hv]
    constructor <;> linarith
  | succ n =>
    rw [point_succ] at hlo hhi
    change point S n ≤ v ∧ |point S n - v| ≤ _
    have hle : point S n ≤ v := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    exact ⟨hle, by linarith⟩

/-- An upward adjustment turns a two-sided one-unit enclosure into a
coefficient upper bound with at most two units of error. -/
theorem upper_good (S n : Nat) {v : ℝ}
    (h : |point S n - v| ≤ 1 / (S : ℝ)) :
    v ≤ point S (n + 1) ∧ |point S (n + 1) - v| ≤ 2 / (S : ℝ) := by
  rw [point_succ, show (2:ℝ) / S = 2 * (1 / (S : ℝ)) by ring]
  obtain ⟨ha,hb⟩ := abs_le.mp h
  have hle : v ≤ point S n + 1 / (S : ℝ) := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact ⟨hle, by linarith⟩

end Engine.FixedGrid
