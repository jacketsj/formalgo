import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finding the first refresh of a lazy coordinate

LLM-generated; not checked by a human.

Between changes to a coordinate's gradient, its scalar recurrence is affine.
Measure displacement from a valid cached value. Search up to the next trial
horizon, with an additional return value for no wake-up in the interval.
-/

namespace FlowWakeAudit

/-- A constant-gradient segment can be evaluated at any index from its start. -/
theorem lazy_eval (x : ℕ → ℝ) (a r : ℝ) (T : ℕ)
    (hstep : ∀ k < T, x (k+1) = a + r * (x k - a)) :
    ∀ k ≤ T, x k = a + r ^ k * (x 0 - a) := by
  intro k hk
  induction k with
  | zero => ring
  | succ k ih =>
    rw [hstep k hk, ih (by omega), pow_succ]
    ring

/-- A gradient change can leave a previous cache value in place. The signed trajectory
is monotone. Its distance to the cached value can decrease before increasing, but the
threshold predicate stays true once crossed if the cache starts inside the band. -/
theorem threshold_mono (a start cache r δ : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hstart : |start - cache| < δ) :
    Monotone (fun k : ℕ => δ ≤ |a + r ^ k * (start - a) - cache|) := by
  let y := fun k : ℕ => a + r ^ k * (start - a)
  have hzero : y 0 = start := by simp [y]
  have hband := abs_lt.mp hstart
  intro i j hij h
  change δ ≤ |y i - cache| at h
  change δ ≤ |y j - cache|
  apply le_of_not_gt
  intro hsmall
  apply (not_lt_of_ge h)
  have hend := abs_lt.mp hsmall
  apply abs_lt.mpr
  have hpow (k l : ℕ) (hkl : k ≤ l) := pow_le_pow_of_le_one hr hr' hkl
  rcases le_total start a with ha | ha
  · have hm : Monotone y := fun _ _ hkl => add_le_add_right
      (mul_le_mul_of_nonpos_right (hpow _ _ hkl) (sub_nonpos.mpr ha)) _
    have h0 := hm (Nat.zero_le i)
    have h1 := hm hij
    constructor <;> linarith
  · have hm : Antitone y := fun _ _ hkl => add_le_add_right
      (mul_le_mul_of_nonneg_right (hpow _ _ hkl) (sub_nonneg.mpr ha)) _
    have h0 := hm (Nat.zero_le i)
    have h1 := hm hij
    constructor <;> linarith

/-- Search a half-open interval, returning its right endpoint on a miss.
Each recursive level makes at most one call to the predicate. -/
def first (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, len =>
    if len = 0 then lo
    else if P (lo + len / 2) then first P fuel lo (len / 2)
    else first P fuel (lo + len / 2 + 1) (len - len / 2 - 1)

/-- A logarithmic budget of comparisons completely characterizes the result. -/
theorem first_spec (P : ℕ → Prop) [DecidablePred P] (hP : Monotone P)
    (fuel lo len : ℕ) (hf : len < 2 ^ fuel) :
    let ans := first P fuel lo len
    lo ≤ ans ∧ ans ≤ lo + len ∧
      ∀ i, lo ≤ i → i < lo + len → (P i ↔ ans ≤ i) := by
  induction fuel generalizing lo len with
  | zero =>
    have : len = 0 := by simpa using hf
    simp [first, this]
    omega
  | succ fuel ih =>
    rw [pow_succ] at hf
    rw [first]
    split
    · subst len
      simp
      omega
    split
    · rename_i hp
      obtain ⟨ha, hb, hc⟩ := ih lo (len / 2) (by omega)
      refine ⟨ha, by omega, fun i hi hi' => ?_⟩
      by_cases h : i < lo + len / 2
      · exact hc i hi h
      · exact iff_of_true (hP (by omega : lo + len / 2 ≤ i) hp) (by omega)
    · rename_i hp
      obtain ⟨ha, hb, hc⟩ := ih (lo + len / 2 + 1) (len - len / 2 - 1) (by omega)
      refine ⟨by omega, by omega, fun i hi hi' => ?_⟩
      by_cases h : i ≤ lo + len / 2
      · exact iff_of_false (fun hpi => hp (hP h hpi)) (by omega)
      · exact hc i (by omega) (by omega)

/-- Use indices 0 through T, so the miss sentinel is T + 1. The model must supply
exact threshold comparisons. Timing a comparison is a separate obligation. -/
theorem wake_spec (x : ℕ → ℝ) (a r δ cache : ℝ) (T : ℕ)
    (hstep : ∀ k < T, x (k+1) = a + r * (x k - a))
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hstart : |x 0 - cache| < δ) :
    let P := fun k : ℕ => δ ≤ |a + r ^ k * (x 0 - a) - cache|
    let wake := first P (Nat.log 2 (T + 1) + 1) 0 (T + 1)
    wake ≤ T + 1 ∧ ∀ k ≤ T, (δ ≤ |x k - cache| ↔ wake ≤ k) := by
  intro P wake
  have hP : Monotone P :=
    threshold_mono a (x 0) cache r δ hr hr' hstart
  obtain ⟨_, h, hs⟩ := first_spec P hP _ 0 (T + 1) (Nat.lt_pow_succ_log_self (by decide) _)
  rw [Nat.zero_add] at h
  refine ⟨h, fun k hk => ?_⟩
  rw [lazy_eval x a r T hstep k hk]
  exact hs k (by omega) (by omega)

end FlowWakeAudit
