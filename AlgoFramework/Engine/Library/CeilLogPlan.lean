import Engine.Library.BitLength
import Engine.Charged
import Mathlib.Data.Nat.Log

/-!
# Charged ceiling binary logarithm

Use the verified floor-binary-logarithm algorithm on n−1
when n>1 and add one. At zero and one the ceiling logarithm
is zero. The recorded integer work includes the verified
logarithm traversal and the constant local branch arithmetic.
-/

namespace Engine.Library

open Engine

/-- At n>1 the predecessor's floor logarithm is one below
the ceiling logarithm. -/
-- Sketch: Use the powers bounding n−1 on both sides.
theorem clogTwo_eq_log2_pred {n : ℕ} (hn : 1 < n) :
    (n - 1).log2 + 1 = Nat.clog 2 n := by
  rw [Nat.log2_eq_log_two]
  apply Nat.le_antisymm
  · apply Nat.log_lt_of_lt_pow (by omega : n - 1 ≠ 0)
    have := Nat.le_pow_clog (by decide : 1 < 2) n
    omega
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
    omega

/-- Actual binary ceiling-logarithm plan. -/
def ceilLogPlan (n : ℕ) : Charged ℕ :=
  if 1 < n then Charged.pay (log2.cost (n - 1) + 3) ((n - 1).log2 + 1)
  else Charged.pay 2 0

/-- Its returned value is the natural ceiling logarithm. -/
-- Sketch: Split the small-input branch and predecessor identity.
@[simp] theorem ceilLogPlan_value (n : ℕ) :
    (ceilLogPlan n).value = Nat.clog 2 n := by
  unfold ceilLogPlan
  split
  · exact clogTwo_eq_log2_pred ‹_›
  · exact (Nat.clog_of_right_le_one (by omega : n ≤ 1) 2).symm

/-- Its recorded work is linear in the returned bit count. -/
-- Sketch: The verified floor-logarithm kernel has fee two per
-- exponent, and the predecessor reduces the count by one.
theorem ceilLogPlan_cost (n : ℕ) :
    (ceilLogPlan n).cost ≤ 2 * Nat.clog 2 n + 5 := by
  unfold ceilLogPlan
  split
  · have h := clogTwo_eq_log2_pred (n := n) ‹_›
    simp only [Charged.pay_cost, log2]
    omega
  · simp

end Engine.Library
