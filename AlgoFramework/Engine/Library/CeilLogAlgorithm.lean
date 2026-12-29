import Engine.Library.CeilLogPlan
import Engine.Library.CappedPower

/-! Algorithm versions of the ceiling logarithm and the two-field
minimal dyadic tree size. Unlike the structural Charged interface,
these are concrete executable kernels reusable by a word compiler. -/

namespace Engine.Library

def ceilLogAlgorithm : Algorithm (Nat.clog 2) :=
  let large := ((log2.prepare (fun n => n - 1)).map (fun k => k + 1))
  (Algorithm.branch (fun n => 1 < n) large (Algorithm.act (fun _ => 0))).congr
    (by
      intro n
      by_cases h : 1 < n
      · rw [if_pos h]
        exact clogTwo_eq_log2_pred h
      · rw [if_neg h]
        exact (Nat.clog_of_right_le_one (by omega : n ≤ 1) 2).symm)

theorem ceilLogAlgorithm_cost (n : Nat) : ceilLogAlgorithm.cost n ≤ 2 * n.log2 + 6 := by
  have h : (n - 1).log2 ≤ n.log2 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.sub_le _ _)
  change 1 + max (1 + (2 * (n - 1).log2 + 3) + 1) 1 ≤ _
  omega

/-- Smallest complete binary tree whose leaves cover n items.
Zero and one both have height zero and capacity one. -/
def treeDimensions (n : Nat) : Nat × Nat := (Nat.clog 2 n, 2 ^ Nat.clog 2 n)

theorem treeDimensions_capacity (n : Nat) : (treeDimensions n).2 ≤ 2 * n + 1 := by
  unfold treeDimensions
  cases h : Nat.clog 2 n with
  | zero => simp
  | succ k =>
    have hlt : 2 ^ k < n := by
      by_contra! hn
      have := Nat.clog_le_of_le_pow hn
      omega
    rw [Nat.pow_succ]
    omega

/-- The exact tree capacity is below the arithmetic cap 2n+1.
The capped power implementation guards every doubling. -/
def treeDimensionsPlan : Algorithm treeDimensions :=
  let h := (ceilLogAlgorithm.first Nat).prepare (fun n => (n, n))
  let p := (cappedPowerLogPlan.first Nat).prepare
    (fun z : Nat × Nat => ((z.1, 2 * z.2 + 1), z.1))
  ((h.thenDo p).map Prod.swap).congr (by
    intro n
    have hc := treeDimensions_capacity n
    change (Nat.clog 2 n, cappedPower (Nat.clog 2 n) (2 * n + 1)) = _
    rw [cappedPower_of_le hc]
    rfl)

def treeDimensionsWork (n : Nat) : Nat := 2 * n.log2 + 2 * (2 * n + 1).log2 + 14

theorem treeDimensionsPlan_cost (n : Nat) :
    treeDimensionsPlan.cost n ≤ treeDimensionsWork n := by
  have h := ceilLogAlgorithm_cost n
  change 1 + ceilLogAlgorithm.cost n + (1 + (2 * ((2 * n + 1).log2 + 1) + 3)) + 1 ≤ _
  unfold treeDimensionsWork
  omega

end Engine.Library
