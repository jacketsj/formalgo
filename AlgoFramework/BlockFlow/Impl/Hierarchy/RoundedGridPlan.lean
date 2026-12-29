import BlockFlow.Approx.CMGRoundedGrid
import BlockFlow.Approx.Level.BoundsCounts
import Engine.Library.CeilLogPlan

/-!
# Public dyadic grid construction

Construct the common denominator once per level. The two public
ceiling logs and subsequent dyadic doubling steps are charged.
The cost counts arithmetic steps on integers, whose width is the
grid exponent plus one.
-/

namespace BlockFlow.Impl.Hierarchy

open Engine Engine.Library BlockFlow.Approx BlockFlow.Approx.Level

/-- Repeated doubling, retaining the count of completed steps. -/
def dyadicPlan : ℕ → Charged ℕ
  | 0 => ⟨1, 1⟩
  | k + 1 =>
    let p := dyadicPlan k
    ⟨2 * p.value, p.cost + 2⟩

-- Sketch: Each doubling advances the power and the two-step charge.
theorem dyadicPlan_spec (k : ℕ) :
    (dyadicPlan k).value = 2 ^ k ∧ (dyadicPlan k).cost = 2 * k + 1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    change 2 * (dyadicPlan k).value = 2 ^ (k + 1) ∧
      (dyadicPlan k).cost + 2 = 2 * (k + 1) + 1
    rw [ih.1, ih.2, pow_succ, mul_comm 2]
    omega

/-- The two ceil-log plans and the public exponent's doubling plan. -/
def cmgGridPlan (B r T : ℕ) : Charged ℕ :=
  let t := ceilLogPlan (T + 1)
  let b := ceilLogPlan (B + 1)
  let p := dyadicPlan (6 + 3 * t.value + (r + 5) * b.value)
  ⟨p.value, t.cost + b.cost + p.cost + 6⟩

-- Sketch: The checked logarithms yield precisely the grid exponent.
theorem cmgGridPlan_value (B r T : ℕ) :
    (cmgGridPlan B r T).value = cmgGrid B r T := by
  simp only [cmgGridPlan, ceilLogPlan_value, (dyadicPlan_spec _).1, cmgGrid, cmgGridBits]

/-- A deliberately coarse polynomial bound on the public grid width. -/
def gridWidthPolynomial (B r : ℕ) : ℕ :=
  6 + 3 * (roundBound B r + 1) + (r + 5) * logCount B

-- Sketch: Ceiling logarithm is bounded by its natural argument,
-- and the original round bound controls that argument.
theorem cmgGridBits_le (B r T : ℕ) (hT : T ≤ roundBound B r) :
    cmgGridBits B r T ≤ gridWidthPolynomial B r := by
  have ht : Nat.clog 2 (T + 1) ≤ T + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold cmgGridBits gridWidthPolynomial logCount
  gcongr
  all_goals omega

/-- Extra integer-expression steps for grid setup. -/
def gridSetupPolynomial (B r : ℕ) : ℕ :=
  2 * (roundBound B r + 1) + 2 * logCount B + 2 * gridWidthPolynomial B r + 17

-- Sketch: Add the two logarithm charges, the doubling charge,
-- and the constant number of public integer expressions.
theorem cmgGridPlan_cost (B r T : ℕ) (hT : T ≤ roundBound B r) :
    (cmgGridPlan B r T).cost ≤ gridSetupPolynomial B r := by
  unfold cmgGridPlan gridSetupPolynomial
  simp only [ceilLogPlan_value, (dyadicPlan_spec _).2]
  have ht := ceilLogPlan_cost (T + 1)
  have hb := ceilLogPlan_cost (B + 1)
  have ht' : Nat.clog 2 (T + 1) ≤ T + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hg := cmgGridBits_le B r T hT
  unfold cmgGridBits at hg
  unfold logCount
  omega

end BlockFlow.Impl.Hierarchy
