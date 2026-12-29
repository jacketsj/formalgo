import BlockFlow.MaxFlow.Start.Plan

/-!
# Starting objective from the numerator vector

Only auxiliary edges carry cost. One scan at denominator two
suffices to form the initial objective scale.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

def startCost (x : Vector ℤ P.redEdges) : Charged ℤ :=
  Charged.pay (4 * P.redEdges + 1) (((List.finRange P.redEdges).map fun e =>
    if P.m ≤ e.val then vectorFn x e else 0).sum)

-- Sketch: Sum the doubled auxiliary contributions using the same
-- position test as decisionWeight.
theorem startCost_eq (F : ℕ) (hcap : ∀ e, 0 < P.cap e) (x : Vector ℤ P.redEdges)
    (hx : ∀ e, (↑(vectorFn x e) : ℝ) = 2 * P.start F e) :
    ((P.startCost x).value : ℝ) = 2 * (P.reduced F hcap).totalCost (P.start F) := by
  rw [P.reduced_totalCost_eq]
  simp only [startCost, Charged.pay_value, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : P.m ≤ e.val <;> simp [decisionWeight, h, hx]

end BlockFlow.MaxFlow.Input
