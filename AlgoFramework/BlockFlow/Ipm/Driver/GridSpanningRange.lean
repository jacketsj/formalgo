import BlockFlow.Ipm.Driver.GridSpanningPlan
import BlockFlow.Gen.ForestRoute.Range

/-!
# Exact integer range of the weight-free grid repair

The initial residual scan and all postorder states have the
bounds from the generic forest-route range theorem. Two final
entrywise addition passes give the bound of the actual returned
numerator, for arbitrary rounded words and arbitrary demands.
-/

namespace BlockFlow.Gen.ForestRoute

open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

/-- The exact correction addition pass adds the two entry bounds. -/
-- Sketch: Use its value equality and the triangle inequality.
theorem addCorrectionPlan_range (M z : Vector ℤ m) {C Z : ℤ}
    (hM : ∀ e, |vectorFn M e| ≤ C) (hz : ∀ e, |vectorFn z e| ≤ Z) :
    ∀ e, |vectorFn (addCorrectionPlan M z).value e| ≤ C + Z := by
  intro e
  rw [addCorrectionPlan_value]
  exact (abs_add_le _ _).trans (add_le_add (hM e) (hz e))

/-- The actual numerator after forest repair fits the initial
edge bound plus the total residual magnitude bound. -/
-- Sketch: Bound the residual scan, its absolute mass and the
-- exported corrections, then add the original numerator.
theorem repairPlan_range (x : Euler.Input n m) (p : Postorder n m)
    (M : Vector ℤ m) (D : Vector ℤ n) {H C : ℤ} (hC : 0 ≤ C)
    (hM : ∀ e, |vectorFn M e| ≤ C) (hD : ∀ v, |vectorFn D v| ≤ H) :
    ∀ e, |vectorFn (repairPlan x p M D).value e| ≤ C + n * (H + m * C) := by
  let d := (residualPlan x M D).value
  have hm := absMass_le d (residualPlan_range x M D hC hM hD)
  have hz e := (routePlan_range x p d e).trans hm
  exact addCorrectionPlan_range M (routePlan x p d).value hM hz

end BlockFlow.Gen.ForestRoute

namespace BlockFlow.Ipm.Driver

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

/-- The returned weight-free grid numerator fits the full bound
including the final lower shift. All preceding arithmetic uses
the residual-scan and postorder range estimates. -/
-- Sketch: Combine repair and lower-shift range bounds for the
-- discovered postorder, whose choice does not affect the estimate.
theorem gridSpanningPlan_range {n m : ℕ} (x : Euler.Input n m) (M : Vector ℤ m)
    (D : Vector ℤ n) (L : Vector ℤ m) {H C Z : ℤ} (hC : 0 ≤ C)
    (hM : ∀ e, |vectorFn M e| ≤ C) (hD : ∀ v, |vectorFn D v| ≤ H)
    (hL : ∀ e, |vectorFn L e| ≤ Z) :
    ∀ e, |vectorFn (gridSpanningPlan x M D L).value e| ≤ Z + (C + n * (H + m * C)) := by
  let p := (Discovery.spanPlan x).value
  exact addCorrectionPlan_range L (repairPlan x p M D).value hL
    (repairPlan_range x p M D hC hM hD)

end BlockFlow.Ipm.Driver
