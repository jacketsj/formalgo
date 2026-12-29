import BlockFlow.Gen.ForestRoute.PostorderCorrect

/-!
# Exact common-denominator repair with a represented forest

Compute the residual demand from the numerator, route it by a
postorder pass and add the routed corrections to the numerator.
The entire computation uses exact integer additions,
subtractions and indexed storage. No denominator expansion
is needed. Its cost is linear in vertices and edges.
-/

namespace BlockFlow.Gen.ForestRoute

open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

/-- Add the stored correction to the stored flow numerator. -/
def addCorrectionPlan (M z : Vector ℤ m) : Charged (Vector ℤ m) :=
  vectorPlan (fun e => Charged.pay 3 (vectorFn M e + vectorFn z e)) 0

/-- The vector pass adds exactly the edgewise correction. -/
-- Sketch: Apply the charged vector materialization equality.
theorem addCorrectionPlan_value (M z : Vector ℤ m) :
    vectorFn (addCorrectionPlan M z).value = vectorFn M + vectorFn z := by
  funext e
  simp [addCorrectionPlan, vectorPlan_value, vectorFn]

/-- The addition pass uses two reads and one integer addition per edge. -/
-- Sketch: Add the indexed materialization overhead.
theorem addCorrectionPlan_cost (M z : Vector ℤ m) :
    (addCorrectionPlan M z).cost ≤ 6 * m := by
  have h := vectorPlan_cost_le (fun e => Charged.pay 3 (vectorFn M e + vectorFn z e))
    0 (fee := 3) (fun _ => le_rfl)
  unfold addCorrectionPlan
  omega

/-- Exact integer forest repair of the stored numerator. -/
def repairPlan (x : Euler.Input n m) (p : Postorder n m) (M : Vector ℤ m)
    (D : Vector ℤ n) : Charged (Vector ℤ m) :=
  (residualPlan x M D).thenDo fun d =>
    (routePlan x p d).thenDo (addCorrectionPlan M)

/-- Every supplied postorder visit and edge scan is charged. -/
-- Sketch: Compose residual, postorder and correction addition costs.
theorem repairPlan_cost (x : Euler.Input n m) (p : Postorder n m) (M : Vector ℤ m)
    (D : Vector ℤ n) :
    (repairPlan x p M D).cost ≤ 17 * m + 12 * p.vertices.length := by
  have ha := addCorrectionPlan_cost M (routePlan x p (residualPlan x M D).value).value
  simp only [repairPlan, Charged.thenDo_cost, residualPlan_cost, routePlan_cost]
  omega

/-- For a valid represented forest the work bound is linear in
the original graph size. -/
-- Sketch: Substitute the represented postorder's exact length.
theorem repairPlan_cost_of_rep {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) (M : Vector ℤ m) (D : Vector ℤ n) :
    (repairPlan x p M D).cost ≤ 17 * m + 12 * n := by
  simpa only [h.length] using repairPlan_cost x p M D

/-- The actual repair equals any prescribed balanced integer
numerator differing from M only on the represented forest. -/
-- Sketch: Its difference from M is a supported exact routing
-- of the computed residual. Apply postorder correctness and
-- the final correction addition equality.
theorem repairPlan_correct {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) (M : Vector ℤ m) (D : Vector ℤ n)
    (Y : Fin m → ℤ) (hbal : (storedGraph x).inflow Y = vectorFn D)
    (hsupp : ∀ e, e ∉ F → Y e = vectorFn M e) :
    vectorFn (repairPlan x p M D).value = Y := by
  let z : Fin m → ℤ := Y - vectorFn M
  let d := (residualPlan x M D).value
  have hzbal : (storedGraph x).inflow z = vectorFn d := by
    funext v
    have hh := congrFun hbal v
    have hd := congrFun (residualPlan_value x M D) v
    change vectorFn d v = vectorFn D v - (storedGraph x).inflow (vectorFn M) v at hd
    have hfun : z + vectorFn M = Y := by simp [z]
    rw [← hfun, (storedGraph x).inflow_add] at hh
    omega
  have hzsupp (e : Fin m) (he : e ∉ F) : z e = 0 := by simp [z, hsupp e he]
  have hy := routePlan_correct h d z hzbal hzsupp
  simp only [repairPlan, Charged.thenDo_value, addCorrectionPlan_value]
  change vectorFn M + vectorFn (routePlan x p d).value = Y
  simp [hy, z]

end BlockFlow.Gen.ForestRoute
