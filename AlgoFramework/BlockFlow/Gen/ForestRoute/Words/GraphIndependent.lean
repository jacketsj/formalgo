import BlockFlow.Gen.ForestRoute.RepairPlan

/-! Once parent pointers and the original directed endpoints
are fixed, exact common-denominator repair does not read the
enabled-edge mask. This permits all-enabled physical discovery
and subsequent repair of the same stored graph. -/

namespace BlockFlow.Gen.ForestRoute
open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

-- Sketch: Each residual step reads only the original endpoint
-- pair and flow numerator; the actual charged fold is identical.
theorem residualPlan_graph {x y : Euler.Input n m} (h : x.graph=y.graph) (M : Vector ℤ m) (D : Vector ℤ n) :
    residualPlan x M D=residualPlan y M D := by
  have aux (es : List (Fin m)) (d : Vector ℤ n) :
      residualFold x M es d=residualFold y M es d := by
    induction es generalizing d with
    | nil => rfl
    | cons e es ih =>
      simp only [residualFold,residualStepPlan,residualStep,h]
      rw [funext ih]
  exact aux _ _

-- Sketch: The parent direction and original endpoints determine
-- every charged postorder step, independently of the mask.
theorem routePlan_graph {x y : Euler.Input n m} (h : x.graph=y.graph) (p : Postorder n m) (D : Vector ℤ n) :
    routePlan x p D=routePlan y p D := by
  have aux (vs : List (Fin n)) (s : RouteState n m) :
      routeFold x p vs s=routeFold y p vs s := by
    induction vs generalizing s with
    | nil => rfl
    | cons v vs ih =>
      simp only [routeFold,routeStepPlan,routeStep,h]
      rw [funext ih]
  simp [routePlan,aux]

-- Sketch: Compose the exact residual, route and final correction
-- addition identities.
theorem repairPlan_graph {x y : Euler.Input n m} (h : x.graph=y.graph) (p : Postorder n m)
    (M : Vector ℤ m) (D : Vector ℤ n) :
    repairPlan x p M D=repairPlan y p M D := by
  simp [repairPlan,residualPlan_graph h,routePlan_graph h]

end BlockFlow.Gen.ForestRoute
