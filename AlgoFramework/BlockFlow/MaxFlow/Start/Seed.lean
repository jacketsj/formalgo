import BlockFlow.MaxFlow.Start.View

/-!
# Prepare the decision frame from the original graph

The capacity array of the reduced graph is shared with the grid
check. Integer setup computes the doubled starting vector and its
objective. The actual scalar service initializes every numerical field.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

open BlockFlow.Spec BlockFlow.Impl.Stage

variable {V : Type} [Inhabited V] (orig : Euler.Input P.n P.m) (cap : Vector ℕ P.m)
    (F : ℕ) (data : P.ExactGridData)

/-- Retain the starting vector alongside the doubled objective. -/
def seedData : Charged (Vector ℤ P.redEdges × ℤ) :=
  (P.startPlan orig cap F).thenDo fun x => (P.startCost x).map fun c => (x, c)

/-- Initialize mutable arrays from the retained grid data and original input. -/
def initialM : Method (OpRet V) (Frame V P.n P.redEdges P.redEdges) :=
  let d := (P.seedData orig cap F).value
  seed P.n data.upper d.1 d.2

-- Sketch: Add the linear starting-flow scan and one objective scan.
theorem seedData_cost : (P.seedData orig cap F).cost ≤ 44 * P.redEdges + 1 := by
  simp only [seedData, Charged.thenDo_cost, Charged.map_cost, startCost, Charged.pay_cost]
  have := P.startPlan_cost orig cap F
  omega

-- Sketch: The numerical request count is independent of all integer data.
theorem initialM_within (hCost : ℕ) :
    (P.initialM (V := V) orig cap F data).Within (opFee hCost) (P.redEdges * 6 + 5) :=
  seed_within _ _ _ _ _

-- Sketch: Combine exact integer numerators and the two reciprocal
-- identities. The resulting arrays are the scheduled first point.
theorem initialM_eq (hF : F ≤ P.capSum) (hcap : ∀ e, 0 < P.cap e)
    (ho : storedGraph orig = P.G) (hc : vectorFn cap = P.cap)
    {bits : ℕ} (hd : ExactGridData.Rep P F bits data) :
    evalExact (P.initialM (V := ℝ) orig cap F data) = (P.thresholdProblem F hF hcap).initial := by
  have hx := P.startPlan_entry orig cap ho hc F
  have ht := P.startCost_eq F hcap _ hx
  have hu : (fun i : Fin P.redEdges => (data.upper[i.val] : ℝ)) = (P.reduced F hcap).upper := by
    funext i
    rw [P.reduced_upper_int]
    exact congrArg Int.cast (congrFun hd.upper i)
  simp only [initialM, seedData, Charged.thenDo_value, Charged.map_value]
  rw [seed_eval _ _ _ _ _ _ hx ht, hu]
  exact P.startView_eq F hcap hF

end BlockFlow.MaxFlow.Input
