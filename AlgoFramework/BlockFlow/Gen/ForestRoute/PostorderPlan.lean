import BlockFlow.Gen.ForestRoute.Represented

/-!
# Executable postorder accumulation

Each nonroot vertex exports its residual to the parent vertex
on the parent edge, with the sign dictated by the original
edge direction. The parent accumulator receives the child's
residual, and the routed edge receives its exact integer
correction. This is one fixed-size indexed operation per
postorder entry and one allocation of the edge correction table.
-/

namespace BlockFlow.Gen.ForestRoute

open Engine Engine.Library BlockFlow.Gen.BinaryRounding

variable {n m : ℕ}

/-- Remaining residual demand and accumulated correction edges. -/
structure RouteState (n m : ℕ) where
  residual : Vector ℤ n
  correction : Vector ℤ m

/-- One nonroot vertex discharges its entire residual to its parent.
A root has no parent edge and leaves the table unchanged. -/
def routeStep (x : Euler.Input n m) (p : Postorder n m) (v : Fin n)
    (s : RouteState n m) : RouteState n m :=
  match p.parent v with
  | none => s
  | some a =>
    let u := x.graph.head a
    let q := vectorFn s.residual v
    let r := s.residual.set u.val (vectorFn s.residual u + q)
    ⟨r.set v.val 0, s.correction.set a.1.val (if a.2 then -q else q)⟩

/-- A charged postorder visit. The fixed fee covers the visit,
parent-arc lookup and test, endpoint lookup, two residual
reads, addition, residual writes, sign and correction write. -/
def routeStepPlan (x : Euler.Input n m) (p : Postorder n m) (v : Fin n)
    (s : RouteState n m) : Charged (RouteState n m) :=
  Charged.pay 12 (routeStep x p v s)

/-- The actual charged postorder traversal. -/
def routeFold (x : Euler.Input n m) (p : Postorder n m) :
    List (Fin n) → RouteState n m → Charged (RouteState n m)
  | [], s => Charged.free s
  | v :: vs, s => (routeStepPlan x p v s).thenDo (routeFold x p vs)

/-- The postorder fold charges every supplied vertex visit. -/
-- Sketch: Sum the fixed charge over the list recursion.
theorem routeFold_cost (x : Euler.Input n m) (p : Postorder n m) (vs : List (Fin n))
    (s : RouteState n m) : (routeFold x p vs s).cost = 12 * vs.length := by
  induction vs generalizing s with
  | nil => simp [routeFold]
  | cons v vs ih => simp [routeFold, routeStepPlan, ih, Nat.mul_succ, Nat.add_comm]

/-- Route the integer residual through the represented forest. -/
def routePlan (x : Euler.Input n m) (p : Postorder n m) (d : Vector ℤ n) :
    Charged (Vector ℤ m) :=
  (Charged.pay m (Vector.replicate m (0 : ℤ))).thenDo fun z =>
    (routeFold x p p.vertices ⟨d, z⟩).map RouteState.correction

/-- The charged plan pays one allocation and one postorder scan. -/
-- Sketch: Substitute the fold charge; no representation hypotheses
-- are needed for the supplied list length bound.
theorem routePlan_cost (x : Euler.Input n m) (p : Postorder n m) (d : Vector ℤ n) :
    (routePlan x p d).cost = m + 12 * p.vertices.length := by
  simp [routePlan, routeFold_cost]

/-- A valid postorder gives linear work in the graph size. -/
-- Sketch: Its vertex enumeration has exactly n entries.
theorem routePlan_cost_of_rep {x : Euler.Input n m} {p : Postorder n m}
    {F : Finset (Fin m)} (h : p.Rep x F) (d : Vector ℤ n) :
    (routePlan x p d).cost = m + 12 * n := by
  rw [routePlan_cost, h.length]

end BlockFlow.Gen.ForestRoute
