import BlockFlow.Gen.BinaryRounding.IntegerPlan

/-!
# Exact residual numerator by an indexed incidence scan

For a stored graph, a dyadic numerator and the required demand
numerator, compute the residual demand D - ∂ᵀM. Each edge updates
its tail and then its head, including loops whose two updates
cancel. The work is a single exact-integer indexed pass.
-/

namespace BlockFlow.Gen.ForestRoute

open Engine Engine.Library BlockFlow.Gen.BinaryRounding Finset

variable {n m : ℕ}

/-- Apply one edge's negative inflow to the running residual. -/
def residualStep (x : Euler.Input n m) (M : Vector ℤ m) (e : Fin m)
    (d : Vector ℤ n) : Vector ℤ n :=
  let u := x.graph.src e
  let v := x.graph.dst e
  let z := d.set u.val (vectorFn d u + vectorFn M e)
  z.set v.val (vectorFn z v - vectorFn M e)

/-- The two indexed updates implement exactly the edge incidence,
also when the two endpoints coincide. -/
-- Sketch: Split on the queried vertex's equality to each endpoint.
theorem residualStep_entry (x : Euler.Input n m) (M : Vector ℤ m) (e : Fin m)
    (d : Vector ℤ n) (v : Fin n) :
    vectorFn (residualStep x M e d) v =
      vectorFn d v + ((if x.graph.src e = v then vectorFn M e else 0) -
        (if x.graph.dst e = v then vectorFn M e else 0)) := by
  simp only [residualStep, vectorFn, Vector.getElem_set]
  by_cases hs : x.graph.src e = v <;> by_cases ht : x.graph.dst e = v <;>
    simp [Fin.val_inj, hs, ht]; ring

/-- One charged residual update. The fixed fee counts the edge
visit, endpoint and numerator reads, two indexed accumulator reads,
two exact integer updates and two writes. -/
def residualStepPlan (x : Euler.Input n m) (M : Vector ℤ m) (e : Fin m)
    (d : Vector ℤ n) : Charged (Vector ℤ n) :=
  Charged.pay 10 (residualStep x M e d)

/-- Fold the exact residual updates over the supplied edge enumeration. -/
def residualFold (x : Euler.Input n m) (M : Vector ℤ m) :
    List (Fin m) → Vector ℤ n → Charged (Vector ℤ n)
  | [], d => Charged.free d
  | e :: es, d => (residualStepPlan x M e d).thenDo (residualFold x M es)

/-- The fold accumulates the incidence contributions of its edges. -/
-- Sketch: Induct over the edge enumeration and use residualStep_entry.
theorem residualFold_entry (x : Euler.Input n m) (M : Vector ℤ m) (es : List (Fin m))
    (d : Vector ℤ n) (v : Fin n) :
    vectorFn (residualFold x M es d).value v =
      vectorFn d v + (es.map fun e =>
        (if x.graph.src e = v then vectorFn M e else 0) -
          (if x.graph.dst e = v then vectorFn M e else 0)).sum := by
  induction es generalizing d with
  | nil => simp [residualFold]
  | cons e es ih =>
    simp [residualFold, residualStepPlan, ih, residualStep_entry, add_assoc]

/-- The charge of the fold counts every visited edge. -/
-- Sketch: Add the fixed two-incidence fee in each recursive step.
theorem residualFold_cost (x : Euler.Input n m) (M : Vector ℤ m) (es : List (Fin m))
    (d : Vector ℤ n) : (residualFold x M es d).cost = 10 * es.length := by
  induction es generalizing d with
  | nil => simp [residualFold]
  | cons e es ih => simp [residualFold, residualStepPlan, ih, Nat.mul_succ, Nat.add_comm]

/-- Starting at the stored demand, subtract the inflow numerator. -/
def residualPlan (x : Euler.Input n m) (M : Vector ℤ m) (D : Vector ℤ n) :
    Charged (Vector ℤ n) :=
  residualFold x M (List.finRange m) D

/-- The actual residual vector is exactly the mathematical
integer residual demand. -/
-- Sketch: Sum the incidence update identity over the finite edge set.
theorem residualPlan_value (x : Euler.Input n m) (M : Vector ℤ m) (D : Vector ℤ n) :
    vectorFn (residualPlan x M D).value =
      fun v => vectorFn D v - (storedGraph x).inflow (vectorFn M) v := by
  funext v
  rw [residualPlan, residualFold_entry, ← List.sum_toFinset _ (List.nodup_finRange m)]
  simp only [List.toFinset_finRange, storedGraph, Digraph.inflow, sum_sub_distrib]
  have h (a b c : ℤ) : a + (b - c) = a - (c - b) := by omega
  exact h _ _ _

/-- The residual scan has linear exact integer work. -/
-- Sketch: Substitute finRange's length into the fold's cost equality.
theorem residualPlan_cost (x : Euler.Input n m) (M : Vector ℤ m) (D : Vector ℤ n) :
    (residualPlan x M D).cost = 10 * m := by
  simp [residualPlan, residualFold_cost]

end BlockFlow.Gen.ForestRoute
