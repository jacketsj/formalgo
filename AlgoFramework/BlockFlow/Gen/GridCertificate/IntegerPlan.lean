import BlockFlow.Gen.BinaryRounding.IntegerPlan

/-!
# Exact integer linear certificate on a common grid

For a zero-lower-bound integral box and integral linear edge
costs, both flow and price have a common positive denominator.
The reduced gradient numerator is μc−(p_head−p_tail).
Products in the certificate gap have denominator μ², and
the objective has denominator μ. At ε=1, δ=1/4 the exact
stopping test is the integer inequality 4(2gap−μ objective)
≤ μ². The positive decision uses 2 objective < μ.

All quantities are computed by a single charged edge scan
and fixed-size exact integer arithmetic. No scalar rounding
service is needed after the common-grid numerator and price
vectors have been produced.
-/

namespace BlockFlow.Gen.GridCertificate

open Engine Engine.Library BlockFlow.Gen.BinaryRounding Finset

variable {n m : ℕ}

/-- Exact integer inputs for the grid certificate. Capacity
and cost vectors hold the unscaled integral model data. -/
structure Input (n m : ℕ) where
  graph : Euler.Input n m
  denom : ℕ
  flow : Vector ℤ m
  price : Vector ℤ n
  upper : Vector ℤ m
  cost : Vector ℤ m

/-- The reduced-gradient numerator on one edge. -/
def Input.gradientNum (a : Input n m) (e : Fin m) : ℤ :=
  (a.denom : ℤ) * vectorFn a.cost e -
    (vectorFn a.price (a.graph.graph.dst e) - vectorFn a.price (a.graph.graph.src e))

/-- The gap maximum numerator on one edge, with denominator μ². -/
def Input.gapNum (a : Input n m) (e : Fin m) : ℤ :=
  let g := a.gradientNum e
  let f := vectorFn a.flow e
  let s := (a.denom : ℤ) * vectorFn a.upper e - f
  max (g * f) (-(g * s))

/-- The linear objective numerator on one edge, with denominator μ. -/
def Input.objectiveNum (a : Input n m) (e : Fin m) : ℤ :=
  vectorFn a.cost e * vectorFn a.flow e

/-- The two accumulated integer sums. -/
structure Sums where
  gap : ℤ
  objective : ℤ

/-- One charged exact-integer certificate contribution. The fixed
fee counts the edge visit, endpoint, price, flow, capacity and
cost reads, products, subtractions, maximum, sum updates and
accumulator record. -/
def sumStep (a : Input n m) (e : Fin m) (s : Sums) : Charged Sums :=
  Charged.pay 26 ⟨s.gap + a.gapNum e, s.objective + a.objectiveNum e⟩

/-- Charged edge scan for both certificate sums. -/
def sumFold (a : Input n m) : List (Fin m) → Sums → Charged Sums
  | [], s => Charged.free s
  | e :: es, s => (sumStep a e s).thenDo (sumFold a es)

/-- The accumulated gap is exactly the sum of its integer terms. -/
-- Sketch: Induct over the edge enumeration, using addition associativity.
theorem sumFold_gap (a : Input n m) (es : List (Fin m)) (s : Sums) :
    (sumFold a es s).value.gap = s.gap + (es.map a.gapNum).sum := by
  induction es generalizing s with
  | nil => simp [sumFold]
  | cons e es ih => simp [sumFold, sumStep, ih, add_assoc]

/-- The accumulated objective is exactly its integer linear sum. -/
-- Sketch: Induct over the same edge enumeration.
theorem sumFold_objective (a : Input n m) (es : List (Fin m)) (s : Sums) :
    (sumFold a es s).value.objective = s.objective + (es.map a.objectiveNum).sum := by
  induction es generalizing s with
  | nil => simp [sumFold]
  | cons e es ih => simp [sumFold, sumStep, ih, add_assoc]

/-- The edge scan charge counts every supplied edge. -/
-- Sketch: Add the fixed local fee over the list recursion.
@[simp] theorem sumFold_cost (a : Input n m) (es : List (Fin m)) (s : Sums) :
    (sumFold a es s).cost = 26 * es.length := by
  induction es generalizing s with
  | nil => simp [sumFold]
  | cons e es ih => simp [sumFold, sumStep, ih, Nat.mul_succ, Nat.add_comm]

/-- The exact certificate scan's returned integer sums and decisions. -/
structure Result where
  gap : ℤ
  objective : ℤ
  excess : ℤ
  passes : Bool
  positive : Bool

/-- Evaluate the stopping and threshold comparisons from the
two accumulated sums, using fixed exact integer operations.
Here passes means the certificate excess is at most 1/4;
positive means the reduced objective is strictly below 1/2. -/
def finish (μ : ℕ) (s : Sums) : Result :=
  let excess := 2 * s.gap - (μ : ℤ) * s.objective
  let square : ℤ := (μ : ℤ) * (μ : ℤ)
  ⟨s.gap, s.objective, excess, decide (4 * excess ≤ square),
    decide (2 * s.objective < (μ : ℤ))⟩

/-- Actual charged exact-grid stopping and objective test. -/
def testPlan (a : Input n m) : Charged Result :=
  (sumFold a (List.finRange m) ⟨0, 0⟩).thenDo fun s =>
    Charged.pay 12 (finish a.denom s)

/-- The exact scan supplies the mathematical numerator sums
and both integer comparison results. -/
-- Sketch: Rewrite the finite enumeration sums as finite edge
-- sums, then expand the fixed comparison record.
theorem testPlan_value (a : Input n m) :
    (testPlan a).value =
      finish a.denom ⟨∑ e, a.gapNum e, ∑ e, a.objectiveNum e⟩ := by
  have hg := sumFold_gap a (List.finRange m) ⟨0, 0⟩
  have ho := sumFold_objective a (List.finRange m) ⟨0, 0⟩
  simp only [zero_add] at hg ho
  rw [← List.sum_toFinset _ (List.nodup_finRange m)] at hg ho
  simp only [List.toFinset_finRange] at hg ho
  have he : (sumFold a (List.finRange m) ⟨0, 0⟩).value =
      ⟨∑ e, a.gapNum e, ∑ e, a.objectiveNum e⟩ := by
    cases h : (sumFold a (List.finRange m) ⟨0, 0⟩).value with
    | mk gap objective =>
      rw [h] at hg ho
      exact congrArg₂ Sums.mk hg ho
  simp [testPlan, he]

/-- Exact test work is linear in the number of edges. -/
-- Sketch: Charge one complete edge scan and the constant-size
-- excess and threshold comparisons.
@[simp] theorem testPlan_cost (a : Input n m) : (testPlan a).cost = 26 * m + 12 := by
  simp [testPlan]

end BlockFlow.Gen.GridCertificate
