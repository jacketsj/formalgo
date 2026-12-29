import BlockFlow.MaxFlow.Start.Residual

/-!
# Half-integral star and bypass flows

Store the doubled inflow and outflow assigned to each star edge.
One sum over the outgoing star gives the value before adding the
two bypass arcs. All calculations here are integer operations.
-/

namespace BlockFlow.MaxFlow.Input

open Engine Engine.Library BlockFlow.Gen.BinaryRounding BlockFlow.Gen.ForestRoute

variable (P : Input)

/-- Twice the starting value on the source star. -/
def sourceNum (z : Vector ℤ P.n) (v : Fin P.n) :=
  if v = P.s ∨ v = P.t then 2 else max (vectorFn z v) 0 + 2

/-- Twice the starting value on the sink star. -/
def sinkNum (z : Vector ℤ P.n) (v : Fin P.n) :=
  if v = P.s ∨ v = P.t then 2 else max (-vectorFn z v) 0 + 2

/-- The current directed imbalance at the sink, before the bypass. -/
def preNum (z : Vector ℤ P.n) : ℤ :=
  -vectorFn z P.t +
    ((List.finRange P.n).map (fun v => if v ≠ P.t then P.sinkNum z v else 0)).sum + 2

/-- A doubled starting value for each auxiliary edge. -/
def auxNum (F : ℕ) (z : Vector ℤ P.n) (p : ℤ) (k : Fin (2 * P.n + 2)) : ℤ :=
  if h : k.val < P.n then P.sourceNum z ⟨k.val, h⟩
  else if h' : k.val < 2 * P.n then P.sinkNum z ⟨k.val - P.n, by omega⟩
  else if k.val = 2 * P.n then max (2 * F - p) 0 + 2
  else max (p - 2 * F) 0 + 2

variable {z : Vector ℤ P.n} (hz : ∀ v, (↑(vectorFn z v) : ℝ) = -(2 * P.imb v))

include hz

-- Sketch: Cancel the factor two through the positive part at a source edge.
theorem sourceNum_eq (v : Fin P.n) : (P.sourceNum z v : ℝ) = 2 * P.inVal v := by
  unfold sourceNum inVal
  split_ifs <;> push_cast
  · ring
  · rw [hz, mul_add, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    simp

-- Sketch: The sink uses the opposite sign of the same imbalance.
theorem sinkNum_eq (v : Fin P.n) : (P.sinkNum z v : ℝ) = 2 * P.outVal v := by
  unfold sinkNum outVal
  split_ifs <;> push_cast
  · ring
  · rw [hz, mul_add, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    simp

-- Sketch: Replace the stored scan by a finite sum, omitting the loop
-- at the sink. Substitute the doubled sink values term by term.
theorem preNum_eq : (P.preNum z : ℝ) = 2 * P.preT := by
  rw [preNum, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  unfold preT
  rw [Finset.sum_filter, mul_add, mul_add, Finset.mul_sum]
  push_cast
  simp only [hz, neg_neg, mul_ite, mul_zero, mul_one,
    P.sinkNum_eq hz]

-- Sketch: Substitute the common pre-bypass value only at the last
-- two positions. Each bypass starts one unit above its positive part.
theorem auxNum_eq (F : ℕ) (k : Fin (2 * P.n + 2)) :
    (P.auxNum F z (P.preNum z) k : ℝ) = 2 * P.auxStart F k := by
  unfold auxNum auxStart
  split_ifs
  · exact P.sourceNum_eq hz _
  · exact P.sinkNum_eq hz _
  all_goals
    push_cast
    rw [P.preNum_eq hz, mul_add, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    simp [mul_sub]

end BlockFlow.MaxFlow.Input
