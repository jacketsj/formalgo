import BlockFlow.MaxFlow.Seed.Stars
import BlockFlow.MaxFlow.Start.Cost

/-!
# Exact reduced table and starting objective

Each row contains both endpoints, the upper capacity, its linear
cost and the numerator of the half-integral starting value.
The objective is the sum of the corresponding row products.
-/

namespace BlockFlow.MaxFlow.Seed

open Engine Engine.Library

variable (P : Input) (F : Nat) (hcap : ∀ e, 0 < P.cap e)

/-- Numeric interpretation of one row of the reduced instance. -/
structure Represents (e : Fin P.redEdges) (r : Row) : Prop where
  tail : r.1 = (P.redGraph.tail e).val
  head : r.2.1 = (P.redGraph.head e).val
  cap : (r.2.2.1 : ℝ) = (P.reduced F hcap).upper e
  cost : (r.2.2.2.1 : ℝ) = P.decisionWeight e
  start : (r.2.2.2.2 : ℝ) = 2 * P.start F e

-- Sketch: Reuse the capacity sum accumulated in the first scan.
theorem big_eq : big (prepare (Check.graph P,F)) = P.Ubig F := by
  change 2 * (F + (P.n + 2) * ((scan (Check.graph P,F)).2.2 + 2)) = _
  rw [sum_eq]
  rfl

-- Sketch: Reproduce the original tail and head tests on the
-- auxiliary index, now using ordinary natural comparisons.
theorem aux_endpoints (k : Fin (2 * P.n + 2)) :
    auxTail (Check.graph P) k.val = (P.auxTail k).val ∧
      auxHead (Check.graph P) k.val = (P.auxHead k).val := by
  simp only [auxTail, auxHead, Input.auxTail, Input.auxHead, Check.graph]
  split_ifs <;> exact ⟨rfl, rfl⟩

-- Sketch: Original rows use the capacity word itself as the
-- half-flow numerator. All later positions use the two star
-- ranges and the imbalance comparison for the bypasses.
theorem row_rep (e : Fin P.redEdges) :
    Represents P F hcap e (row (prepare (Check.graph P,F)) e.val) := by
  have hr : (prepare (Check.graph P,F)).1.1.1 = Check.graph P := rfl
  refine Fin.addCases ?_ ?_ e
  · intro i
    have h : ¬ P.m ≤ i.val := by omega
    constructor <;>
      simp only [row, hr, Pack.count_graph, Fin.coe_castAdd, i.isLt, if_true, Pack.edge_graph,
        Input.redGraph, Input.reduced, Fin.addCases_left, Input.decisionWeight, h, if_false,
        Nat.cast_zero, P.start_eq_addCases]
    ring
  · intro i
    have h : P.m ≤ P.m + i.val := by omega
    have hn := Nat.not_lt.mpr h
    constructor <;>
      simp only [row, hr, Pack.count_graph, Fin.coe_natAdd, hn, if_false, Nat.add_sub_cancel_left,
        Input.redGraph, Input.reduced, Fin.addCases_right, Input.decisionWeight, h, if_true,
        Nat.cast_one, P.start_eq_addCases, big_eq, auxFlow_eq,
        (aux_endpoints P i).1, (aux_endpoints P i).2]

end BlockFlow.MaxFlow.Seed
