import BlockFlow.MaxFlow.Seed.Rows

/-!
# Verification of the machine's starting table

The postcondition certifies the number and content of every
output row, and the doubled initial objective computed from the
returned rows. No auxiliary values are supplied by the caller.
-/

namespace BlockFlow.MaxFlow.Seed

open Engine Engine.Library

variable (P : Input) (F : Nat) (hcap : ∀ e, 0 < P.cap e)

def read (rs : List Row) (i : Nat) := rs.getD i (0, 0, 0, 0, 0)

-- Sketch: The map over a consecutive range preserves positions.
theorem length_eq : (output (Check.graph P,F)).1.length = P.redEdges := by
  simp only [output, table, List.length_map, List.length_range, len, prepare, Pack.count_graph]
  rfl

-- Sketch: At a legal position the default row is never used.
theorem read_rep (e : Fin P.redEdges) :
    Represents P F hcap e (read (output (Check.graph P,F)).1 e.val) := by
  let z := prepare (Check.graph P,F)
  have hi : e.val < (List.range (len z)).length := by
    simp only [List.length_range, len, z, prepare, Pack.count_graph]
    exact e.isLt
  change Represents P F hcap e (read ((List.range (len z)).map (row z)) e.val)
  simp only [read, List.getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem_range, Option.map_some, Option.getD_some]
  exact row_rep P F hcap e

-- Sketch: Each scan increment is exactly the cost word times
-- the starting numerator. The integral cost words are zero or one.
theorem objective_eq : ((output (Check.graph P,F)).2 : ℝ) =
    2 * (P.reduced F hcap).totalCost (P.start F) := by
  let rs := (output (Check.graph P,F)).1
  let w := fun i : Fin P.redEdges =>
    (read rs i.val).2.2.2.1 * (read rs i.val).2.2.2.2
  have he : (output (Check.graph P,F)).2 = ∑ i, w i := by
    change (List.range rs.length).foldl (addCost rs) 0 = _
    rw [show rs.length = P.redEdges from length_eq P F]
    exact Check.fold_sum (addCost rs) id (fun _ => True) w (by simp)
      (fun _ _ _ => rfl) 0 trivial rfl
  rw [he, P.reduced_totalCost_eq, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := read_rep P F hcap i
  dsimp only [w, rs]
  rw [Nat.cast_mul, h.cost, h.start]
  ring

end BlockFlow.MaxFlow.Seed
