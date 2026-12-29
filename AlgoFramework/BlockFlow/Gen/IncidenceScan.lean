import BlockFlow.Core.Graph
import Engine.Fold

/-!
# Sparse two-endpoint accumulation

An edge contributes a specified additive quantity to each of its two
endpoint cells. One scan accumulating those contributions gives the
finite sums of the incidence operator. Equal endpoints are handled by
the second update reading the first update's result. This is the common
indexed transition for net inflow and weighted degree calculations.
The Engine fold counts edge transitions, with indexed scalar pricing
left to the implementation using the scan.
-/

namespace BlockFlow.Gen

open Finset

variable {n m : ℕ} (G : Digraph n m) {R : Type} [AddCommMonoid R]

/-- Accumulate one value at each endpoint, using two indexed updates. -/
def endpointStep (atTail atHead : Fin m → R) (acc : Fin n → R) (e : Fin m) : Fin n → R :=
  let next := Function.update acc (G.tail e) (acc (G.tail e) + atTail e)
  Function.update next (G.head e) (next (G.head e) + atHead e)

/-- Contribution of the two endpoints of an edge at one coordinate. -/
def endpointTerm (atTail atHead : Fin m → R) (v : Fin n) (e : Fin m) : R :=
  (if G.tail e = v then atTail e else 0) + (if G.head e = v then atHead e else 0)

-- Sketch: Inspect the updated endpoint coordinates. The shared-endpoint case
-- adds both contributions in sequence.
theorem endpointStep_eq (atTail atHead : Fin m → R) (acc : Fin n → R) (e : Fin m) (v : Fin n) :
    endpointStep G atTail atHead acc e v = acc v + endpointTerm G atTail atHead v e := by
  unfold endpointStep endpointTerm
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [Function.update_apply, ht, hh, Ne.symm, add_assoc]

/-- Scan the edge list once from a zero accumulator. -/
def endpointScan (atTail atHead : Fin m → R) : Fin n → R :=
  (List.finRange m).foldl (endpointStep G atTail atHead) fun _ => 0

-- Sketch: The individual updates add their contributions, so induction over
-- the edge scan yields the original coordinate plus the corresponding sum.
theorem endpointFold_eq (atTail atHead : Fin m → R) (es : List (Fin m))
    (acc : Fin n → R) (v : Fin n) :
    (es.foldl (endpointStep G atTail atHead) acc) v =
      acc v + (es.map (endpointTerm G atTail atHead v)).sum := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, endpointStep_eq, add_assoc]

-- Sketch: Every edge appears exactly once in the index enumeration.
theorem endpointScan_eq (atTail atHead : Fin m → R) (v : Fin n) :
    endpointScan G atTail atHead v = ∑ e, endpointTerm G atTail atHead v e := by
  rw [endpointScan, endpointFold_eq, zero_add,
    ← List.sum_toFinset _ (List.nodup_finRange m), List.toFinset_finRange]

-- Sketch: The Engine fold exposes one loop transition per listed edge and the
-- resulting table is exactly the endpoint-contribution accumulation.
theorem endpointFold_correct (atTail atHead : Fin m → R) :
    (Engine.Kernel.fold (endpointStep G atTail atHead)).Solves
      (fun x y => y.1 = x.1 ∧ ∀ v, y.2 v = x.2 v +
        (x.1.map (endpointTerm G atTail atHead v)).sum)
      (fun x => x.1.length + 1) := by
  intro x
  obtain ⟨y, k, hr, hy, hk⟩ := Engine.Kernel.fold_correct (endpointStep G atTail atHead) x
  exact ⟨y, k, hr, ⟨hy.1, fun v => by rw [hy.2, endpointFold_eq]⟩, hk⟩

variable {S : Type} [AddCommGroup S]

/-- Net inflow table by one incidence scan of the signed edge vector. -/
def inflowScan (f : Fin m → S) : Fin n → S := endpointScan G (fun e => -f e) f

-- Sketch: A negative tail contribution and a positive head contribution
-- reproduce the signed incidence convention, including loops.
theorem inflowScan_eq (f : Fin m → S) : inflowScan G f = G.inflow f := by
  funext v
  unfold inflowScan Digraph.inflow
  rw [endpointScan_eq]
  apply sum_congr rfl
  intro e _
  unfold endpointTerm
  split_ifs <;> simp [sub_eq_add_neg, add_comm]

end BlockFlow.Gen
