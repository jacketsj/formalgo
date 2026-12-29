import BlockFlow.MaxFlow.Seed.Data
import BlockFlow.MaxFlow.Check.Fold
import BlockFlow.MaxFlow.Pack.Keys
import BlockFlow.MaxFlow.Reduction

/-!
# The capacity scan computes the doubled starting imbalance

The two unsigned arrays are accumulated separately. An edge on
a loop is counted in both arrays and contributes zero to their
difference. The scalar capacity sum is computed in the same pass.
-/

namespace BlockFlow.MaxFlow.Seed

open Engine Engine.Library

variable (P : Input) (F : Nat)

/-- Structural invariant for the two scans. -/
def Sized (s : Counts) := s.1.length = P.n ∧ s.2.1.length = P.n

-- Sketch: Updating either array preserves its length.
theorem update_size (s : Counts) (h : Sized P s) (e : Fin P.m) :
    Sized P (update (Check.graph P,F) s e.val) := by
  simpa only [Sized, update, Check.bump, List.length_set] using h

-- Sketch: A read of the first array counts exactly the heads at v.
theorem incoming_eq (v : Fin P.n) :
    (scan (Check.graph P,F)).1.getD v.val 0 =
      ∑ e, if P.G.head e = v then P.cap e else 0 := by
  rw [scan, Pack.count_graph]
  refine Check.fold_sum (update (Check.graph P,F)) (fun s => s.1.getD v.val 0)
    (Sized P) (fun e => if P.G.head e = v then P.cap e else 0)
    (update_size P F) ?_ _ (by simp [Sized, init, Check.graph]) ?_
  · intro s h e
    simp only [update, Pack.edge_graph, Check.read_bump s.1 _ _ v.val
      (by rw [h.1]; exact v.isLt), Fin.val_inj]
  · simp [init, Check.graph, List.getD, v.isLt]
-- Sketch: A read of the second array counts exactly the tails at v.
theorem outgoing_eq (v : Fin P.n) :
    (scan (Check.graph P,F)).2.1.getD v.val 0 =
      ∑ e, if P.G.tail e = v then P.cap e else 0 := by
  rw [scan, Pack.count_graph]
  refine Check.fold_sum (update (Check.graph P,F)) (fun s => s.2.1.getD v.val 0)
    (Sized P) (fun e => if P.G.tail e = v then P.cap e else 0)
    (update_size P F) ?_ _ (by simp [Sized, init, Check.graph]) ?_
  · intro s h e
    simp only [update, Pack.edge_graph, Check.read_bump s.2.1 _ _ v.val
      (by rw [h.2]; exact v.isLt), Fin.val_inj]
  · simp [init, Check.graph, List.getD, v.isLt]

-- Sketch: Add all capacities exactly once in the same edge order.
theorem sum_eq : (scan (Check.graph P,F)).2.2 = P.capSum := by
  rw [scan, Pack.count_graph]
  exact Check.fold_sum (update (Check.graph P,F)) (fun s => s.2.2)
    (Sized P) P.cap (update_size P F) (fun s _ e => by simp [update, Pack.edge_graph])
    _ (by simp [Sized, init, Check.graph]) rfl

/-- Result of the incidence scan at a represented input. -/
def state := ((Check.graph P, F), scan (Check.graph P,F))

-- Sketch: Separate the incoming and outgoing parts of the incidence
-- sum. Scaling the half-capacity start by two cancels its denominator.
theorem imbalance (v : Fin P.n) :
    (incoming (state P F) v.val : ℝ) - outgoing (state P F) v.val = 2 * P.imb v := by
  rw [incoming, outgoing, state, incoming_eq, outgoing_eq, Input.imb, Digraph.inflow]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

end BlockFlow.MaxFlow.Seed
