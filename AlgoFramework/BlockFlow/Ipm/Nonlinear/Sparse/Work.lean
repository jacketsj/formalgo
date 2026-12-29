import BlockFlow.Ipm.Nonlinear.Sparse.Aggregate

/-! # Work of the scalar aggregation and the two index scatters -/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Engine Cache Impl.Fair Rbcd Spec

variable {N p q : ℕ} {V : Type} (u : Input V N p q)

def entries := ∑ i, (neighbors u.blk u.weights i).length

theorem grouped_size : entries u = ∑ c, (u.weights c).length := by
  have he (i : Fin q) : (neighbors u.blk u.weights i).length =
      ∑ c : Fin N, if u.blk c = i then (u.weights c).length else 0 := by
    rw [neighbors, List.length_flatMap, members,
      ← List.sum_toFinset _ (Fibers.nodup _ _), ← Finset.sum_filter]
    congr 1
    ext c
    simp [Fibers.mem]
  unfold entries
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

theorem column_size :
    ∑ j, (columns (neighbors u.blk u.weights) j).length = entries u := by
  simp only [columns, List.length_map]
  exact Buckets.size_byKey Prod.fst _

-- Sketch: A constant request and one addition per member or
-- per column entry, including the case of empty lists.
theorem aggregate_within [Inhabited V] (hCost : ℕ) :
    (aggregateM u).Within (opFee hCost) (1 + (N + entries u)) := by
  unfold aggregateM
  refine (Method.within_ask (R := OpRet V) (.const 0) (opFee hCost)).bind
    (m := N + entries u) fun (z : V) => ?_
  have hm := Cache.gather_within_sum (V := V) (A := V) fun i =>
    sumListM_within z u.initial (members u.blk i) hCost
  have hc := Cache.gather_within_sum (V := V) (A := V) fun j => sumListM_within z Prod.snd
    (columns (neighbors u.blk u.weights) j) hCost
  rw [column_size u] at hc
  exact (hm.mono (Fibers.size_le u.blk)).bind (m := entries u)
    fun _ => hc.bind (m := 0) fun _ => Method.within_pure _ _

-- Sketch: Scatter coordinates by block, then records by column.
-- Both charged plans are stable and visit only actual list entries.
theorem scatter_work :
    (Fibers.rowsPlan u.blk).cost +
      (Buckets.byKeyPlan Prod.fst (neighbors u.blk u.weights)).cost ≤
        p + 4*q + 7*N + 6 * entries u := by
  rw [Fibers.rowsPlan_cost]
  have ht := Buckets.byKeyPlan_cost Prod.fst (neighbors u.blk u.weights)
  unfold entries
  omega

end BlockFlow.Ipm.Nonlinear.Sparse
