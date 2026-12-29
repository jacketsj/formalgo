import BlockFlow.Impl.Build.Data
import BlockFlow.Impl.Build.Payload

/-!
# Output lengths of the indexed builder

The closed row and column lengths add up to the payload of the
open tables. Sorting uses one key bucket per block and one temporary
record per column entry, including repeated keys.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- Number of row and column records exposed to the iterative solver. -/
def records {N p q : ℕ} (d : SysData V N p q) :=
  (∑ c, d.rowLen c) + ∑ j, d.colLen j

-- Sketch: The first scatter, the second scatter and the original
-- columns have exactly the same aggregate size.
theorem sort_sizes (s : State V m J L K) :
    let r := Method.readVector (Buckets.close s.1.cols)
    Buckets.size (Buckets.byKey Prod.fst r) = Buckets.size s.1.cols ∧
    Buckets.size (Buckets.sortRows Prod.fst r) = Buckets.size s.1.cols := by
  simp only [Buckets.size_byKey, Buckets.size_sortRows, Buckets.close_read]
  simp [Buckets.forward, Buckets.size]

-- Sketch: Read the result of the closing method through its exact
-- equation, then use reversal and stable sort length preservation.
theorem finish_size (zero negOne : V) (coefs : Fin (m + (m + J)) → V × V × V)
    (f0 : Fin (m + (m + K)) → V) (s : State V m J L K) :
    (finish x zero negOne coefs f0 s).Ensures
      (fun out => records out.1 = payload s) := by
  rw [finish_eq]
  unfold reference
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro pre
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro lo
  rw [Method.ensures_pure]
  simp [records, l3a_mkOut, observe, Tables.view, payload, cells,
    Buckets.forward, Buckets.size]

-- Sketch: All preliminary replies are unrestricted. The joint size
-- estimate on the three sparse sweeps reaches the final system intact.
theorem data_size : (data x).Ensures (fun out => records out.1 ≤ capacity x) := by
  unfold data
  iterate 12
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro
  rw [Method.ensures_bind]
  refine (sweeps_size x _ _ _ _ _ _).weaken ?_
  intro s hs
  exact (finish_size x _ _ _ _ s).weaken fun out he => he.trans_le hs

end BlockFlow.Impl.Build
