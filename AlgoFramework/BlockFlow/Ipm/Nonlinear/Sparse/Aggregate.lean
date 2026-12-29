import BlockFlow.Ipm.Nonlinear.Sparse.Transpose
import BlockFlow.Ipm.Nonlinear.Cache.Arithmetic
import BlockFlow.Impl.Fair.RowsMeasure

/-! # Building the block cache from coordinate data

The existing linear builder provides signed and absolute row lists,
gradient magnitudes at the initial point, and scalar parameters.
The only new real arithmetic is a segmented sum of magnitudes for
every block and for every price column.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse

open Engine Cache Impl.Fair Rbcd Spec

structure Input (V : Type) (N p q : ℕ) where
  blk : Fin N → Fin q
  rows : Fin N → Entries V (Fin p)
  weights : Fin N → Entries V (Fin p)
  initial : Fin N → V
  g : Fin p → V
  lo : Fin N → V
  mu : V

structure Input.Rep (S : SaddleSystem) (u : Input ℝ S.N S.p S.q) : Prop where
  blk : u.blk = S.blk
  rows : ∀ c, EntriesRep (u.rows c) (S.M c)
  weights : ∀ c, EntriesRep (u.weights c) (fun j => |S.M c j|)
  initial : ∀ c, u.initial c = |S.F 0 c|
  g : ∀ j, u.g j = S.g j
  lo : ∀ c, u.lo c = S.lo c
  mu : u.mu = S.mu

variable {V : Type} {N p q : ℕ}

def aggregateM [Inhabited V] (u : Input V N p q) : Method (OpRet V) (Data V N p q) := do
  let m := members u.blk
  let r := neighbors u.blk u.weights
  let cols := columns r
  let z : V ← Method.ask (R := OpRet V) (.const 0)
  let F ← Method.gather fun i => sumListM z u.initial (m i)
  let g ← Method.gather fun j => sumListM z Prod.snd (cols j)
  pure ⟨m, u.rows, r, cols, g, u.g, F, u.lo, u.mu⟩

variable {S : SaddleSystem} {u : Input ℝ S.N S.p S.q}

-- Sketch: At each column sum its represented entries. At each
-- block sum the magnitudes over exactly the fiber of the block map.
theorem aggregate_rep (hd : DisjointRows S) (hu : u.Rep S) :
    (evalExact (aggregateM u)).Rep S := by
  have hn := neighbors_rep hd hu.weights
  have hc := columns_rep _ hn
  simp only [aggregateM, evalExact_bind, evalExact_ask, evalOp, eval_gather, evalExact_pure,
    hu.blk, Rat.cast_zero]
  refine ⟨Fibers.nodup _, Fibers.mem _, hu.rows, hn, hc, ?_, hu.g, ?_, hu.lo, hu.mu⟩
  · intro j
    change evalExact (sumListM (0 : ℝ) Prod.snd _) = _
    rw [sumListM_eval]
    simpa [SaddleSystem.colTotal] using (hc j).sum_mul (fun _ => 1)
  · intro i
    change evalExact (sumListM (0 : ℝ) u.initial _) = _
    rw [sumListM_eval, members, ← List.sum_toFinset _ (Fibers.nodup _ _)]
    have he : (Buckets.row (Fibers.rows S.blk) i).toFinset =
        Finset.univ.filter (fun c => S.blk c = i) := by
      ext c
      simp [Fibers.mem]
    rw [he]
    exact Finset.sum_congr rfl fun c _ => hu.initial c

theorem aggregate_order (hd : DisjointRows S) (hu : u.Rep S) (j : Fin S.p) :
    let col := (evalExact (aggregateM u)).columns j
    StrictMono fun k : Fin col.length => (col.get k).1 := by
  have he : (evalExact (aggregateM u)).columns = columns (neighbors S.blk u.weights) := by
    simp only [aggregateM, evalExact_bind, evalExact_ask, evalOp, eval_gather, evalExact_pure,
      hu.blk]
  rw [he]
  exact columns_sorted _ (fun i => (neighbors_rep hd hu.weights i).nodup) j

end BlockFlow.Ipm.Nonlinear.Sparse
