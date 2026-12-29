import BlockFlow.Impl.Fair.PairWords.RetainedCost
import BlockFlow.Impl.Fair.PairWords.SparseStepPrice

/-! The actual retained fair-pair callback is linear in its local
graph and sparse-row storage for covered scalar counts and widths.
The coefficient includes cap construction, all outer and
correction calls, terminal balance/rescaling, and both copies. -/
namespace BlockFlow.Impl.Fair.PairWords.Packed

open Engine Engine.Library Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open BlockFlow.Impl.Fair WeightLoop SparseArithmetic

variable {n m L : Nat} (p : PairWords.Data n m L)

def fairUnit (b : Nat) := 50000*(b+1)^3

theorem budget_sparse (l v : Nat) {b : Nat}
    (hW : p.W≤b) (hB : p.B≤b) (hl : l≤b) (hv : v≤b) (hN : p.N≤b)
    (hk : p.k≤b) (hK : p.K≤b) (hd : Nat.clog 2 m≤b)
    (hj : (n*(L+2)+(L+1)).log2≤b)
    (hg : gridWidth p.last.common (m*(2*2^p.B))≤b) :
    budget p l v+Retained.copyPrice p+2 ≤
      fairUnit b*span n m L p.rows.vertexSize p.rows.edgeSize := by
  let Z := span n m L p.rows.vertexSize p.rows.edgeSize
  have hZ : 1≤Z := by unfold Z span; omega
  have hs : p.outer.stepCap≤10000*(b+1)^2*Z :=
    p.outer.sparse_step_le hW hk hj
  have hcorr : p.last.corr.stepCap≤10000*(b+1)^2*Z :=
    p.last.corr.sparse_step_le hW hK hj hg
  have hprep : p.last.prepCap≤1000*(b+1)*Z := by
    unfold FinalizeWords.Data.prepCap FinalizeWords.Data.scanCap FinalizeWords.Data.fee
    exact finalize_prepare_le n m L p.rows.vertexSize p.rows.edgeSize p.W b hW
  have hleaf : p.leaf≤300*(b+1)*Z := by
    unfold PairWords.Data.leaf CorrectionWords.Data.unitFee
    exact finalize_leaf_le n m L p.rows.vertexSize p.rows.edgeSize p.W b hW
  have hrescale : FinalizeWords.Rescale.price (2^p.W) m≤1000*(b+1)*Z := by
    have hguard : Guard.work (2^p.W,0,zero,zero)=24*(p.W+1)+71 := by
      have h := BalanceWords.guard_work p.W
      omega
    unfold FinalizeWords.Rescale.price
    rw [FinalizeWords.Data.fee_eq,hguard]
    unfold FinalizeWords.Data.fee
    exact finalize_rescale_le n m L p.rows.vertexSize p.rows.edgeSize p.W b hW
  have hfinal : p.finalCap≤15000*(b+1)^3*Z := final_le hZ hd hprep hcorr hleaf hrescale
  unfold budget PairWords.Data.budget Retained.copyPrice fairUnit
  exact pair_budget_le hW hB hl hv hN hs hfinal

end BlockFlow.Impl.Fair.PairWords.Packed
