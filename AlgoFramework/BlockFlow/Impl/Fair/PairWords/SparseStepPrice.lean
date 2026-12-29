import BlockFlow.Impl.Fair.StepTime
import BlockFlow.Impl.Fair.CorrectionWords.Price
import BlockFlow.Impl.Fair.PairWords.SparseArithmetic

/-! Apply the abstract sparse inequalities to the actual outer
and correction step meters. The correction's extended row data
adds at most one incidence per original vertex or edge. -/
namespace BlockFlow.Impl.Fair

open Engine BlockFlow.Spec BlockFlow.Gen WeightLoop
open PairWords.SparseArithmetic

namespace StepWords.Data
variable {n m L : Nat} (p : Data n m L)

theorem sparse_step_le {b : Nat} (hW : p.W≤b) (hk : p.k≤b)
    (hj : (n*(L+2)+(L+1)).log2≤b) :
    p.stepCap≤10000*(b+1)^2*span n m L p.rows.vertexSize p.rows.edgeSize := by
  let Z := span n m L p.rows.vertexSize p.rows.edgeSize
  have hreb : p.rebuild≤300*(b+1)*Z :=
    BlockFlow.Impl.Fair.PairWords.SparseArithmetic.rebuild_le n m L p.rows.vertexSize p.rows.edgeSize _ b hj
  have hv : p.volume≤3*Z := BlockFlow.Impl.Fair.PairWords.SparseArithmetic.volume_le _ _ _ _ _
  have he : m+p.rows.edgeSize≤Z := by unfold Z span; omega
  have hr : p.routeCap≤5500*(b+1)^2*Z := route_le hreb hv he hW hk
  unfold stepCap fixedPrice preparation copies advancePrice
  exact outer_step_le n m L p.rows.vertexSize p.rows.edgeSize p.W p.routeCap b hW hr

end StepWords.Data

namespace CorrectionWords.Data
variable {n m L : Nat} (p : Data n m L)

theorem sparse_step_le {b : Nat} (hW : p.W≤b) (hk : p.k≤b)
    (hj : (n*(L+2)+(L+1)).log2≤b)
    (hg : gridWidth p.D (m*(2*2^p.B))≤b) :
    p.stepCap≤10000*(b+1)^2*span n m L p.rows.vertexSize p.rows.edgeSize := by
  let Z := span n m L p.rows.vertexSize p.rows.edgeSize
  let a := p.rows.extend p.G (mask n)
  have hv := extend_vertexSize p.G p.rows (mask n)
  have he := extend_edgeSize p.G p.rows (mask n)
  change a.vertexSize≤n+p.rows.vertexSize at hv
  change a.edgeSize ≤ m+p.rows.edgeSize at he
  have ht : Buckets.size a.members≤a.vertexSize := Buckets.size_transpose_le _
  have hreb : DynamicRoute.rebuild p.G p.rows (mask n)≤300*(b+1)*Z := by
    have h := BlockFlow.Impl.Fair.PairWords.SparseArithmetic.rebuild_le n m L p.rows.vertexSize p.rows.edgeSize _ b hj
    unfold DynamicRoute.rebuild
    dsimp only
    refine le_trans ?_ h
    gcongr
  have hvol : p.volume≤3*Z := by
    change m+n+(L+1)+Buckets.size a.members+a.vertexSize+1≤_
    have h := BlockFlow.Impl.Fair.PairWords.SparseArithmetic.volume_le n m L p.rows.vertexSize p.rows.edgeSize
    omega
  have hE : a.edgeSize≤Z := by unfold Z span; omega
  have hr : p.routeCap≤5500*(b+1)^2*Z := route_le hreb hvol hE hW hk
  unfold stepCap prepareCap updateCap copies unitFee
  exact correction_step_le n m L p.rows.vertexSize p.rows.edgeSize p.W
    (gridWidth p.D (m*(2*2^p.B))) p.routeCap b hW hg hr

end CorrectionWords.Data
end BlockFlow.Impl.Fair
