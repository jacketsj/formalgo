import BlockFlow.Impl.Fair.HierarchyFees
import BlockFlow.Gen.ForestRoute.Discovery.Forest
import BlockFlow.Approx.PackedGraph.Queries

/-!
# Near-linear resource bounds on the actual packed fair call

The packed rows have the proved vertex and edge overlap
bounds, the actual graph dimensions are smaller than the
original hierarchy envelope, and sorting uses opaque
comparisons. Specialize the concrete callback fees and
the structural forest/row traversal bounds to those sizes.
-/

namespace BlockFlow.Impl.Fair

open Engine Engine.Library BlockFlow.Spec BlockFlow.Gen.BinaryRounding BlockFlow.Gen.CutCoords
open BlockFlow.Approx.Level Finset

variable {n m L : ℕ}

/-- The complete actual hierarchy pair fits its concrete scalar fee. -/
-- Sketch: Substitute the public counts into the already proved
-- provider-specific allowance.
theorem hierarchyPairM_within {V : Type} [Inhabited V] (x : Euler.Input n m)
    (d : RowData n m L) (B r : ℕ) (c : Fin m → V) (s t : Fin n)
    (ε q : V) (hCost : ℕ) :
    (hierarchyPairM x d B r c s t ε q).Within (opFee hCost)
      (hierarchyPairFee B r n m L d.vertexSize d.edgeSize) :=
  pairFromCountsM_within x d (publicCounts B r) c s t ε q hCost

/-- Full scalar-operation allowance on a local auxiliary graph.
Use the original error/size envelope even for much smaller parents. -/
def sparsePairFee (B r n m : ℕ) : ℕ :=
  64 * (n + m + 1) * (fairCallsBound B r + 2 * logCount B + 1) +
    (fairCallsBound B r + 2 * logCount B + fairResponsesBound B r) *
      (64 * logCount B * (n + m + 1))

/-- The actual method has the stated near-linear scalar fee on
any sparse row representation satisfying the packed overlap bound,
including arbitrary scalar replies. -/
-- Sketch: Row and edge incidence volume are bounded by overlap,
-- and local vertex/edge logarithms fit the common envelope.
theorem hierarchyPairM_sparse_within {V : Type} [Inhabited V] {k l : ℕ}
    (x : Euler.Input (k + 3) (l + (k + (k + k))))
    (d : RowData (k + 3) (l + (k + (k + k))) L) (B r : ℕ)
    (hk : k ≤ B) (hl : l ≤ B)
    {cuts : List (Finset (Fin (k + 3)))} {levels : ℕ}
    (hlevels : levels ≤ levelCountBound B) (hoverlap : Overlap cuts (levels + 1))
    (hne : ∀ C ∈ cuts, C.Nonempty) (hL : cuts.length = L)
    (hd : d.Rep (storedGraph x) cuts hL)
    (c : Fin (l + (k + (k + k))) → V) (s t : Fin (k + 3))
    (ε q : V) (hCost : ℕ) :
    (hierarchyPairM x d B r c s t ε q).Within (opFee hCost)
      (sparsePairFee B r (k + 3) (l + (k + (k + k)))) := by
  let n := k + 3
  let m := l + (k + (k + k))
  let J := logCount B
  have hJ : 1 ≤ J := logCount_pos B
  have hR : levels + 1 ≤ 5 * J := by unfold levelCountBound at hlevels; omega
  have hr := hoverlap.length_le hne
  rw [hL] at hr
  change L ≤ (levels + 1) * n at hr
  have hr' := hr.trans (Nat.mul_le_mul_right n hR)
  have hv := (hd.vertexSize_le hoverlap).trans (Nat.mul_le_mul_right n hR)
  have he := (hd.edgeSize_le hoverlap).trans (Nat.mul_le_mul_right m
    (show 2 * (levels + 1) ≤ 10 * J by omega))
  have hlogN : Nat.clog 2 n ≤ 2 * J := auxVertexLog_le B n (by unfold n; omega)
  have hlogM : Nat.clog 2 m ≤ 2 * J := correctionDepth_le B hk hl
  have hfee := hierarchyPairFee_linear B r n m L d.vertexSize d.edgeSize
    hlogN hlogM hr' hv he
  have hbase := pairOverhead_linear n m (fairCallsBound B r)
  have hbase' := hbase.trans (Nat.mul_le_mul_left _
    (show fairCallsBound B r + Nat.clog 2 m + 1 ≤ fairCallsBound B r + 2 * J + 1 by omega))
  exact (hierarchyPairM_within x d B r c s t ε q hCost).mono
    (hfee.trans (Nat.add_le_add_right hbase' _))

/-- The one-time represented row-preparation scan count also
fits the same packed near-linear size factor. -/
-- Sketch: Apply the actual incidence-visit bound, not the
-- number of entries of a dense row matrix.
theorem hierarchyRowSetup_linear {k l : ℕ}
    {G : Digraph (k + 3) (l + (k + (k + k)))}
    {d : RowData (k + 3) (l + (k + (k + k))) L} (B : ℕ)
    {cuts : List (Finset (Fin (k + 3)))} {levels : ℕ}
    (hlevels : levels ≤ levelCountBound B) (hoverlap : Overlap cuts (levels + 1))
    (hne : ∀ C ∈ cuts, C.Nonempty) (hL : cuts.length = L)
    (hd : d.Rep G cuts hL) (inc : BlockFlow.Gen.IncidentPack.Incidence G) :
    d.setupVisits inc ≤ 100 * logCount B * ((k + 3) + (l + (k + (k + k))) + 1) := by
  let n := k + 3
  let m := l + (k + (k + k))
  let J := logCount B
  have hJ : 1 ≤ J := logCount_pos B
  have hR : levels + 1 ≤ 5 * J := by unfold levelCountBound at hlevels; omega
  have hv := Nat.mul_le_mul_right n hR
  have he := Nat.mul_le_mul_right m (show 2 * (levels + 1) ≤ 10 * J by omega)
  have hr := hoverlap.length_le hne
  rw [hL] at hr
  change L ≤ (levels + 1) * n at hr
  have hr' := hr.trans hv
  have hn : n ≤ J * n := by simpa using Nat.mul_le_mul_right n hJ
  have hm : m ≤ J * m := by simpa using Nat.mul_le_mul_right m hJ
  have ha := hd.setupVisits_le hoverlap inc
  change  _ ≤ 100 * J * (n + m + 1)
  change d.setupVisits inc ≤ 8 * (n + m + L) + 8 * ((levels + 1) * n) +
    8 * (2 * (levels + 1) * m) at ha
  rw [show 100 * J * (n + m + 1) = 100 * (J * n) + 100 * (J * m) + 100 * J by ring]
  simp only [Nat.mul_assoc] at hv he ha hr'
  omega

end BlockFlow.Impl.Fair
