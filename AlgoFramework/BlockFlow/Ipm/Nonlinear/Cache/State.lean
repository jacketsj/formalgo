import BlockFlow.Ipm.Nonlinear.Cache.Formula
import BlockFlow.Spec.EvalGather

/-!
# Cached numerical state for nonlinear block refinement

The maintained scalar arrays are the state actually used by the
method. The scratch accumulator is persistent and zero outside a
block update; only touched entries are populated and cleared.
-/

namespace BlockFlow.Ipm.Nonlinear.Cache

open BlockFlow.Rbcd SaddleSystem BlockFlow.Impl

/-- Price, block and column leaves of the top-level sampler. -/
def priceLeaf {p q : ℕ} (j : Fin p) : Fin (p+q+p) := Fin.castAdd p (Fin.castAdd q j)
def blockLeaf {p q : ℕ} (i : Fin q) : Fin (p+q+p) := Fin.castAdd p (Fin.natAdd p i)
def colLeaf {p q : ℕ} (j : Fin p) : Fin (p+q+p) := Fin.natAdd (p+q) j

structure State (V : Type) (N p q : ℕ) where
  r : Fin N → V
  v : Fin p → V
  b : Fin q → V
  a : Fin p → V
  MTr : Fin p → V
  colB : Fin p → V
  P : Fin p → V
  norm : V
  scratch : Fin p → V
  tree : SumTreeState V (p+q+p)

/-- The invariant at trial tick boundaries, before any local arithmetic. -/
structure State.Rep (S : SaddleSystem) (st : State ℝ S.N S.p S.q)
    (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) : Prop where
  r_eq : st.r = r
  v_eq : st.v = v
  b_eq : st.b = S.bCoef r
  a_eq : st.a = S.aCoef v
  MTr_eq : st.MTr = S.MT r
  colB_eq : st.colB = Cache.colB S r
  P_eq : st.P = S.priceRate r v
  norm_eq : st.norm = (∑ c, |r c|)+∑ j, |v j|
  scratch_zero : st.scratch = 0
  leaf_eq : st.tree.weights = S.leafWeight r v
  tree_inv : STTreeInv (S.p+S.q+S.p) st.tree.weights st.tree.tree

-- Sketch: Leaf indices are the literal embeddings of the three families.
theorem leaf_price (S : SaddleSystem) (r v) (j : Fin S.p) :
    S.leafWeight r v (priceLeaf j) = S.priceRate r v j := by
  simp [priceLeaf, leafWeight]

-- Sketch: Only the block's b_i and its fixed F(0) norm enter its leaf.
theorem leaf_block (S : SaddleSystem) (r v) (i : Fin S.q) :
    S.leafWeight r v (blockLeaf i) = 200*(S.bCoef r i + ∑ c with S.blk c = i, |S.F 0 c|) := by
  simp [blockLeaf, leafWeight]

-- Sketch: The column leaf is the cached a_j times fixed column mass.
theorem leaf_col (S : SaddleSystem) (r v) (j : Fin S.p) :
    S.leafWeight r v (colLeaf j) = 200*S.aCoef v j*S.colTotal j := by
  simp [colLeaf, leafWeight]

/-- Use the three independent pointwise leaf invariants in local updates. -/
def LeavesRep (S : SaddleSystem) (st : State ℝ S.N S.p S.q) : Prop :=
  (∀ j, st.tree.weights (priceLeaf j) = st.P j) ∧
  (∀ i, st.tree.weights (blockLeaf i) = 200*(st.b i + ∑ c with S.blk c = i, |S.F 0 c|)) ∧
  (∀ j, st.tree.weights (colLeaf j) = 200*st.a j*S.colTotal j)

-- Sketch: Extract each of the three families from the original invariant.
theorem State.Rep.leaves {S : SaddleSystem} {st : State ℝ S.N S.p S.q} {r v}
    (h : st.Rep S r v) : LeavesRep S st := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [h.leaf_eq, leaf_price, h.P_eq]
  · intro i
    rw [h.leaf_eq, leaf_block, h.b_eq]
  · intro j
    rw [h.leaf_eq, leaf_col, h.a_eq]

-- Sketch: The three leaf embeddings exhaust the index type, so
-- pointwise agreement on each family gives the complete leaf array.
theorem leaves_eq {S : SaddleSystem} {st : State ℝ S.N S.p S.q} {r v}
    (h : LeavesRep S st) (hP : st.P = S.priceRate r v)
    (hb : st.b = S.bCoef r) (ha : st.a = S.aCoef v) :
    st.tree.weights = S.leafWeight r v := by
  funext l
  refine Fin.addCases (motive := fun l => st.tree.weights l = S.leafWeight r v l) ?_ ?_ l
  · intro t
    refine Fin.addCases (motive := fun t => st.tree.weights (Fin.castAdd S.p t) =
      S.leafWeight r v (Fin.castAdd S.p t)) ?_ ?_ t
    · intro j
      change st.tree.weights (priceLeaf j) = S.leafWeight r v (priceLeaf j)
      rw [h.1 j, leaf_price, hP]
    · intro i
      change st.tree.weights (blockLeaf i) = S.leafWeight r v (blockLeaf i)
      rw [h.2.1 i, leaf_block, hb]
  · intro j
    change st.tree.weights (colLeaf j) = S.leafWeight r v (colLeaf j)
    rw [h.2.2 j, leaf_col, ha]

end BlockFlow.Ipm.Nonlinear.Cache
