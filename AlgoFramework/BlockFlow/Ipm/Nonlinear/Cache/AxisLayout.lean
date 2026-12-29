import BlockFlow.Ipm.Nonlinear.Cache.AxisService

/-!
# Layout from represented member indices

A precomputed member index already used by the local block oracle
also supplies both directions of the dense axis layout. The two
padding coordinates occupy indices zero and one.
-/
namespace BlockFlow.Ipm.Nonlinear.Cache
open BlockFlow.Rbcd BlockSolver BlockSolver.Arithmetic

/-- Explicit enumeration of the two extra axes. -/
def boolAxis : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x.val = 1)
  left_inv b := by cases b <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Reuse a represented fiber index from the block F provider. The
casts are proof-only; the index arithmetic is a fixed offset. -/
def layoutFromIndex {S : SaddleSystem} {i : Fin S.q} {k : ℕ}
    (index : Fiber S i ≃ Fin k) : Layout S i :=
  (Equiv.sumCongr boolAxis index).trans (finSumFinEquiv.trans (finCongr (by
    have h := OracleWork.layout_dim index
    omega)))

-- Sketch: Original member axes are offset by the two padding cells.
theorem layoutFromIndex_member {S : SaddleSystem} {i : Fin S.q} {k : ℕ}
    (index : Fiber S i ≃ Fin k) (c : Fiber S i) :
    (layoutFromIndex index (.inr c)).val = 2+(index c).val := by
  simp [layoutFromIndex,finSumFinEquiv_apply_right]

/-- An implementation may supply a local index from two actual
arrays, one of global keys in member order and the other of the
corresponding ranks. These inverse equations are its only proof data. -/
def indexFromArrays {S : SaddleSystem} {i : Fin S.q} {k : ℕ}
    (keys : Vector (Fin S.N) k) (rank : Fin S.N → ℕ)
    (hmember : ∀ j, S.blk (keys.get j) = i)
    (hrank : ∀ c : Fiber S i, rank c.val < k)
    (hread : ∀ c : Fiber S i, keys.get ⟨rank c.val,hrank c⟩ = c.val)
    (hback : ∀ j, rank (keys.get j) = j.val) : Fiber S i ≃ Fin k where
  toFun c := ⟨rank c.val,hrank c⟩
  invFun j := ⟨keys.get j,hmember j⟩
  left_inv c := Subtype.ext (hread c)
  right_inv j := Fin.ext (hback j)

end BlockFlow.Ipm.Nonlinear.Cache
