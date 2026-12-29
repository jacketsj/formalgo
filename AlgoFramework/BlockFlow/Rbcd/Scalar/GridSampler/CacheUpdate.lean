import BlockFlow.Rbcd.Scalar.GridSampler.Leaves
import Engine.FixedGridUpdates

/-! A supported sparse block write preserves the actual finite column
cache, including its signed dot numerator and nonnegative weight.
The mathematical full column is used only to state the invariant. -/

namespace BlockFlow.Rbcd.ScalarData
open BlockFlow Finset Engine.FixedGrid
variable {S : SaddleSystem}

/-- The finite column list after a single decoded primal-coordinate
write differs in exactly that row. -/
theorem finiteColumnRows_update (S : SaddleSystem) (n : Nat) (r : Fin S.N → Parts)
    (c : Fin S.N) (y : Parts) (j : Fin S.p) :
    finiteColumnRows S n (Function.update r c y) j =
      (finiteColumnRows S n r j).set c.val (truncateReal n (S.M c j),y,y) := by
  apply List.ext_getElem
  · simp [finiteColumnRows]
  · intro i h₁ h₂
    have hi : i < S.N := by simpa [finiteColumnRows] using h₁
    simp only [finiteColumnRows,List.getElem_ofFn,List.getElem_set]
    by_cases he : i = c.val
    · subst i
      simp
    · have hf : (⟨i,hi⟩ : Fin S.N) ≠ c := fun h => he (congrArg Fin.val h)
      simp [he,Ne.symm he,Function.update_of_ne hf]

/-- A correction changes only the two cached contributions for its
primal coordinate. The column cache stays exact over arbitrarily many
such writes, and no quotient rounding is needed. -/
theorem finiteColumnCache_update (S : SaddleSystem) (n : Nat) (r : Fin S.N → Parts)
    (c : Fin S.N) (y : Parts) (j : Fin S.p) :
    Dot.replaceTotals n (finiteColumnCache S n r j)
      (truncateReal n (S.M c j),r c,r c) (truncateReal n (S.M c j),y,y) =
        finiteColumnCache S n (Function.update r c y) j := by
  let rows := finiteColumnRows S n r j
  have hc : c.val < rows.length := by simpa [rows,finiteColumnRows] using c.isLt
  have hcRow : rows[c.val] = (truncateReal n (S.M c j),r c,r c) := by
    simp [rows,finiteColumnRows]
  have he : rows = rows.take c.val ++ rows[c.val] :: rows.drop (c.val+1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  unfold finiteColumnCache
  rw [finiteColumnRows_update]
  change Dot.replaceTotals n (Dot.totals n rows) _ _ = Dot.totals n (rows.set _ _)
  rw [List.set_eq_take_cons_drop _ hc,← hcRow]
  have htot : Dot.totals n rows = Dot.totals n (rows.take c.val ++ rows[c.val] :: rows.drop (c.val+1)) :=
    congrArg (Dot.totals n) he
  rw [htot]
  exact Dot.replaceTotals_eq _ _ _ _ _

end BlockFlow.Rbcd.ScalarData
