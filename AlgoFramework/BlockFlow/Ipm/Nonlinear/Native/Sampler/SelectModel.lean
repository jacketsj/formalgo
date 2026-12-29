import BlockFlow.Ipm.Nonlinear.Native.Sampler.SelectColumn

/-!
# Two-level selection with the original compact column model

The physical top result uses the original combined axis numbering.
Its initial price/block prefix returns immediately. The remaining
leaves select the corresponding compact column, using the second
word and translating its compact key back to a block axis.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
open Engine BlockFlow.Impl BlockFlow.Spec BlockFlow.Ipm.Nonlinear.Cache
open BlockFlow.Rbcd SaddleSystem

/-- Combine the top pick with the original second-level model. -/
noncomputable def model {p q D : Nat} (cols : Fin p → ColumnTree ℝ q)
    (totals : Fin p → ℝ) (x : Fin D) (pick : Option (Fin (p+q+p))) :
    Option (Fin (p+q)) :=
  match pick with
  | none => none
  | some l =>
    if h : l.val<p+q then some ⟨l.val,h⟩ else
      let j : Fin p := ⟨l.val-(p+q),by have := l.isLt; omega⟩
      colPick p (cols j) (totals j) x

-- Sketch: Expand the original compact column method. The total
-- guard and exact threshold lead to the same represented leaf
-- draw, then both inherit the identical key translation.
theorem colPick_eval {p q D : Nat} (c : ColumnTree ℝ q) (T : ℝ) (x : Fin D)
    (hi : STTreeInv c.len c.tree.weights c.tree.tree) (hw : ∀ k, 0 ≤ c.tree.weights k) :
    (evalExact (columnDrawM c T x)).map (Fin.natAdd p)=colPick p c T x := by
  simp only [columnDrawM,evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,colPick]
  by_cases hT : 0<T
  · have hn : decide (T≤0)=false := decide_eq_false hT.not_ge
    simp only [hn,Bool.false_eq_true,if_false,if_pos hT,evalExact_bind,thresholdM_eval,
      drawM_eval c.tree _ hi hw,evalExact_pure,Option.map_map]
    rfl
  · have hn : decide (T≤0)=true := decide_eq_true (le_of_not_gt hT)
    simp [hn,hT,evalExact_pure]

-- Sketch: The original top draw selects either its direct
-- price/block axis or its unique compressed column. Splitting
-- at the two concatenated finite index ranges gives exactly the
-- physical dispatch numbering.
theorem model_eval {N p q D : Nat} (d : Data ℝ N p q)
    (cols : Fin p → ColumnTree ℝ q) (st : BlockFlow.Ipm.Nonlinear.Cache.State ℝ N p q)
    (B : ℝ) (x : Fin D × Fin D)
    (hi : STTreeInv (p+q+p) st.tree.weights st.tree.tree)
    (hw : ∀ k, 0 ≤ st.tree.weights k)
    (hc : ∀ j, STTreeInv (cols j).len (cols j).tree.weights (cols j).tree.tree)
    (hcw : ∀ j k, 0 ≤ (cols j).tree.weights k) :
    evalExact (selectM d cols st B x)=
      model cols d.colTotal x.2 (drawSpec st.tree.weights (((x.1.val:ℝ)+1)*B/D)) := by
  simp only [selectM,evalExact_bind,thresholdM_eval,drawM_eval st.tree _ hi hw]
  cases he : drawSpec st.tree.weights (((x.1.val:ℝ)+1)*B/D) with
  | none => rfl
  | some l =>
    induction l using Fin.addCases with
    | left a =>
      induction a using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left,evalExact_pure,model]
        have hj : (Fin.castAdd p (Fin.castAdd q j)).val<p+q := by
          exact (Fin.castAdd q j).isLt
        simp only [dif_pos hj]
        rfl
      | right k =>
        simp only [Fin.addCases_left,Fin.addCases_right,evalExact_pure,model]
        have hk : (Fin.castAdd p (Fin.natAdd p k)).val<p+q := by
          exact (Fin.natAdd p k).isLt
        simp only [dif_pos hk]
        rfl
    | right j =>
      simp only [Fin.addCases_right,evalExact_bind,evalExact_pure,evalExact_map,model]
      have hj : ¬(Fin.natAdd (p+q) j).val<p+q := by simp
      have hindex : (⟨(Fin.natAdd (p+q) j).val-(p+q),by
        have := j.isLt; simp [Fin.val_natAdd]⟩ : Fin p)=j := by
        apply Fin.ext
        simp
      rw [dif_neg hj,hindex]
      exact colPick_eval (cols j) (d.colTotal j) x.2 (hc j) (hcw j)

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
