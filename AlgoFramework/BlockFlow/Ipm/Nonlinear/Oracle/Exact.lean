import BlockFlow.Ipm.Nonlinear.Oracle.Arithmetic

/-! Exact real observation of the grouped arithmetic. Its cost
callback is invoked at a positive moved local vector, even when
the submitted search coordinate lies outside the barrier domain. -/
namespace BlockFlow.Ipm.Nonlinear.Oracle
open Engine BlockFlow.Spec

variable {k : Nat}

noncomputable def movedValues (d : Data ℝ k) (r : Vec ℝ k) : Vec ℝ k :=
  fun j=>d.base j*(if 0  <  1+d.h*r j then 1+d.h*r j else 1)

theorem movedCellM_eval (h base r : ℝ) : evalExact (movedCellM 0 1 h base r)=
    base*(if 0  <  1+h*r then 1+h*r else 1) := by
  unfold movedCellM
  simp only [evalExact_bind,evalExact_ask,evalOp,evalExact_pure]
  by_cases hpos : 0  <  1+h*r
  · simp [hpos,not_le.mpr hpos]
    rfl
  · simp [hpos,le_of_not_gt hpos]

theorem movedM_eval (d : Data ℝ k) (r : Vec ℝ k) :
    evalExact (movedM 0 1 d r)=movedValues d r := by
  rw [movedM,eval_gather]
  funext j
  exact movedCellM_eval d.h (d.base j) (r j)

theorem movedValues_pos (d : Data ℝ k) (r : Vec ℝ k) (h : ∀ j,0 < d.base j) :
    ∀ j,0 < movedValues d r j := by
  intro j
  unfold movedValues
  apply mul_pos (h j)
  split
  · assumption
  · norm_num

theorem residualCellM_eval (d : Data ℝ k) (den : ℝ) (z g : Vec ℝ k) (j : Fin k) :
    evalExact (residualCellM d den z g j)=
      d.base j/den*(d.tau*g j+d.linear j-d.mult j/z j-d.price j) := by
  unfold residualCellM
  simp only [evalExact_bind,evalExact_ask,evalOp]
  rfl

noncomputable def blockValue (d : Data ℝ k) (cost : Vec ℝ k→Vec ℝ k) (r : Vec ℝ k) : Vec ℝ k :=
  let z := movedValues d r
  let g := if d.loads then cost z else fun _=>0
  fun j=>d.base j/(d.alpha*d.h)*(d.tau*g j+d.linear j-d.mult j/z j-d.price j)

-- Sketch: The moved gather and residual gather evaluate their
-- component formulas. The cost callback is observed at exactly
-- the intermediate moved vector, without a whole-system scan.
theorem blockM_eval (d : Data ℝ k) (cost : CostCall ℝ k) (r : Vec ℝ k) :
    evalExact (blockM d cost r)=blockValue d (fun z=>evalExact (cost z)) r := by
  unfold blockM blockValue
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero,Rat.cast_one,movedM_eval]
  unfold residualM
  rw [eval_gather]
  funext j
  rw [residualCellM_eval]
  cases h : d.loads <;> rfl

end BlockFlow.Ipm.Nonlinear.Oracle
