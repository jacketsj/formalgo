import BlockFlow.Ipm.Nonlinear.Parameters.DyadicMath
import BlockFlow.Spec.Eval
import Engine.Allowance

/-! # Charged dyadic search on an opaque real

A bounded doubling search implements the existing ceiling base-two logarithm.
The caller supplies a fuel cap; insufficient fuel produces an explicit failure.
Each unsuccessful comparison doubles the represented scalar and increments a
natural counter. No conversion of an opaque scalar to an integer is needed.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Gen

variable {V : Type}

/-- Test successive powers of two, retaining both the exponent and scalar. -/
def scaleScanM (x : V) (fuel j : Nat) (b : V) : Method (OpRet V) (Option (Nat × V)) := do
  let ok : Bool ← Method.ask (R:=OpRet V) (.le x b)
  if ok then
    pure (some (j,b))
  else
    match fuel with
    | 0 => pure none
    | f+1 =>
      let c : V ← Method.ask (R:=OpRet V) (.add b b)
      scaleScanM x f (j+1) c
termination_by fuel

/-- Start the search at the scalar one. -/
def scaleM (x : V) (fuel : Nat) : Method (OpRet V) (Option (Nat × V)) := do
  let one : V ← Method.ask (R:=OpRet V) (.const 1)
  scaleScanM x fuel 0 one

-- Sketch: The mathematical exponent is reached precisely when
-- the comparison first succeeds. Otherwise increment the exponent;
-- a fuel exhaustion occurs exactly when that exponent is beyond the cap.
theorem scaleScanM_eval (x : ℝ) (fuel j : Nat) (hj : j ≤ scaleBits x) :
    evalExact (scaleScanM x fuel j ((2:ℝ)^j)) =
      if scaleBits x ≤ j+fuel then some (scaleBits x,dyadicScale x) else none := by
  induction fuel generalizing j with
  | zero =>
    rw [scaleScanM]
    simp only [evalExact_bind,evalExact_ask,evalOp,Nat.add_zero]
    by_cases h : scaleBits x ≤ j
    · have hx := (scaleBits_le_iff x j).mp h
      simp only [hx,h,decide_true,ite_true,evalExact_pure]
      rw [show j=scaleBits x by omega]
      rfl
    · have hx := mt (scaleBits_le_iff x j).mpr h
      simp [h,hx]
  | succ fuel ih =>
    rw [scaleScanM]
    simp only [evalExact_bind,evalExact_ask,evalOp]
    by_cases h : scaleBits x ≤ j
    · have hf : scaleBits x ≤ j+(fuel+1) := by omega
      have hx := (scaleBits_le_iff x j).mp h
      simp only [hx,decide_true,ite_true,evalExact_pure,if_pos hf]
      rw [show j=scaleBits x by omega]
      rfl
    · have hx := mt (scaleBits_le_iff x j).mpr h
      simp only [hx,decide_false,Bool.false_eq_true,ite_false,evalExact_bind,evalExact_ask,evalOp]
      rw [show (2:ℝ)^j+(2:ℝ)^j=(2:ℝ)^(j+1) by rw [pow_succ]; ring]
      rw [ih (j+1) (by omega)]
      rw [show j+1+fuel=j+(fuel+1) by omega]

theorem scaleM_eval (x : ℝ) (fuel : Nat) :
    evalExact (scaleM x fuel) =
      if scaleBits x ≤ fuel then some (scaleBits x,dyadicScale x) else none := by
  unfold scaleM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_one]
  simpa using scaleScanM_eval x fuel 0 (Nat.zero_le _)

-- Sketch: Each iteration performs one comparison and at most
-- one addition. Bound every branch including arbitrary replies.
theorem scaleScanM_within (x : V) (fuel j : Nat) (b : V) (hCost : Nat) :
    (scaleScanM x fuel j b).Within (opFee hCost) (2*fuel+1) := by
  induction fuel generalizing j b with
  | zero =>
    rw [scaleScanM]
    refine ((Method.within_ask (R:=OpRet V) (.le x b) (opFee hCost)).bind
      (m:=0) ?_).mono (by simp [opFee])
    intro ok
    cases ok <;> exact Method.within_pure _ _
  | succ fuel ih =>
    rw [scaleScanM]
    refine ((Method.within_ask (R:=OpRet V) (.le x b) (opFee hCost)).bind
      (m:=1+(2*fuel+1)) ?_).mono (by simp only [opFee]; omega)
    intro ok
    cases ok
    · exact (Method.within_ask (R:=OpRet V) (.add b b) (opFee hCost)).bind fun c=>ih (j+1) c
    · exact Method.within_pure _ _

theorem scaleM_within (x : V) (fuel hCost : Nat) :
    (scaleM x fuel).Within (opFee hCost) (2*fuel+2) := by
  unfold scaleM
  refine ((Method.within_ask (R:=OpRet V) (.const 1) (opFee hCost)).bind
    (fun one=>scaleScanM_within x fuel 0 one hCost)).mono ?_
  simp only [opFee]
  omega

-- Sketch: Only a successful comparison can return an exponent.
-- Each recursive branch has one less fuel and one larger exponent.
theorem scaleScanM_bound (x : V) (fuel j : Nat) (b : V) :
    (scaleScanM x fuel j b).Ensures (fun out=>∀ z,out=some z → z.1 ≤ j+fuel) := by
  induction fuel generalizing j b with
  | zero =>
    rw [scaleScanM]
    simp only [Method.ensures_bind,Method.ensures_ask]
    intro ok
    cases ok <;> simp [Method.Ensures]
  | succ fuel ih =>
    rw [scaleScanM]
    simp only [Method.ensures_bind,Method.ensures_ask]
    intro ok
    cases ok
    · simp only [Bool.false_eq_true,ite_false,Method.ensures_bind,Method.ensures_ask]
      intro c
      exact (ih (j+1) c).weaken fun _ h z hz=>by have := h z hz; omega
    · simp [Method.Ensures]

theorem scaleM_bound (x : V) (fuel : Nat) :
    (scaleM x fuel).Ensures (fun out=>∀ z,out=some z → z.1 ≤ fuel) := by
  unfold scaleM
  simp only [Method.ensures_bind,Method.ensures_ask]
  intro one
  simpa using scaleScanM_bound x fuel 0 one

end BlockFlow.Ipm.Nonlinear.Parameters
