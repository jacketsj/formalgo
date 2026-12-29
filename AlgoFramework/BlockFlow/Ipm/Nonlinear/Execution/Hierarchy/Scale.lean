import BlockFlow.Ipm.Nonlinear.Execution.Hierarchy.Replay
import BlockFlow.Applications.Power.Arithmetic.Binary
import BlockFlow.Spec.EvalGather

/-!
# Actual scalar preparation of hierarchy weights

Compute the public dyadic multiplier by the existing binary
power method, and materialize each scaled split weight once.
Only the public integer scale exponent is supplied to the method.
-/
namespace BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Applications.Power.Arithmetic

/-- Scale an actual array of split weights by 2^(25 ell). -/
def scaleM {V : Type} [Inhabited V] {m : ℕ} (ell : ℕ) (w : Fin m → V) :
    Method (OpRet V) (Fin m → V) := do
  let one ← Method.ask (R := OpRet V) (.const 1)
  let two ← Method.ask (R := OpRet V) (.const 2)
  let factor ← powM one two (25*ell)
  Method.gather (fun e => Method.ask (R := OpRet V) (.mul factor (w e)))

-- Sketch: The binary power and indexed multiplication are exact.
theorem scaleM_eval {m : ℕ} (ell : ℕ) (w : Fin m → ℝ) :
    evalExact (scaleM ell w) = fun e => (2:ℝ)^(25*ell)*w e := by
  unfold scaleM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_one,Rat.cast_ofNat,powM_exact,eval_gather]
  funext e
  change evalExact (powM 1 2 (25*ell))*w e = _
  rw [powM_exact]

-- Sketch: Rewrite the power into the public dyadic scale's power.
theorem scaleM_source {m : ℕ} (R : ℝ) (w : Fin m → ℝ) :
    evalExact (scaleM (scaleBits R) w) = dyadicScale R ^ 25 • w := by
  rw [scaleM_eval,dyadicScale_pow]
  rfl

/-- Price the two constants, logarithmic powering and all entries. -/
def scaleFee (ell m : ℕ) := 2+2*bits (25*ell)+m

-- Sketch: Sum the actual power and gather allowances on all replies.
theorem scaleM_within {V : Type} [Inhabited V] {m : ℕ} (ell : ℕ) (w : Fin m → V) (hCost : ℕ) :
    (scaleM ell w).Within (opFee hCost) (scaleFee ell m) := by
  unfold scaleM scaleFee
  refine ((Method.within_ask (R := OpRet V) (.const 1) (opFee hCost)).bind
    (m := 1+2*bits (25*ell)+m) ?_).mono (by simp [opFee] <;> omega)
  intro one
  change V at one
  refine ((Method.within_ask (R := OpRet V) (.const 2) (opFee hCost)).bind
    (m := 2*bits (25*ell)+m) ?_).mono (by simp [opFee] <;> omega)
  intro two
  change V at two
  refine (powM_work (V:=V) one two (25*ell) hCost).bind ?_
  intro factor
  simpa using (gather_within (hCost := hCost) (b := 1)
    fun e : Fin m => Method.within_ask (R := OpRet V) (.mul factor (w e)) (opFee hCost))

end BlockFlow.Ipm.Nonlinear.Execution.Hierarchy
