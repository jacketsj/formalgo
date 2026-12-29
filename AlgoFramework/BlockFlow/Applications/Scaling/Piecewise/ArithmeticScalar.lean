import BlockFlow.Applications.Scaling.Piecewise.Calculus
import BlockFlow.Applications.Power.Arithmetic.ValueGrad

/-! # Exact tangent clipping as a scalar service

Below one, power and slope use repeated squaring. Above one,
four scalar requests evaluate the line and its constant slope.
The branch selection adds two requests.
-/
namespace BlockFlow.Applications.Scaling.Piecewise.Arithmetic

open Engine BlockFlow.Spec
open BlockFlow.Applications.Power.Arithmetic

variable {V : Type}

def topValueGradM (p : ℕ) (one x : V) : Method (OpRet V) (V × V) := do
  let pv ← Method.ask (R := OpRet V) (.const (p : ℚ))
  let d ← Method.ask (R := OpRet V) (.sub x one)
  let lin ← Method.ask (R := OpRet V) (.mul pv d)
  let val ← Method.ask (R := OpRet V) (.add one lin)
  pure (val,pv)

def clipValueGradM (p : ℕ) (x : V) : Method (OpRet V) (V × V) := do
  let one ← Method.ask (R := OpRet V) (.const 1)
  let low : Bool ← Method.ask (R := OpRet V) (.le x one)
  if low then valueGradM p x else topValueGradM p one x

theorem topValueGradM_exact (p : ℕ) (x : ℝ) :
    evalExact (topValueGradM p 1 x) = (1 + (p : ℝ) * (x - 1), (p : ℝ)) := by
  simp only [topValueGradM, evalExact_bind, evalExact_ask, evalOp, evalExact_pure,
    Rat.cast_natCast]

theorem clipValueGradM_exact (p : ℕ) (x : ℝ) :
    evalExact (clipValueGradM p x) = (clipped p x, slope p x) := by
  by_cases hx : x ≤ 1
  · simp only [clipValueGradM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_one,
      hx, decide_true, if_true, valueGradM_exact, clipped, slope, SmoothClip.splice]
  · simp only [clipValueGradM, evalExact_bind, evalExact_ask, evalOp, Rat.cast_one,
      hx, decide_false, Bool.false_eq_true, if_false, topValueGradM_exact, clipped, slope,
      SmoothClip.splice]

-- Sketch: All four upper-branch requests have unit scalar fee.
theorem topValueGradM_work (p : ℕ) (one x : V) (hCost : ℕ) :
    (topValueGradM p one x).Within (opFee hCost) 4 := by
  have hc (z : ℚ) : (Method.ask (R := OpRet V) (.const z)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hm (z w : V) : (Method.ask (R := OpRet V) (.mul z w)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hs (z w : V) : (Method.ask (R := OpRet V) (.sub z w)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have ha (z w : V) : (Method.ask (R := OpRet V) (.add z w)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  exact (hc _).bind fun pv => (hs x one).bind fun d => (hm pv d).bind fun lin =>
    (ha one lin).bind (m := 0) fun val => Method.within_pure (val,pv) _

theorem clipValueGradM_work (p : ℕ) (x : V) (hCost : ℕ) :
    (clipValueGradM p x).Within (opFee hCost) (2 * bits p + 6) := by
  have h1 : (Method.ask (R := OpRet V) (.const 1)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hl (one : V) : (Method.ask (R := OpRet V) (.le x one)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have htail (one : V) (low : Bool) :
      (if low then valueGradM p x else topValueGradM p one x).Within
        (opFee hCost) (2 * bits p + 4) := by
    split
    · exact (valueGradM_work p x hCost).mono (by omega)
    · exact (topValueGradM_work p one x hCost).mono (by omega)
  have hrun : (clipValueGradM p x).Within (opFee hCost) (1 + (1 + (2 * bits p + 4))) :=
    h1.bind fun one => (hl one).bind (htail one)
  exact hrun.mono (by omega)

end BlockFlow.Applications.Scaling.Piecewise.Arithmetic
