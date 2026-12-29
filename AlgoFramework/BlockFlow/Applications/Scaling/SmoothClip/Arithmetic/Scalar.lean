import BlockFlow.Applications.Scaling.SmoothClip.Calculus
import BlockFlow.Applications.Power.Arithmetic.ValueGrad

/-! # Quadratic clipped value and slope service

The lower branch uses the shared repeated-squaring power and
derivative. The upper branch reuses the first-degree contribution
of the quadratic term for its derivative. Both branches use only
opaque scalar-service operations.
-/
namespace BlockFlow.Applications.Scaling.SmoothClip.Arithmetic

open Engine BlockFlow.Spec
open BlockFlow.Applications.Power.Arithmetic

variable {V : Type}

def topValueGradM (p : ℕ) (one x : V) : Method (OpRet V) (V × V) := do
  let pv ← Method.ask (R := OpRet V) (.const (p : ℚ))
  let c ← Method.ask (R := OpRet V) (.const ((p : ℚ)*((p-1 : ℕ) : ℚ)/2))
  let d ← Method.ask (R := OpRet V) (.sub x one)
  let lin ← Method.ask (R := OpRet V) (.mul pv d)
  let qlin ← Method.ask (R := OpRet V) (.mul c d)
  let quad ← Method.ask (R := OpRet V) (.mul qlin d)
  let v ← Method.ask (R := OpRet V) (.add one lin)
  let val ← Method.ask (R := OpRet V) (.add v quad)
  let g ← Method.ask (R := OpRet V) (.add pv qlin)
  let grad ← Method.ask (R := OpRet V) (.add g qlin)
  pure (val,grad)

def clipValueGradM (p : ℕ) (x : V) : Method (OpRet V) (V × V) := do
  let one ← Method.ask (R := OpRet V) (.const 1)
  let low : Bool ← Method.ask (R := OpRet V) (.le x one)
  if low then valueGradM p x else topValueGradM p one x

-- Sketch: The quadratic term is c*d², and its derivative is
-- twice c*d. The same c*d is used in both computed results.
theorem topValueGradM_exact (p : ℕ) (x : ℝ) :
    evalExact (topValueGradM p 1 x) = (top p x,(p : ℝ)+coef p*(x-1)) := by
  simp only [topValueGradM,evalExact_bind,evalExact_ask,evalOp,evalExact_pure,
    Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,top,coef]
  congr 1 <;> ring

theorem clipValueGradM_exact (p : ℕ) (x : ℝ) :
    evalExact (clipValueGradM p x) = (clip p x,first p x) := by
  by_cases hx : x ≤ 1
  · simp only [clipValueGradM,evalExact_bind,evalExact_ask,evalOp,Rat.cast_one,
      hx,decide_true,if_true,valueGradM_exact,clip,first,splice]
  · simp only [clipValueGradM,evalExact_bind,evalExact_ask,evalOp,Rat.cast_one,
      hx,decide_false,Bool.false_eq_true,if_false,topValueGradM_exact,clip,first,splice]

theorem topValueGradM_work (p : ℕ) (one x : V) (hCost : ℕ) :
    (topValueGradM p one x).Within (opFee hCost) 10 := by
  have hc (z : ℚ) : (Method.ask (R := OpRet V) (.const z)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hm (z w : V) : (Method.ask (R := OpRet V) (.mul z w)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hs (z w : V) : (Method.ask (R := OpRet V) (.sub z w)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have ha (z w : V) : (Method.ask (R := OpRet V) (.add z w)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  exact (hc _).bind fun pv => (hc _).bind fun c => (hs x one).bind fun d =>
    (hm pv d).bind fun lin => (hm c d).bind fun qlin => (hm qlin d).bind fun quad =>
    (ha one lin).bind fun v => (ha v quad).bind fun val => (ha pv qlin).bind fun g =>
    (ha g qlin).bind (m := 0) fun grad => Method.within_pure (val,grad) _

theorem clipValueGradM_work (p : ℕ) (x : V) (hCost : ℕ) :
    (clipValueGradM p x).Within (opFee hCost) (2*bits p+12) := by
  have h1 : (Method.ask (R := OpRet V) (.const 1)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hl (one : V) : (Method.ask (R := OpRet V) (.le x one)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have htail (one : V) (low : Bool) :
      (if low then valueGradM p x else topValueGradM p one x).Within
        (opFee hCost) (2*bits p+10) := by
    split
    · exact (valueGradM_work p x hCost).mono (by omega)
    · exact (topValueGradM_work p one x hCost).mono (by omega)
  have hrun : (clipValueGradM p x).Within (opFee hCost) (1+(1+(2*bits p+10))) :=
    h1.bind fun one => (hl one).bind (htail one)
  exact hrun.mono (by omega)

end BlockFlow.Applications.Scaling.SmoothClip.Arithmetic
