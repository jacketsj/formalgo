import BlockFlow.Applications.Power.Arithmetic.Binary

/-! # Shared power and scalar derivative evaluation

For positive exponent the computation of x^(p-1) is shared
between the power and its derivative. The zero exponent returns
the constant and a zero derivative directly.
-/
namespace BlockFlow.Applications.Power.Arithmetic

open Engine BlockFlow.Spec

variable {V : Type}

def valueGradM (p : ℕ) (x : V) : Method (OpRet V) (V × V) := do
  let one ← Method.ask (R := OpRet V) (.const 1)
  if p = 0 then
    let zero ← Method.ask (R := OpRet V) (.const 0)
    pure (one,zero)
  else
    let prev ← powM one x (p-1)
    let val ← Method.ask (R := OpRet V) (.mul prev x)
    let coeff ← Method.ask (R := OpRet V) (.const (p : ℚ))
    let grad ← Method.ask (R := OpRet V) (.mul coeff prev)
    pure (val,grad)

theorem valueGradM_exact (p : ℕ) (x : ℝ) :
    evalExact (valueGradM p x) = (x ^ p,(p : ℝ) * x^(p-1)) := by
  by_cases hp : p = 0
  · subst p
    simp only [valueGradM,if_true,evalExact_bind,evalExact_ask,evalOp,evalExact_pure,
      Rat.cast_one,Rat.cast_zero,Nat.cast_zero,pow_zero,zero_mul]
  · simp only [valueGradM,evalExact_bind,evalExact_ask,evalOp,Rat.cast_one,
      if_neg hp,powM_exact,Rat.cast_natCast,evalExact_pure]
    rw [← pow_succ,show p-1+1=p by omega]

theorem valueGradM_deriv (p : ℕ) (x : ℝ) :
    (evalExact (valueGradM p x)).2 = deriv (fun t : ℝ => t^p) x := by
  rw [valueGradM_exact,deriv_pow_field]

-- Sketch: Four calls besides the shared half-power recurrence
-- suffice in the nonzero case. The zero case uses only two.
theorem valueGradM_work (p : ℕ) (x : V) (hCost : ℕ) :
    (valueGradM p x).Within (opFee hCost) (2*bits p+4) := by
  have ho : (Method.ask (R := OpRet V) (.const 1)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hz : (Method.ask (R := OpRet V) (.const 0)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hc : (Method.ask (R := OpRet V) (.const (p : ℚ))).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  have hm (a b : V) : (Method.ask (R := OpRet V) (.mul a b)).Within (opFee hCost) 1 :=
    Method.within_ask _ _
  unfold valueGradM
  have htail (one : V) : (if p = 0 then do
      let zero ← Method.ask (R := OpRet V) (.const 0)
      pure (one,zero)
    else do
      let prev ← powM one x (p-1)
      let val ← Method.ask (R := OpRet V) (.mul prev x)
      let coeff ← Method.ask (R := OpRet V) (.const (p : ℚ))
      let grad ← Method.ask (R := OpRet V) (.mul coeff prev)
      pure (val,grad)).Within (opFee hCost) (2*bits p+3) := by
    split
    · exact (hz.bind (m := 0) fun zero => Method.within_pure (one,zero) _).mono (by omega)
    · have hrun : (do
          let prev ← powM one x (p-1)
          let val ← Method.ask (R := OpRet V) (.mul prev x)
          let coeff ← Method.ask (R := OpRet V) (.const (p : ℚ))
          let grad ← Method.ask (R := OpRet V) (.mul coeff prev)
          pure (val,grad)).Within (opFee hCost) (2*bits (p-1) + (1+(1+(1+0)))) :=
        (powM_work one x (p-1) hCost).bind fun prev => (hm prev x).bind fun val =>
          hc.bind fun coeff => (hm coeff prev).bind (m := 0) fun _ => Method.within_pure _ _
      have hbits := bits_mono (Nat.sub_le p 1)
      exact hrun.mono (by omega)
  exact (ho.bind htail).mono (by omega)

end BlockFlow.Applications.Power.Arithmetic
