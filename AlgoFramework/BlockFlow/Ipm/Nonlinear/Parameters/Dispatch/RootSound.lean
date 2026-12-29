import BlockFlow.Ipm.Nonlinear.Parameters.Refine

/-! # Soundness of successful bounded parameter searches

A failed search cannot produce a parameter, and a successful one
returns exactly the corresponding mathematical choice. This is
independent of any overall funding condition. -/
namespace BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm.Nonlinear.Parameters

-- Sketch: The large and reciprocal branches each contain one
-- ceiling dyadic search. If it returns an exponent, that exponent
-- exactly determines the mathematical enclosure.
theorem sqrtUpperM_sound (x : ℝ) (fuel : Nat) (z : ℝ)
    (hz : evalExact (sqrtUpperM x fuel)=some z) : z=sqrtUpper x := by
  unfold sqrtUpperM at hz
  unfold sqrtUpper
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_one,one_div] at hz
  by_cases h : 1 ≤ x
  · simp only [h,decide_true,ite_true,sqrtLargeM_eval] at hz
    rw [if_pos h]
    by_cases hf : scaleBits x ≤ fuel
    · simpa [hf] using hz.symm
    · simp [hf] at hz
  · rw [if_neg h]
    simp only [h,decide_false,Bool.false_eq_true,ite_false,evalExact_bind,
      evalExact_ask,evalOp,Rat.cast_one,one_div,sqrtLargeM_eval] at hz
    by_cases hf : scaleBits x⁻¹ ≤ fuel
    · simp [hf,evalOp] at hz
      exact hz.symm
    · simp [hf,evalOp] at hz

-- Sketch: A returned record requires both root searches and the
-- conditioning logarithm to have succeeded. Substitute those
-- exact values in the remaining fixed formulas.
theorem refineParametersM_sound (d : RefineInput ℝ) (fuel : Nat) (p : RefineOutput ℝ)
    (hp : evalExact (refineParametersM d fuel)=some p) : p=sourceRefine d := by
  unfold refineParametersM at hp
  rw [evalExact_bind,Expr.run_eval] at hp
  simp only [ratioExpr,Expr.model_div,Expr.model_val,evalExact_bind] at hp
  cases h : evalExact (sqrtUpperM (d.gamma/d.m) fuel) with
  | none => simp [h] at hp
  | some v =>
    have hv := sqrtUpperM_sound _ _ _ h
    subst v
    simp only [h,evalExact_bind,Expr.run_eval,invEpsilonExpr_model] at hp
    cases hi : evalExact (sqrtUpperM d.epsilon⁻¹ fuel) with
    | none => simp [hi] at hp
    | some r =>
      have hr := sqrtUpperM_sound _ _ _ hi
      subst r
      simp only [hi,evalExact_bind,Expr.run_eval,alphaExpr_model,logExpr_model,scaleM_eval] at hp
      by_cases hf : scaleBits (1+1300*d.m+d.dimension) ≤ fuel
      · simp only [if_pos hf,evalExact_bind,evalExact_ask,evalOp,Rat.cast_natCast,Expr.run_eval,
          muExpr_model,toleranceExpr_model,evalExact_pure,Option.some.injEq] at hp
        exact hp.symm
      · simp [hf] at hp

end BlockFlow.Ipm.Nonlinear.Parameters.Dispatch
