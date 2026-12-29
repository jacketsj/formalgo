import BlockFlow.Spec.Eval
import Engine.Allowance

/-! # Bounded integer ceiling using scalar comparisons

The search finds the least natural candidate passing a monotone
comparison. It uses a closed interval of dyadic length and halves
that length at each decision. A comparison at the public upper
endpoint first rejects insufficient funding. The result is exact
also at integer thresholds and at zero.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec
variable {V : Type}

/-- Search a closed interval [lo,lo+2^fuel]. -/
def ceilingSearchM (test : Nat→Method (OpRet V) Bool) : Nat→Nat→Method (OpRet V) Nat
  | 0, lo => do
    if ← test lo then pure lo else pure (lo+1)
  | fuel+1, lo => do
    let mid := lo+2^fuel
    if ← test mid then ceilingSearchM test fuel lo
    else ceilingSearchM test fuel mid

/-- Check the public upper endpoint before searching. -/
def ceilingM (test : Nat→Method (OpRet V) Bool) (fuel : Nat) : Method (OpRet V) (Option Nat) := do
  if ← test (2^fuel) then
    let k ← ceilingSearchM test fuel 0
    pure (some k)
  else pure none

-- Sketch: A threshold in the current interval is in the left
-- closed half when the middle comparison succeeds and the right
-- half otherwise. The unit interval has only two possible answers.
theorem ceilingSearchM_eval (test : Nat→Method (OpRet ℝ) Bool) (t : Nat)
    (ht : ∀ j, evalExact (test j)=decide (t ≤ j))
    (fuel lo : Nat) (hl : lo ≤ t) (hu : t ≤ lo+2^fuel) :
    evalExact (ceilingSearchM test fuel lo)=t := by
  induction fuel generalizing lo with
  | zero =>
    rw [ceilingSearchM]
    simp only [evalExact_bind,ht]
    by_cases h : t ≤ lo <;> simp [h] <;> omega
  | succ fuel ih =>
    rw [ceilingSearchM]
    simp only [evalExact_bind,ht]
    by_cases h : t ≤ lo+2^fuel
    · simp only [h,decide_true,ite_true]
      exact ih lo hl h
    · simp only [h,decide_false,Bool.false_eq_true,ite_false]
      apply ih (lo+2^fuel) (by omega)
      rw [pow_succ] at hu
      omega

theorem ceilingM_eval (test : Nat→Method (OpRet ℝ) Bool) (t : Nat)
    (ht : ∀ j, evalExact (test j)=decide (t ≤ j)) (fuel : Nat) :
    evalExact (ceilingM test fuel)=if t ≤ 2^fuel then some t else none := by
  unfold ceilingM
  simp only [evalExact_bind,ht]
  by_cases h : t ≤ 2^fuel
  · simp only [h,decide_true,ite_true,if_pos h,← bind_pure_comp,evalExact_bind,
      ceilingSearchM_eval test t ht fuel 0 (Nat.zero_le _) (by simpa using h),evalExact_pure]
  · simp [h]

-- Sketch: One comparison at each level, including the base
-- interval. The charge is independent of the returned comparisons.
theorem ceilingSearchM_within (test : Nat→Method (OpRet V) Bool) (fuel lo hCost C : Nat)
    (ht : ∀ j,(test j).Within (opFee hCost) C) :
    (ceilingSearchM test fuel lo).Within (opFee hCost) ((fuel+1)*C) := by
  induction fuel generalizing lo with
  | zero =>
    rw [ceilingSearchM]
    exact ((ht lo).bind (m:=0) fun ok=>by cases ok <;> exact Method.within_pure _ _).mono (by simp)
  | succ fuel ih =>
    rw [ceilingSearchM]
    refine ((ht (lo+2^fuel)).bind (m:=(fuel+1)*C) (fun ok=>?_)).mono ?_
    · cases ok
      · exact ih _
      · exact ih _
    · simp only [Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      omega

theorem ceilingM_within (test : Nat→Method (OpRet V) Bool) (fuel hCost C : Nat)
    (ht : ∀ j,(test j).Within (opFee hCost) C) :
    (ceilingM test fuel).Within (opFee hCost) ((fuel+2)*C) := by
  unfold ceilingM
  refine ((ht (2^fuel)).bind (m:=(fuel+1)*C) (fun ok=>?_)).mono ?_
  · cases ok
    · exact Method.within_pure _ _
    · exact (ceilingSearchM_within test fuel 0 hCost C ht).bind (m:=0) fun _=>Method.within_pure _ _
  · simp only [show fuel+2=fuel+1+1 by omega,Nat.add_mul,one_mul]
    omega

/-- The exact natural ceiling of an opaque scalar only requires
comparisons with represented natural candidates. -/
def ceilTestM (x : V) (j : Nat) : Method (OpRet V) Bool := do
  let k : V ← Method.ask (R:=OpRet V) (.const (j:ℚ))
  Method.ask (R:=OpRet V) (.le x k)

def natCeilM (x : V) (fuel : Nat) : Method (OpRet V) (Option Nat) :=
  ceilingM (ceilTestM x) fuel

theorem natCeilM_eval (x : ℝ) (fuel : Nat) :
    evalExact (natCeilM x fuel)=if ⌈x⌉₊ ≤ 2^fuel then some ⌈x⌉₊ else none := by
  apply ceilingM_eval
  intro j
  unfold ceilTestM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_natCast]
  change decide (x ≤ ((j:ℚ):ℝ)) = decide (⌈x⌉₊ ≤ j)
  rw [Rat.cast_natCast]
  by_cases h : x ≤ (j:ℝ)
  · have h' := Nat.ceil_le.mpr h
    simp [h,h',evalOp]
  · have h' := mt Nat.ceil_le.mp h
    simp [h,h',evalOp]

theorem natCeilM_within (x : V) (fuel hCost : Nat) :
    (natCeilM x fuel).Within (opFee hCost) (2*(fuel+2)) := by
  unfold natCeilM
  refine (ceilingM_within (ceilTestM x) fuel hCost 2 (fun j=>?_)).mono (by omega)
  unfold ceilTestM
  exact (Method.within_ask (R:=OpRet V) (.const (j:ℚ)) (opFee hCost)).bind fun k=>
    Method.within_ask (R:=OpRet V) (.le x k) (opFee hCost)

end BlockFlow.Ipm.Nonlinear.Parameters
