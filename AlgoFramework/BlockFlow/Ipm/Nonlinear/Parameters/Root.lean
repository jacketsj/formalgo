import BlockFlow.Ipm.Nonlinear.Parameters.Dyadic
import BlockFlow.Applications.Power.Arithmetic.Binary
import Engine.AllowancePost

/-! # Scalar implementation of the dyadic root enclosure

Compute the required exponent by comparisons and doubling.
Repeated squaring evaluates its selected scalar power. The
small-argument branch first inverts the argument and finally
inverts the resulting upper power with a factor two.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Applications.Power.Arithmetic
variable {V : Type}

/-- Build a represented scalar power of two with repeated squaring. -/
def powerTwoM (e : Nat) : Method (OpRet V) V := do
  let one : V ← Method.ask (R:=OpRet V) (.const 1)
  let two : V ← Method.ask (R:=OpRet V) (.const 2)
  powM one two e

theorem powerTwoM_eval (e : Nat) :
    evalExact (powerTwoM (V:=ℝ) e)=(2:ℝ)^e := by
  unfold powerTwoM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_one,Rat.cast_ofNat,powM_exact]

theorem powerTwoM_within (e hCost : Nat) :
    (powerTwoM (V:=V) e).Within (opFee hCost) (2+2*bits e) := by
  unfold powerTwoM
  exact ((Method.within_ask (R:=OpRet V) (.const 1) (opFee hCost)).bind fun one=>
    (Method.within_ask (R:=OpRet V) (.const 2) (opFee hCost)).bind fun two=>powM_work one two e hCost).mono (by simp [opFee];omega)

def sqrtLargeM (x : V) (fuel : Nat) : Method (OpRet V) (Option V) := do
  match ← scaleM x fuel with
  | none => pure none
  | some (j,_) => do
    let b ← powerTwoM (V:=V) ((j+1)/2)
    pure (some b)

theorem sqrtLargeM_eval (x : ℝ) (fuel : Nat) :
    evalExact (sqrtLargeM x fuel)=if scaleBits x ≤ fuel then some (sqrtLarge x) else none := by
  unfold sqrtLargeM
  rw [evalExact_bind,scaleM_eval]
  by_cases h : scaleBits x ≤ fuel
  · simp only [if_pos h, ← bind_pure_comp,evalExact_bind,evalExact_pure,powerTwoM_eval,sqrtLarge]
  · simp [h]

-- Sketch: The actual returned exponent cannot exceed the
-- doubling fuel, even with arbitrary scalar-service replies.
theorem sqrtLargeM_within (x : V) (fuel hCost : Nat) :
    (sqrtLargeM x fuel).Within (opFee hCost) (2*fuel+4+2*bits fuel) := by
  unfold sqrtLargeM
  refine ((scaleM_within x fuel hCost).bind_ensures (scaleM_bound x fuel)
    (m:=2+2*bits fuel) ?_).mono (by omega)
  intro out h
  cases out with
  | none => exact Method.within_pure _ _
  | some z =>
    have hj := h z rfl
    have hv : bits ((z.1+1)/2) ≤ bits fuel := bits_mono (by omega)
    exact ((powerTwoM_within (V:=V) ((z.1+1)/2) hCost).bind
      (m:=0) (fun _=>Method.within_pure _ _)).mono (by omega)

def sqrtUpperM (x : V) (fuel : Nat) : Method (OpRet V) (Option V) := do
  let one : V ← Method.ask (R:=OpRet V) (.const 1)
  let large : Bool ← Method.ask (R:=OpRet V) (.le one x)
  if large then sqrtLargeM x fuel
  else
    let inv : V ← Method.ask (R:=OpRet V) (.div one x)
    match ← sqrtLargeM inv fuel with
    | none => pure none
    | some z => do
      let two : V ← Method.ask (R:=OpRet V) (.const 2)
      let b : V ← Method.ask (R:=OpRet V) (.div two z)
      pure (some b)

theorem sqrtUpperM_eval (x : ℝ) (fuel : Nat)
    (hx : max x x⁻¹ ≤ (2:ℝ)^fuel) :
    evalExact (sqrtUpperM x fuel)=some (sqrtUpper x) := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp hx
  have hl := (scaleBits_le_iff x fuel).mpr h1
  have hs := (scaleBits_le_iff x⁻¹ fuel).mpr h2
  unfold sqrtUpperM sqrtUpper
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_one,one_div]
  by_cases h : 1 ≤ x <;>
    simp [h,sqrtLargeM_eval,hl,hs,evalOp]

-- Sketch: Account for both branching paths using the larger
-- reciprocal-branch price, including its three extra requests.
theorem sqrtUpperM_within (x : V) (fuel hCost : Nat) :
    (sqrtUpperM x fuel).Within (opFee hCost) (2*fuel+9+2*bits fuel) := by
  unfold sqrtUpperM
  refine ((Method.within_ask (R:=OpRet V) (.const 1) (opFee hCost)).bind
    (m:=1+(1+(2*fuel+4+2*bits fuel+2))) ?_).mono (by simp only [opFee];omega)
  intro one
  refine (Method.within_ask (R:=OpRet V) (.le one x) (opFee hCost)).bind ?_
  intro large
  cases large
  · refine (Method.within_ask (R:=OpRet V) (.div one x) (opFee hCost)).bind ?_
    intro inv
    refine (sqrtLargeM_within inv fuel hCost).bind ?_
    intro out
    cases out with
    | none => exact Method.within_pure _ _
    | some z =>
      exact (Method.within_ask (R:=OpRet V) (.const 2) (opFee hCost)).bind
        (fun two=>(Method.within_ask (R:=OpRet V) (.div two z) (opFee hCost)).bind
          (m:=0) (fun _=>Method.within_pure _ _))
  · exact (sqrtLargeM_within x fuel hCost).mono (by omega)

end BlockFlow.Ipm.Nonlinear.Parameters
