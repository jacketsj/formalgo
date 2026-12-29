import BlockFlow.Ipm.Nonlinear.Parameters.RawSettings

/-! # Construct the represented refinement input

The two dimensions are natural count calculations. Their scalar
casts use two actual literal requests. The error budget and
other numeric fields are already represented scalars.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Ipm.Driver BlockFlow.Ipm.Loop BlockFlow.Ipm.Nonlinear.Raw
variable {V : Type}

def refineInputM (m J count : Nat) (gamma curvature epsilon quality : V) :
    Method (OpRet V) (RefineInput V) := do
  let edges : V ← Method.ask (R:=OpRet V) (.const (m:ℚ))
  let dim : V ← Method.ask (R:=OpRet V) (.const ((m+m+(J+(count+J)):Nat):ℚ))
  pure ⟨edges,gamma,curvature,epsilon,quality,dim⟩

theorem refineInputM_eval {I : BlockInstance} (d : Problem I) (s : IpmState I) (q : ℝ) (cs : Cuts I) :
    evalExact (refineInputM I.m I.J cs.length (point d s).Γ d.L d.ε q)=rawInput d s q cs := by
  unfold refineInputM rawInput refineDimension
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_natCast,evalExact_pure,BlockInstance.Coord,
    Fintype.card_sum,Fintype.card_fin,Nat.cast_add]
  congr 1
  push_cast
  ring

theorem refineInputM_within (m J count : Nat) (gamma curvature epsilon quality : V) (hCost : Nat) :
    (refineInputM m J count gamma curvature epsilon quality).Within (opFee hCost) 2 :=
  (Method.within_ask (R:=OpRet V) (.const (m:ℚ)) (opFee hCost)).bind (m:=1) fun _=>
    (Method.within_ask (R:=OpRet V) (.const ((m+m+(J+(count+J)):Nat):ℚ)) (opFee hCost)).bind
      (m:=0) fun _=>Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Parameters
