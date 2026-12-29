import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Trace

/-! # Transfer a linked exact-service fee to the actual scalar trace

A method linked with the exact real service visits the same queries
as the ordinary exact evaluator. A uniform regularizer-independent
bound for that linked method therefore excludes regularizer calls
on its exact path. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Engine Spec

variable {A : Type}

theorem accounts_eval_link (p : Method (OpRet ℝ) A) (pay : OpQ ℝ → Nat)
    {post : A → Nat → Prop} (h : (p.link exact).Accounts pay post) :
    post (evalExact p) (Trace.bill pay p) := by
  induction p generalizing post with
  | done a => exact h
  | call q k ih =>
    have htail : ((k (evalOp q)).link exact).Accounts pay
        (fun a t => post a (pay q+t)) := by
      cases q <;> exact h ⟨_,rfl⟩
    exact ih (evalOp q) htail

theorem supported_of_link (f : Nat) (p : Method (OpRet ℝ) A) {C : Nat}
    (h : ∀ hCost, (p.link exact).Within (opFee hCost) C) :
    Trace (Supported f) p :=
  Trace.supported_of_field f
    (Trace.field_of_bill (accounts_eval_link p _ (h (C+1))))

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
