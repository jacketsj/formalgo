import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Trace
import Engine.MethodGather

/-! # Compositional query tracking for sparse and indexed passes -/
namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Trace

open Engine Spec

variable {A B : Type} {P : OpQ ℝ → Prop}

@[simp] theorem ask_iff (q : OpQ ℝ) :
    Trace P (Method.ask (R := OpRet ℝ) q) ↔ P q := by
  change P q ∧ True ↔ P q
  simp

@[simp] theorem bind_iff (p : Method (OpRet ℝ) A) (f : A → Method (OpRet ℝ) B) :
    Trace P (p >>= f) ↔ Trace P p ∧ Trace P (f (evalExact p)) := by
  induction p with
  | done a => change Trace P (f a) ↔ True ∧ Trace P (f a); simp
  | call q k ih =>
    change (P q ∧ Trace P (k (evalOp q) >>= f)) ↔
      (P q ∧ Trace P (k (evalOp q))) ∧ Trace P (f (evalExact (k (evalOp q))))
    rw [ih]
    exact and_assoc.symm

theorem foldlM (step : B → A → Method (OpRet ℝ) B) (xs : List A) (s : B)
    (h : ∀ t a, Trace P (step t a)) : Trace P (xs.foldlM step s) := by
  induction xs generalizing s with
  | nil => exact pure _
  | cons a xs ih =>
    rw [List.foldlM_cons]
    exact (h s a).bind (ih _)

theorem gather {n : Nat} [Inhabited A] (f : Fin n → Method (OpRet ℝ) A)
    (h : ∀ i, Trace P (f i)) : Trace P (Method.gather f) := by
  rw [Method.gather_eq]
  exact foldlM _ _ _ (fun t i => (h i).bind (pure _))

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Trace
