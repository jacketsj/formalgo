import BlockFlow.Spec.EvalGather

/-! # Scaling an indexed gradient

An independent gather performs one scalar multiplication per
coordinate and uses the existing shared vector gather implementation.
-/
namespace BlockFlow.Applications.Power.Arithmetic

open Engine BlockFlow.Spec

variable {n : ℕ} {V : Type} [Inhabited V]

def scaleGradM (c : V) (g : Fin n → V) : Method (OpRet V) (Fin n → V) :=
  Method.gather (fun i => Method.ask (R := OpRet V) (.mul c (g i)))

theorem scaleGradM_exact (c : ℝ) (g : Fin n → ℝ) :
    evalExact (scaleGradM c g) = fun i => c*g i := by
  rw [scaleGradM,eval_gather]
  rfl

theorem scaleGradM_work (c : V) (g : Fin n → V) (hCost : ℕ) :
    (scaleGradM c g).Within (opFee hCost) n := by
  unfold scaleGradM
  simpa only [Nat.mul_one] using gather_within
    (hCost := hCost) (b := 1) (fun i =>
      Method.within_ask (R := OpRet V) (.mul c (g i)) (opFee hCost))

end BlockFlow.Applications.Power.Arithmetic
