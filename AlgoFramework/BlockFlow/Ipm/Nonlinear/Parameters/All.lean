import BlockFlow.Spec.Eval
import Engine.Allowance

/-! # Charged conjunction over finite input records

The test visits each entry at most once and can stop on the first
false comparison. Its allowance is the number of entries times
a uniform cost of the actual entry method.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec
variable {V A : Type}

def allM (test : A→Method (OpRet V) Bool) : List A→Method (OpRet V) Bool
  | [] => pure true
  | a::as => do
    if ← test a then allM test as else pure false

-- Sketch: A successful conjunction requires both the head
-- comparison and the remaining conjunction to succeed.
theorem allM_eval (test : A→Method (OpRet ℝ) Bool) (xs : List A) :
    evalExact (allM test xs)=true ↔ ∀ a∈xs,evalExact (test a)=true := by
  induction xs with
  | nil => simp [allM]
  | cons a as ih =>
    rw [allM,evalExact_bind]
    by_cases h : evalExact (test a)=true
    · simp [h,ih,List.forall_mem_cons]
    · simp [h,List.forall_mem_cons]

-- Sketch: One test per visited entry and a recursive call only
-- after a true reply; use the full list as a worst-case allowance.
theorem allM_within (test : A→Method (OpRet V) Bool) (xs : List A) (hCost C : Nat)
    (ht : ∀ a,(test a).Within (opFee hCost) C) :
    (allM test xs).Within (opFee hCost) (xs.length*C) := by
  induction xs with
  | nil => exact Method.within_pure _ _
  | cons a as ih =>
    rw [allM]
    refine ((ht a).bind (m:=as.length*C) fun ok=>?_).mono ?_
    · cases ok
      · exact Method.within_pure _ _
      · exact ih
    · simp [Nat.add_mul]
      omega

end BlockFlow.Ipm.Nonlinear.Parameters
