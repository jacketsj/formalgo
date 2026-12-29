import BlockFlow.Ipm.Nonlinear.Parameters.Ceiling
import BlockFlow.Ipm.Nonlinear.Parameters.Field
import BlockFlow.Ipm.Nonlinear.Raw.Budget

/-! # Square-root-free trial ceiling and step guard

The public worst-case trial length is a ceiling divided by a
positive square root. Comparing its candidate integer after
squaring is exact for nonnegative scale and positive error.
The actual step guard uses the opposite inequality.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec
variable {V : Type}

def stepSquareExpr (eps : V) (j : Nat) : Expr V :=
  (Expr.lit (V:=V) (j:ℚ)).sq*Expr.val eps

def squaredTestM (eps scale : V) (j : Nat) : Method (OpRet V) Bool := do
  let a ← (Expr.val scale).sq.run
  let b ← (stepSquareExpr eps j).run
  Method.ask (R:=OpRet V) (.le a b)

/-- Ceiling of scale divided by the positive root of eps.
The cap uses the same bounded threshold search as an ordinary ceiling. -/
def rootCeilM (eps scale : V) (fuel : Nat) : Method (OpRet V) (Option Nat) :=
  ceilingM (squaredTestM eps scale) fuel

theorem squared_threshold (eps scale : ℝ) (he : 0 < eps) (hs : 0 ≤ scale) (j : Nat) :
    scale^2 ≤ (j:ℝ)^2*eps ↔ ⌈scale/Real.sqrt eps⌉₊ ≤ j := by
  rw [Nat.ceil_le,div_le_iff₀ (Real.sqrt_pos.mpr he),
    ← sq_le_sq₀ hs (by positivity : 0 ≤ (j:ℝ)*Real.sqrt eps),mul_pow,Real.sq_sqrt he.le]

-- Sketch: The two compared scalar expressions are the squares;
-- positive square-root monotonicity gives the exact threshold law.
theorem squaredTestM_eval (eps scale : ℝ) (he : 0 < eps) (hs : 0 ≤ scale) (j : Nat) :
    evalExact (squaredTestM eps scale j)=decide (⌈scale/Real.sqrt eps⌉₊ ≤ j) := by
  unfold squaredTestM stepSquareExpr
  simp only [evalExact_bind]
  change decide (evalExact (Expr.val scale).sq.run ≤ evalExact ((Expr.lit (j:ℚ)).sq*Expr.val eps).run)=_
  rw [Expr.run_eval,Expr.run_eval]
  simp only [Expr.model_sq,Expr.model_mul,Expr.model_val,Expr.model_lit,Rat.cast_natCast]
  by_cases h : scale^2 ≤ (j:ℝ)^2*eps
  · have h' := (squared_threshold eps scale he hs j).mp h
    simp [h,h']
  · have h' := mt (squared_threshold eps scale he hs j).mpr h
    simp [h,h']

theorem rootCeilM_eval (eps scale : ℝ) (he : 0 < eps) (hs : 0 ≤ scale) (fuel : Nat) :
    evalExact (rootCeilM eps scale fuel)=
      if ⌈scale/Real.sqrt eps⌉₊ ≤ 2^fuel then some ⌈scale/Real.sqrt eps⌉₊ else none :=
  ceilingM_eval _ _ (squaredTestM_eval eps scale he hs) _

theorem squaredTestM_within (eps scale : V) (j hCost : Nat) :
    (squaredTestM eps scale j).Within (opFee hCost) 6 := by
  unfold squaredTestM
  exact (Expr.run_within (Expr.val scale).sq hCost).bind (m:=4+1) fun a=>
    (Expr.run_within (stepSquareExpr eps j) hCost).bind (m:=1) fun b=>
      Method.within_ask (R:=OpRet V) (.le a b) (opFee hCost)

theorem rootCeilM_within (eps scale : V) (fuel hCost : Nat) :
    (rootCeilM eps scale fuel).Within (opFee hCost) (6*(fuel+2)) :=
  (ceilingM_within _ _ _ 6 (fun j=>squaredTestM_within eps scale j hCost)).mono (by omega)

/-- Test the actual selected count against the same squared cap. -/
def stepGuardM (eps scale : V) (j : Nat) : Method (OpRet V) Bool := do
  let a ← (Expr.val scale).sq.run
  let b ← (stepSquareExpr eps j).run
  Method.ask (R:=OpRet V) (.le b a)

theorem stepGuardM_eval (eps scale : ℝ) (j : Nat) :
    evalExact (stepGuardM eps scale j)=decide ((j:ℝ)^2*eps ≤ scale^2) := by
  unfold stepGuardM stepSquareExpr
  simp only [evalExact_bind]
  change decide (evalExact ((Expr.lit (j:ℚ)).sq*Expr.val eps).run ≤ evalExact (Expr.val scale).sq.run)=_
  rw [Expr.run_eval,Expr.run_eval]
  simp only [Expr.model_sq,Expr.model_mul,Expr.model_val,Expr.model_lit,Rat.cast_natCast]

theorem stepGuardM_within (eps scale : V) (j hCost : Nat) :
    (stepGuardM eps scale j).Within (opFee hCost) 6 := by
  unfold stepGuardM
  exact (Expr.run_within (Expr.val scale).sq hCost).bind (m:=4+1) fun a=>
    (Expr.run_within (stepSquareExpr eps j) hCost).bind (m:=1) fun b=>
      Method.within_ask (R:=OpRet V) (.le b a) (opFee hCost)

end BlockFlow.Ipm.Nonlinear.Parameters
