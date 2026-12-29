import BlockFlow.Ipm.Nonlinear.Parameters.SquareCeil
import BlockFlow.Ipm.Nonlinear.Parameters.Schedule
import BlockFlow.Ipm.Nonlinear.Tape.TrialRaw

/-! # Public step cap through actual arithmetic

All coefficients of the worst-case step cap are natural
polynomials in the discrete parameters. Their scalar casts and
the represented curvature are multiplied by the scalar service.
The square-root-divided ceiling uses the verified square test.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Nonlinear.Raw BlockFlow.Ipm.Nonlinear.Size
variable {V : Type}

/-- Integer version of the trial constant. -/
def trialConstantNat (j : Nat) :=
  20000*220000*1244*8*(j+115)^4*(30*j+872)

def hierarchyTrialConstantNat (a : Nat) :=
  trialConstantNat (cutDegree a)*113^2*(qualityFactor a+1)

theorem trialConstantNat_cast (j : Nat) :
    (trialConstantNat j:ℝ)=trialConstant j := by
  norm_num [trialConstantNat,trialConstant,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]

theorem hierarchyTrialConstantNat_cast (a : Nat) :
    (hierarchyTrialConstantNat a:ℝ)=hierarchyTrialConstant a := by
  norm_num [hierarchyTrialConstantNat,hierarchyTrialConstant,trialConstantNat_cast]

def stepCapExpr (n m k ell a : Nat) (L : V) : Expr V :=
  Expr.lit (hierarchyTrialConstantNat a:ℚ)*Expr.lit (n+m:ℕ)*
    Expr.lit (k:ℚ)*Expr.val L*Expr.lit ((ell^24:ℕ):ℚ)

theorem stepCapExpr_model (n m k ell a : Nat) (L : ℝ) :
    (stepCapExpr n m k ell a L).model=
      hierarchyTrialConstant a*(n+m:ℝ)*k*L*(ell:ℝ)^24 := by
  simp [stepCapExpr,hierarchyTrialConstantNat_cast,Nat.cast_add,Nat.cast_pow]

def stepCapM (n m k ell a : Nat) (L : V) : Method (OpRet V) V :=
  (stepCapExpr n m k ell a L).run

theorem stepCapM_within (n m k ell a : Nat) (L : V) (hCost : Nat) :
    (stepCapM n m k ell a L).Within (opFee hCost) 8 :=
  (Expr.run_within (stepCapExpr n m k ell a L) hCost).mono (by exact of_decide_eq_true rfl)

theorem stepCapM_raw {I : BlockInstance} (d : Problem I) (a : Nat) :
    evalExact (stepCapM I.n I.m (width I) (scaleBits d.R) a d.L)=stepScale d a := by
  rw [stepCapM,Expr.run_eval,stepCapExpr_model]
  rfl

/-- The actual public ceiling method, parameterized by an explicit
fuel exponent for its monotone integer search. -/
def trialStepsM (n m k ell a fuel : Nat) (L eps : V) : Method (OpRet V) (Option Nat) := do
  let sc ← stepCapM n m k ell a L
  rootCeilM eps sc fuel

theorem trialStepsM_raw {I : BlockInstance} (d : Problem I) (a fuel : Nat) :
    evalExact (trialStepsM I.n I.m (width I) (scaleBits d.R) a fuel d.L d.ε)=
      if Tape.trialSteps d a ≤ 2^fuel then some (Tape.trialSteps d a) else none := by
  unfold trialStepsM
  rw [evalExact_bind,stepCapM_raw,rootCeilM_eval _ _ d.eps_pos (stepScale_nonneg d a)]
  rfl

theorem trialStepsM_within (n m k ell a fuel hCost : Nat) (L eps : V) :
    (trialStepsM n m k ell a fuel L eps).Within (opFee hCost) (8+6*(fuel+2)) :=
  (stepCapM_within n m k ell a L hCost).bind fun sc=>rootCeilM_within eps sc fuel hCost

/-- Compute the tape's declared-block exponent using natural counts. -/
def blockExponentNat (m K : Nat) :=
  if K ≤ m then 1 else Nat.clog 2 K

theorem blockExponent_source (I : BlockInstance) :
    blockExponentNat I.m I.K=Tape.blockExponent I := by
  unfold blockExponentNat Tape.blockExponent scaleBits
  simp

end BlockFlow.Ipm.Nonlinear.Parameters
