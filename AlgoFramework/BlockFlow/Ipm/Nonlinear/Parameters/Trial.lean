import BlockFlow.Ipm.Nonlinear.Parameters.Field
import BlockFlow.Ipm.Nonlinear.Parameters.Dyadic
import BlockFlow.Ipm.Nonlinear.Parameters.Ceiling
import BlockFlow.Ipm.Nonlinear.Refine.Plan

/-! # Charged stopping and sampling parameters

A saddle trial needs an ordinary ceiling for the batch size
and two ceiling logarithms for the contraction count and its
sampling alphabet. All are bounded searches over actual scalar
comparisons. The gap and local error use fixed field formulas.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Nonlinear.Refine
variable {V : Type}

structure TrialInput (V : Type) where
  U : V
  row : V
  width : V
  Y : V
  radius : V
  lip : V
  eta : V
  mu : V
  prices : Nat
  blocks : Nat
  columns : Nat

structure TrialOutput (V : Type) where
  gap : V
  error : V
  bits : Nat
  K : Nat

def TrialOutput.model (u : TrialOutput ℝ) : Plan := ⟨u.gap,u.error,u.bits,u.K⟩

noncomputable def trialGap (d : TrialInput ℝ) := accuracy d.Y d.radius d.eta d.lip d.row
noncomputable def trialCount (d : TrialInput ℝ) := steps d.U (d.row*d.width) d.mu (trialGap d)
noncomputable def trialSource (d : TrialInput ℝ) : TrialOutput ℝ :=
  ⟨trialGap d,localError (trialGap d) (trialCount d) (SaddleSystem.lam d.Y d.row),
    drawBits d.U (trialGap d) d.prices d.blocks d.columns (trialCount d),trialCount d⟩

def gapExpr (d : TrialInput V) : Expr V :=
  let w := min (Expr.val d.radius) (Expr.val d.eta/(2+Expr.val d.lip+Expr.val d.row))
  min 1 (w.sq/(2*(1+Expr.val d.Y)))

def batchExpr (d : TrialInput V) : Expr V :=
  200*(800+300*(Expr.val d.row*Expr.val d.width))*Expr.val d.U/Expr.val d.mu

def halfExpr (U gap : V) : Expr V := Expr.val U/(Expr.val gap/32)

def localErrorExpr (d : TrialInput V) (gap : V) (K : Nat) : Expr V :=
  (Expr.val gap/(64*(Expr.lit (K:ℚ)+1))) /
    (1+4*Expr.val d.Y*(1+(1+Expr.val d.Y)*Expr.val d.row))

def drawExpr (d : TrialInput V) (gap : V) (K : Nat) : Expr V :=
  (4*(Expr.lit (d.columns:ℚ)+2)*(Expr.lit (d.prices:ℚ)+Expr.lit (d.blocks:ℚ))*(2048*Expr.val d.U).sq) /
    (Expr.val gap/(64*(Expr.lit (K:ℚ)+1)))

theorem gapExpr_model (d : TrialInput ℝ) : (gapExpr d).model=trialGap d := by
  simp [gapExpr,trialGap,accuracy,distance]
  norm_num [Expr.model,OfNat.ofNat]

theorem batchExpr_model (d : TrialInput ℝ) : (batchExpr d).model=rate d.U (d.row*d.width)/d.mu := by
  simp [batchExpr,rate]
  norm_num [Expr.model,OfNat.ofNat]

theorem halfExpr_model (U gap : ℝ) : (halfExpr U gap).model=U/(gap/32) := by
  simp [halfExpr]
  norm_num [Expr.model,OfNat.ofNat]

theorem localErrorExpr_model (d : TrialInput ℝ) (gap : ℝ) (K : Nat) :
    (localErrorExpr d gap K).model=localError gap K (SaddleSystem.lam d.Y d.row) := by
  simp [localErrorExpr,localError,allowance,SaddleSystem.lam]
  norm_num [Expr.model,OfNat.ofNat]

theorem drawExpr_model (d : TrialInput ℝ) (gap : ℝ) (K : Nat) :
    (drawExpr d gap K).model=numerator d.U d.prices d.blocks d.columns/allowance gap K := by
  simp [drawExpr,numerator,allowance]
  norm_num [Expr.model,OfNat.ofNat]

/-- Compute a bounded trial plan, rejecting any insufficient scalar
search cap before returning counts. -/
def trialM (d : TrialInput V) (fuel : Nat) : Method (OpRet V) (Option (TrialOutput V)) := do
  let gap ← (gapExpr d).run
  let ratio ← (batchExpr d).run
  match ← natCeilM ratio fuel with
  | none => pure none
  | some batch =>
    let ratio ← (halfExpr d.U gap).run
    match ← scaleM ratio fuel with
    | none => pure none
    | some (halvings,_) =>
      let K := batch*halvings
      let e ← (localErrorExpr d gap K).run
      let x ← (drawExpr d gap K).run
      match ← scaleM x fuel with
      | none => pure none
      | some (bits,_) => pure (some ⟨gap,e,bits,K⟩)

/-- All three count searches have a public exponent cap. -/
def TrialFunded (d : TrialInput ℝ) (fuel : Nat) : Prop :=
  rate d.U (d.row*d.width)/d.mu ≤ (2:ℝ)^fuel ∧
    d.U/(trialGap d/32) ≤ (2:ℝ)^fuel ∧
    drawBits d.U (trialGap d) d.prices d.blocks d.columns (trialCount d) ≤ fuel

-- Sketch: Observe the scalar expressions and apply exact search
-- evaluation at the three funded targets. Their returned counts
-- are definitionally the existing stopping and draw formulas.
theorem trialM_eval (d : TrialInput ℝ) (fuel : Nat) (hf : TrialFunded d fuel) :
    evalExact (trialM d fuel)=some (trialSource d) := by
  have hc : ⌈rate d.U (d.row*d.width)/d.mu⌉₊ ≤ 2^fuel := by
    apply Nat.ceil_le.mpr
    exact_mod_cast hf.1
  have hh := (scaleBits_le_iff _ fuel).mpr hf.2.1
  unfold trialM
  simp only [evalExact_bind,Expr.run_eval,gapExpr_model,batchExpr_model,natCeilM_eval,if_pos hc,
    halfExpr_model,scaleM_eval,if_pos hh,localErrorExpr_model,drawExpr_model]
  have hk : ⌈rate d.U (d.row*d.width)/d.mu⌉₊ * scaleBits (d.U/(trialGap d/32))=trialCount d := rfl
  rw [hk]
  have hd := hf.2.2
  unfold drawBits at hd
  rw [if_pos hd]
  rfl

/-- Every fixed formula is constant size. Three searches consume
at most six scalar requests per unit of the common logarithmic fuel. -/
def trialFee (fuel : Nat) : Nat := 6*fuel+200

theorem trialM_within (d : TrialInput V) (fuel hCost : Nat) :
    (trialM d fuel).Within (opFee hCost) (trialFee fuel) := by
  unfold trialM trialFee
  refine (((Expr.run_within (gapExpr d) hCost).mono
      (show (gapExpr d).fee ≤ 20 by exact of_decide_eq_true rfl)).bind
    (m:=10+(2*(fuel+2)+(3+(2*fuel+2+(25+(30+(2*fuel+2))))))) ?_).mono (by omega)
  intro gap
  refine ((Expr.run_within (batchExpr d) hCost).mono
    (show (batchExpr d).fee ≤ 10 by exact of_decide_eq_true rfl)).bind ?_
  intro ratio
  refine (natCeilM_within ratio fuel hCost).bind ?_
  intro batch
  cases batch with
  | none => exact Method.within_pure _ _
  | some b =>
    refine ((Expr.run_within (halfExpr d.U gap) hCost).mono
      (show (halfExpr d.U gap).fee ≤ 3 by exact of_decide_eq_true rfl)).bind ?_
    intro x
    refine (scaleM_within x fuel hCost).bind ?_
    intro hs
    cases hs with
    | none => exact Method.within_pure _ _
    | some halves =>
      refine ((Expr.run_within (localErrorExpr d gap (b*halves.1)) hCost).mono
        (show (localErrorExpr d gap (b*halves.1)).fee ≤ 25 by exact of_decide_eq_true rfl)).bind ?_
      intro e
      refine ((Expr.run_within (drawExpr d gap (b*halves.1)) hCost).mono
        (show (drawExpr d gap (b*halves.1)).fee ≤ 30 by exact of_decide_eq_true rfl)).bind ?_
      intro z
      exact (scaleM_within z fuel hCost).bind (m:=0) (fun _=>by split <;> exact Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Parameters
