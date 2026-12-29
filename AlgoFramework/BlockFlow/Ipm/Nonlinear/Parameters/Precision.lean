import BlockFlow.Ipm.Nonlinear.Parameters.RawSettings

/-! # Charged ellipsoid precision settings

The block response needs the prescribed radius, residual tolerance
and a ceiling dyadic exponent. The retained-ball radius is a fixed
field formula involving the represented local axis count. Computing
the exponent by doubling needs no exact logarithm.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Gen Rbcd Rbcd.BlockSolver Rbcd.Ellipsoid.Solver
open BlockFlow.Ipm.Nonlinear.Refine
variable {V : Type}

structure ResponseScales (V : Type) where
  radius : V
  error : V
  localRadius : V
  lip : V

def rootErrorExpr (U err : V) (k : Nat) : Expr V :=
  Expr.val err/((1+responseExpr (.val U))*max 1 (Expr.lit (k:ℚ)))

theorem rootErrorExpr_model (U err : ℝ) (k : Nat) :
    (rootErrorExpr U err k).model=err/((1+responseBound U)*max 1 (k:ℝ)) := by
  simp [rootErrorExpr,responseExpr,responseBound,Rbcd.Budget.cutoff]
  norm_num [Expr.model,OfNat.ofNat]

def responseScalesM (u : SettingsOutput V) (k : Nat) : Method (OpRet V) (ResponseScales V) := do
  let R ← (responseExpr (.val u.initial)).run
  let ω ← (rootErrorExpr u.initial u.b.error k).run
  pure ⟨R,ω,u.radius,u.lip⟩

theorem responseScalesM_eval (u : SettingsOutput ℝ) (k : Nat) :
    evalExact (responseScalesM u k)=
      ⟨responseBound u.initial,rootError u.initial k u.b.model,u.radius,u.lip⟩ := by
  unfold responseScalesM rootError TrialOutput.model
  simp only [evalExact_bind,Expr.run_eval,rootErrorExpr_model,evalExact_pure]
  simp [responseExpr,responseBound,Rbcd.Budget.cutoff]
  norm_num [Expr.model,OfNat.ofNat]

theorem responseScalesM_within (u : SettingsOutput V) (k hCost : Nat) :
    (responseScalesM u k).Within (opFee hCost) 30 := by
  unfold responseScalesM
  exact ((Expr.run_within (responseExpr (.val u.initial)) hCost).bind
    (m:=20) fun R=>((Expr.run_within (rootErrorExpr u.initial u.b.error k) hCost).mono
      (show (rootErrorExpr u.initial u.b.error k).fee ≤ 20 by exact of_decide_eq_true rfl)).bind
        (m:=0) fun _=>Method.within_pure _ _).mono (by exact of_decide_eq_true rfl)

def slopeExpr (L : V) (n : Nat) : Expr V := Expr.lit (n:ℚ)*(1+Expr.val L)

def retainedExpr (s : ResponseScales V) (K : V) : Expr V :=
  let d := min (min 1 (Expr.val s.localRadius)) (Expr.val s.error/Expr.val K)/2
  min d ((1/(1+Expr.val s.radius))*d/Expr.val K)

def precisionExpr (R r : V) : Expr V := max (Expr.val R) (1/Expr.val r)

theorem slopeExpr_model (L : ℝ) (n : Nat) : (slopeExpr L n).model=(n:ℝ)*(1+L) := by
  simp [slopeExpr]
  norm_num [Expr.model,OfNat.ofNat]

theorem retainedExpr_model (s : ResponseScales ℝ) (K : ℝ) :
    (retainedExpr s K).model=
      monotoneRadius (min 1 s.localRadius) K s.error (1/(1+s.radius)) := by
  simp [retainedExpr,monotoneRadius,Ellipsoid.separationDistance]
  norm_num [Expr.model,OfNat.ofNat]

theorem precisionExpr_model (R r : ℝ) : (precisionExpr R r).model=max R r⁻¹ := by
  simp [precisionExpr]
  norm_num [Expr.model,OfNat.ofNat,one_div]

def precisionM (s : ResponseScales V) (n fuel : Nat) : Method (OpRet V) (Option Nat) := do
  let K ← (slopeExpr s.lip n).run
  let r ← (retainedExpr s K).run
  let x ← (precisionExpr s.radius r).run
  match ← scaleM x fuel with
  | none => pure none
  | some (j,_) => pure (some j)

/-- Mathematical precision at a given local axis count. -/
noncomputable def precisionValue (s : ResponseScales ℝ) (n : Nat) :=
  scaleBits (max s.radius (monotoneRadius (min 1 s.localRadius) ((n:ℝ)*(1+s.lip)) s.error (1/(1+s.radius)))⁻¹)

-- Sketch: All three source expressions match their real
-- observations. The returned count is precisely its ceiling
-- logarithm, or failure if that logarithm exceeds the fuel.
theorem precisionM_eval (s : ResponseScales ℝ) (n fuel : Nat) :
    evalExact (precisionM s n fuel)=
      if precisionValue s n ≤ fuel then some (precisionValue s n) else none := by
  unfold precisionM
  simp only [evalExact_bind,Expr.run_eval,slopeExpr_model,retainedExpr_model,
    precisionExpr_model,scaleM_eval]
  by_cases h : precisionValue s n ≤ fuel
  · have h' := h
    unfold precisionValue at h'
    rw [if_pos h',if_pos h]
    rfl
  · have h' := h
    unfold precisionValue at h'
    rw [if_neg h',if_neg h]
    rfl

theorem precisionM_within (s : ResponseScales V) (n fuel hCost : Nat) :
    (precisionM s n fuel).Within (opFee hCost) (2*fuel+70) := by
  unfold precisionM
  refine (((Expr.run_within (slopeExpr s.lip n) hCost).mono
    (show (slopeExpr s.lip n).fee ≤ 4 by exact of_decide_eq_true rfl)).bind
    (m:=40+(4+(2*fuel+2))) ?_).mono (by omega)
  intro K
  refine ((Expr.run_within (retainedExpr s K) hCost).mono
    (show (retainedExpr s K).fee ≤ 40 by exact of_decide_eq_true rfl)).bind ?_
  intro r
  refine ((Expr.run_within (precisionExpr s.radius r) hCost).mono
    (show (precisionExpr s.radius r).fee ≤ 4 by exact of_decide_eq_true rfl)).bind ?_
  intro x
  exact (scaleM_within x fuel hCost).bind (m:=0) fun _=>by split <;> exact Method.within_pure _ _

theorem precisionValue_bits (S : SaddleSystem) (i : Fin S.q) (R ω ρ L : ℝ) :
    precisionValue ⟨R,ω,ρ,L⟩ (Fintype.card (Axis S i))=bits S i R ω ρ L := rfl

-- Sketch: The common response settings are exactly those used in
-- Raw.Settings.precision; the local axis count is the only
-- block-dependent numerical input.
theorem precisionM_raw (u : SettingsOutput ℝ) (k : Nat) (S : SaddleSystem) (i : Fin S.q) (fuel : Nat) :
    evalExact (do
      let s ← responseScalesM u k
      precisionM s (Fintype.card (Axis S i)) fuel) =
        if u.raw.precision k S i ≤ fuel then some (u.raw.precision k S i) else none := by
  rw [evalExact_bind,responseScalesM_eval,precisionM_eval,precisionValue_bits]
  rfl

end BlockFlow.Ipm.Nonlinear.Parameters
