import BlockFlow.Ipm.Nonlinear.Parameters.Rounded
import BlockFlow.Ipm.Nonlinear.Parameters.Root
import BlockFlow.Ipm.Nonlinear.Parameters.Field

/-! # Scalar refinement parameter method

The two dyadic root searches and the conditioning logarithm
are explicitly fuelled. All remaining formulas use a fixed
number of field operations, including the five-way minimum.
The result retains the computed real regularization coefficient.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Saddle
open BlockFlow.Applications.Power.Arithmetic
variable {V : Type}

structure RefineInput (V : Type) where
  m : V
  gamma : V
  curvature : V
  epsilon : V
  quality : V
  dimension : V

structure RefineOutput (V : Type) where
  h : V
  alpha : V
  ell : V
  mu : V
  eta : V

def RefineOutput.parameters (p : RefineOutput ℝ) : RefineParameters :=
  ⟨p.h,p.alpha,p.ell,p.eta⟩

noncomputable def sourceRefine (d : RefineInput ℝ) : RefineOutput ℝ :=
  let p := roundedRefineParameters d.m d.gamma d.curvature d.epsilon d.quality d.dimension
  ⟨p.h,p.alpha,p.ell,p.mu,p.eta⟩

def ratioExpr (d : RefineInput V) : Expr V := .val d.gamma / .val d.m
def invEpsilonExpr (d : RefineInput V) : Expr V := 1 / .val d.epsilon
def alphaExpr (d : RefineInput V) (root : V) : Expr V :=
  (4+4*Expr.val d.quality)*Expr.val d.curvature*Expr.val root

def logExpr (d : RefineInput V) : Expr V :=
  1+1300*Expr.val d.m+Expr.val d.dimension

def muExpr (alpha ell : V) : Expr V :=
  1/(10000*Expr.val alpha*(Expr.val ell).cube)

def toleranceExpr (d : RefineInput V) (h alpha ell mu : V) : Expr V :=
  let m := Expr.val d.m
  let gamma := Expr.val d.gamma
  let L := Expr.val d.curvature
  let q := Expr.val d.quality
  let N := Expr.val d.dimension
  let h := Expr.val h
  let alpha := Expr.val alpha
  let ell := Expr.val ell
  let mu := Expr.val mu
  min (mu/2)
    (min (gamma/(20*alpha*h.sq*(N+300*m)))
      (min (mu/(N+300*m))
        (min ((m*h/2)/(8*alpha*h*(3*m+h*(1300*m*ell))))
          ((1/1000000)/((4+4*q)*L)))))

theorem muExpr_model (a ell : ℝ) :
    (muExpr a ell).model=kappa/(a*ell^3) := by
  simp [muExpr,kappa]
  all_goals norm_num [Expr.model,OfNat.ofNat] <;> ring

theorem toleranceExpr_model (d : RefineInput ℝ) (h a ell mu : ℝ) :
    (toleranceExpr d h a ell mu).model=roundedTolerance d.m d.gamma d.curvature d.quality d.dimension h a ell mu := by
  simp [toleranceExpr,roundedTolerance]
  all_goals norm_num [Expr.model,OfNat.ofNat]

theorem invEpsilonExpr_model (d : RefineInput ℝ) :
    (invEpsilonExpr d).model=d.epsilon⁻¹ := by
  simp [invEpsilonExpr]
  all_goals norm_num [Expr.model,OfNat.ofNat,one_div]

theorem alphaExpr_model (d : RefineInput ℝ) (r : ℝ) :
    (alphaExpr d r).model=(4+4*d.quality)*d.curvature*r := by
  simp [alphaExpr]
  all_goals norm_num [Expr.model,OfNat.ofNat]

theorem logExpr_model (d : RefineInput ℝ) :
    (logExpr d).model=1+1300*d.m+d.dimension := by
  simp [logExpr]
  all_goals norm_num [Expr.model,OfNat.ofNat]

/-- Complete parameter computation on opaque scalar inputs.
Every insufficient search cap leads to an explicit failure. -/
def refineParametersM (d : RefineInput V) (fuel : Nat) : Method (OpRet V) (Option (RefineOutput V)) := do
  let r ← (ratioExpr d).run
  match ← sqrtUpperM r fuel with
  | none => pure none
  | some h =>
    let inv ← (invEpsilonExpr d).run
    match ← sqrtUpperM inv fuel with
    | none => pure none
    | some root =>
      let alpha ← (alphaExpr d root).run
      let logArg ← (logExpr d).run
      match ← scaleM logArg fuel with
      | none => pure none
      | some (j,_) => do
        let ell : V ← Method.ask (R:=OpRet V) (.const (max 100 j : ℕ))
        let mu ← (muExpr alpha ell).run
        let eta ← (toleranceExpr d h alpha ell mu).run
        pure (some ⟨h,alpha,ell,mu,eta⟩)

/-- Funding conditions for the three comparison searches. -/
def RefineFunded (d : RefineInput ℝ) (fuel : Nat) : Prop :=
  max (d.gamma/d.m) (d.gamma/d.m)⁻¹ ≤ (2:ℝ)^fuel ∧
    max d.epsilon⁻¹ d.epsilon ≤ (2:ℝ)^fuel ∧
    1+1300*d.m+d.dimension ≤ (2:ℝ)^fuel

-- Sketch: The exact field formulas supply the search targets;
-- the proved root and logarithm evaluation give the rounded
-- step, conditioning and logarithmic scales. The final two
-- fixed formulas coincide with the rounded parameter contract.
theorem refineParametersM_eval (d : RefineInput ℝ) (fuel : Nat)
    (hf : RefineFunded d fuel) :
    evalExact (refineParametersM d fuel)=some (sourceRefine d) := by
  unfold refineParametersM
  rw [evalExact_bind,Expr.run_eval]
  simp only [ratioExpr,Expr.model_div,Expr.model_val]
  rw [evalExact_bind,sqrtUpperM_eval _ _ hf.1]
  simp only [evalExact_bind,Expr.run_eval,invEpsilonExpr_model]
  have hinv : max d.epsilon⁻¹ (d.epsilon⁻¹)⁻¹ ≤ (2:ℝ)^fuel := by simpa using hf.2.1
  rw [sqrtUpperM_eval _ _ hinv]
  simp only [evalExact_bind,Expr.run_eval,alphaExpr_model,logExpr_model]
  rw [scaleM_eval,if_pos ((scaleBits_le_iff _ fuel).mpr hf.2.2)]
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_natCast,Expr.run_eval,
    muExpr_model,toleranceExpr_model,evalExact_pure]
  rfl

/-- Uniform scalar allowance, including both bounded root searches,
the doubling logarithm and every fixed field expression. -/
def refineParameterFee (fuel : Nat) : Nat := 6*fuel+4*bits fuel+150

-- Sketch: Each fixed expression is a finite tree with a literal
-- request count. Combine those counts with the worst-case price
-- of the three explicitly bounded searches.
theorem refineParametersM_within (d : RefineInput V) (fuel hCost : Nat) :
    (refineParametersM d fuel).Within (opFee hCost) (refineParameterFee fuel) := by
  unfold refineParametersM refineParameterFee
  have hrt := sqrtUpperM_within (V:=V)
  refine ((Expr.run_within (ratioExpr d) hCost).bind
    (m:=2*fuel+9+2*bits fuel+(1+1+(2*fuel+9+2*bits fuel+(6+(5+(2*fuel+2+(1+(10+70)))))))) ?_).mono ?_
  · intro r
    refine (hrt r fuel hCost).bind ?_
    intro out
    cases out with
    | none => exact Method.within_pure _ _
    | some h =>
      refine ((Expr.run_within (invEpsilonExpr d) hCost).mono (show (invEpsilonExpr d).fee ≤ 1+1 by exact of_decide_eq_true rfl)).bind ?_
      intro inv
      refine (hrt inv fuel hCost).bind ?_
      intro ans
      cases ans with
      | none => exact Method.within_pure _ _
      | some root =>
        refine ((Expr.run_within (alphaExpr d root) hCost).mono (show (alphaExpr d root).fee ≤ 6 by exact of_decide_eq_true rfl)).bind ?_
        intro alpha
        refine ((Expr.run_within (logExpr d) hCost).mono (show (logExpr d).fee ≤ 5 by exact of_decide_eq_true rfl)).bind ?_
        intro logArg
        refine (scaleM_within logArg fuel hCost).bind ?_
        intro l
        cases l with
        | none => exact Method.within_pure _ _
        | some j =>
          refine (Method.within_ask (R:=OpRet V) (.const (max 100 j.1 : ℕ)) (opFee hCost)).bind ?_
          intro ell
          refine ((Expr.run_within (muExpr alpha ell) hCost).mono (show (muExpr alpha ell).fee ≤ 10 by exact of_decide_eq_true rfl)).bind ?_
          intro mu
          exact ((Expr.run_within (toleranceExpr d h alpha ell mu) hCost).mono
            (show (toleranceExpr d h alpha ell mu).fee ≤ 70 by exact of_decide_eq_true rfl)).bind
            (m:=0) (fun _=>Method.within_pure _ _)
  · change 1+_ ≤ _
    omega

end BlockFlow.Ipm.Nonlinear.Parameters
