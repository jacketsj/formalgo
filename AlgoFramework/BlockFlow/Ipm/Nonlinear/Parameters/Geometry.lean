import BlockFlow.Ipm.Nonlinear.Parameters.Refine
import BlockFlow.Ipm.Nonlinear.Refine.LocalProgress
import BlockFlow.Ipm.Nonlinear.Local.Point

/-! # Fixed scalar geometry of a saddle trial

The initial budget, common response cap and the two local regularity
bounds depend only on the already computed refinement parameters and
public size counts. This module evaluates their fixed formulas through
the scalar service, retaining intermediate values for the next formula.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Nonlinear.Local
variable {V : Type}

structure Geometry (V : Type) where
  U : V
  row : V
  width : V
  Y : V
  callRadius : V
  callLip : V
  radius : V
  lip : V

def initialExpr (d : RefineInput V) (ell row : V) : Expr V :=
  Expr.val d.dimension+1200*Expr.val d.m*Expr.val ell+9*Expr.val d.m*Expr.val row+12*Expr.val d.m

def responseExpr (U : Expr V) : Expr V := 7*(U+260*U)
def priceExpr (U : V) : Expr V := 2*(1+responseExpr (.val U))

def progressExpr (p : RefineOutput V) (U : V) : Expr V :=
  Expr.val p.alpha*(Expr.val p.h).sq*(3*(Expr.val U).sq)

def pairExpr (p : RefineOutput V) (U row k : V) : Expr V :=
  let s := Expr.val row
  let t := Expr.val k
  let u := Expr.val U
  Expr.val p.alpha*(Expr.val p.h).sq*((2*(200*(800+300*(s*t))*u)+s+2)*(responseExpr u).sq)

def baseExpr (d : RefineInput V) : Expr V := 200*Expr.val d.m/Expr.val d.epsilon
def radiusExpr (h L B : V) : Expr V :=
  1/(24*Expr.val L*Expr.val h*(Expr.val B+2))

def lipExpr (d : RefineInput V) (a B G : V) : Expr V :=
  let L := Expr.val d.curvature
  let B := Expr.val B
  let growth := B+(1+(B+2)*(5*L))*Expr.val G
  (2*(Expr.val d.m+1)+576*L.sq*growth)*(B+2).sq/Expr.val a

/-- The numerical Lipschitz formula, displayed independently of
the optimization instance whose edge count it consumes. -/
noncomputable def lipValue (m a L B G : ℝ) :=
  (2*(m+1)+576*L^2*(growth L B G))*(B+2)^2/a

theorem lipValue_eq (I : BlockInstance) (a L B G : ℝ) :
    lipValue I.m a L B G=Local.lip I a L B G := rfl

theorem initialExpr_model (d : RefineInput ℝ) (ell row : ℝ) :
    (initialExpr d ell row).model=d.dimension+1200*d.m*ell+9*d.m*row+12*d.m := by
  simp [initialExpr]
  norm_num [Expr.model,OfNat.ofNat]

theorem priceExpr_model (U : ℝ) : (priceExpr U).model=priceBound U := by
  simp [priceExpr,responseExpr,priceBound,responseBound,cutoff]
  norm_num [Expr.model,OfNat.ofNat]

theorem progressExpr_model (p : RefineOutput ℝ) (U : ℝ) :
    (progressExpr p U).model=p.alpha*p.h^2*(3*U^2) := by
  simp [progressExpr]
  norm_num [Expr.model,OfNat.ofNat]

theorem pairExpr_model (p : RefineOutput ℝ) (U row k : ℝ) :
    (pairExpr p U row k).model=p.alpha*p.h^2*localPairBound U row k := by
  simp [pairExpr,localPairBound,rate,responseExpr,responseBound,cutoff]
  norm_num [Expr.model,OfNat.ofNat]

theorem baseExpr_model (d : RefineInput ℝ) :
    (baseExpr d).model=200*d.m/d.epsilon := by
  simp [baseExpr]
  norm_num [Expr.model,OfNat.ofNat]

theorem radiusExpr_model (h L B : ℝ) : (radiusExpr h L B).model=Local.radius h L B := by
  simp [radiusExpr,Local.radius]
  norm_num [Expr.model,OfNat.ofNat]

theorem lipExpr_model (d : RefineInput ℝ) (a B G : ℝ) :
    (lipExpr d a B G).model=lipValue d.m a d.curvature B G := by
  simp [lipExpr,lipValue,growth]
  norm_num [Expr.model,OfNat.ofNat]

noncomputable def geometrySource (d : RefineInput ℝ) (p : RefineOutput ℝ) (overlap k : Nat) : Geometry ℝ :=
  let row : ℝ := 2*overlap+1
  let U := d.dimension+1200*d.m*p.ell+9*d.m*row+12*d.m
  let base := 200*d.m/d.epsilon
  let progress := p.alpha*p.h^2*(3*U^2)
  let block := p.alpha*p.h^2*localPairBound U row k
  ⟨U,row,k,priceBound U,Local.radius p.h d.curvature progress,
    lipValue d.m p.alpha d.curvature progress base,Local.radius p.h d.curvature block,
    lipValue d.m p.alpha d.curvature block base⟩

def geometryM (d : RefineInput V) (p : RefineOutput V) (overlap k : Nat) : Method (OpRet V) (Geometry V) := do
  let row ← (2*Expr.lit (V:=V) (overlap:ℚ)+1).run
  let width : V ← Method.ask (R:=OpRet V) (.const (k:ℚ))
  let U ← (initialExpr d p.ell row).run
  let Y ← (priceExpr U).run
  let base ← (baseExpr d).run
  let progress ← (progressExpr p U).run
  let block ← (pairExpr p U row width).run
  let callRadius ← (radiusExpr p.h d.curvature progress).run
  let callLip ← (lipExpr d p.alpha progress base).run
  let radius ← (radiusExpr p.h d.curvature block).run
  let lip ← (lipExpr d p.alpha block base).run
  pure ⟨U,row,width,Y,callRadius,callLip,radius,lip⟩

-- Sketch: The fixed expressions evaluate to the source formulas
-- and each result is used in the subsequent local bound exactly once.
theorem geometryM_eval (d : RefineInput ℝ) (p : RefineOutput ℝ) (overlap k : Nat) :
    evalExact (geometryM d p overlap k)=geometrySource d p overlap k := by
  unfold geometryM geometrySource
  simp only [evalExact_bind,Expr.run_eval,evalExact_ask,evalOp,Rat.cast_natCast,
    initialExpr_model,priceExpr_model,baseExpr_model,progressExpr_model,pairExpr_model,
    radiusExpr_model,lipExpr_model,evalExact_pure,Expr.model_add,Expr.model_mul,Expr.model_lit]
  norm_num [Expr.model,OfNat.ofNat]

-- Sketch: Each formula is fixed size, even with varying public
-- counts; every new represented scalar becomes a leaf thereafter.
set_option maxHeartbeats 1500000 in
theorem geometryM_within (d : RefineInput V) (p : RefineOutput V) (overlap k hCost : Nat) :
    (geometryM d p overlap k).Within (opFee hCost) 200 := by
  unfold geometryM
  refine (((Expr.run_within _ hCost).mono
      (show (2*Expr.lit (V:=V) (overlap:ℚ)+1).fee ≤ 5 by exact of_decide_eq_true rfl)).bind
    (m:=1+(15+(10+(3+(12+(35+(10+(30+(10+30))))))))) ?_).mono (by omega)
  intro row
  refine (Method.within_ask (R:=OpRet V) (.const (k:ℚ)) (opFee hCost)).bind ?_
  intro width
  refine ((Expr.run_within (initialExpr d p.ell row) hCost).mono
    (show (initialExpr d p.ell row).fee ≤ 15 by exact of_decide_eq_true rfl)).bind ?_
  intro U
  refine ((Expr.run_within (priceExpr U) hCost).mono
    (show (priceExpr U).fee ≤ 10 by exact of_decide_eq_true rfl)).bind ?_
  intro Y
  refine ((Expr.run_within (baseExpr d) hCost).mono
    (show (baseExpr d).fee ≤ 3 by exact of_decide_eq_true rfl)).bind ?_
  intro base
  refine ((Expr.run_within (progressExpr p U) hCost).mono
    (show (progressExpr p U).fee ≤ 12 by exact of_decide_eq_true rfl)).bind ?_
  intro progress
  refine ((Expr.run_within (pairExpr p U row width) hCost).mono
    (show (pairExpr p U row width).fee ≤ 35 by exact of_decide_eq_true rfl)).bind ?_
  intro block
  refine ((Expr.run_within (radiusExpr p.h d.curvature progress) hCost).mono
    (show (radiusExpr p.h d.curvature progress).fee ≤ 10 by exact of_decide_eq_true rfl)).bind ?_
  intro callRadius
  refine ((Expr.run_within (lipExpr d p.alpha progress base) hCost).mono
    (show (lipExpr d p.alpha progress base).fee ≤ 30 by exact of_decide_eq_true rfl)).bind ?_
  intro callLip
  refine ((Expr.run_within (radiusExpr p.h d.curvature block) hCost).mono
    (show (radiusExpr p.h d.curvature block).fee ≤ 10 by exact of_decide_eq_true rfl)).bind ?_
  intro radius
  exact ((Expr.run_within (lipExpr d p.alpha block base) hCost).mono
    (show (lipExpr d p.alpha block base).fee ≤ 30 by exact of_decide_eq_true rfl)).bind
      (m:=0) (fun _=>Method.within_pure _ _)

end BlockFlow.Ipm.Nonlinear.Parameters
