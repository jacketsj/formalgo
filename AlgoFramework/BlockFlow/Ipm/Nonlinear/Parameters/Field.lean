import BlockFlow.Spec.Eval
import Engine.Allowance

/-! # Fixed scalar formulas for numerical settings

Each formula contains represented scalar leaves, rational literals,
binary field operations, and minimum or maximum comparisons.
Its finite expression tree gives a direct scalar request count.
The interpreter performs all arithmetic through the scalar service.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open Engine BlockFlow.Spec
variable {V : Type}

inductive Expr (V : Type) where
  | val (v : V)
  | lit (v : ℚ)
  | add (a b : Expr V)
  | sub (a b : Expr V)
  | mul (a b : Expr V)
  | div (a b : Expr V)
  | min (a b : Expr V)
  | max (a b : Expr V)

namespace Expr

instance (n : Nat) : OfNat (Expr V) n := ⟨lit (n:ℚ)⟩
instance : Add (Expr V) := ⟨add⟩
instance : Sub (Expr V) := ⟨sub⟩
instance : Mul (Expr V) := ⟨mul⟩
instance : Div (Expr V) := ⟨div⟩
instance : Min (Expr V) := ⟨min⟩
instance : Max (Expr V) := ⟨max⟩

def sq (x : Expr V) : Expr V := x*x
def cube (x : Expr V) : Expr V := x*x*x

/-- Interpret every nonleaf node using one scalar request. -/
def run : Expr V→Method (OpRet V) V
  | val x => pure x
  | lit x => Method.ask (R:=OpRet V) (.const x)
  | add a b => do
    let x ← a.run
    let y ← b.run
    Method.ask (R:=OpRet V) (.add x y)
  | sub a b => do
    let x ← a.run
    let y ← b.run
    Method.ask (R:=OpRet V) (.sub x y)
  | mul a b => do
    let x ← a.run
    let y ← b.run
    Method.ask (R:=OpRet V) (.mul x y)
  | div a b => do
    let x ← a.run
    let y ← b.run
    Method.ask (R:=OpRet V) (.div x y)
  | min a b => do
    let x ← a.run
    let y ← b.run
    let ok : Bool ← Method.ask (R:=OpRet V) (.le x y)
    pure (if ok then x else y)
  | max a b => do
    let x ← a.run
    let y ← b.run
    let ok : Bool ← Method.ask (R:=OpRet V) (.le x y)
    pure (if ok then y else x)

/-- Ordinary mathematical observation of a formula. -/
noncomputable def model : Expr ℝ→ℝ
  | val x => x
  | lit x => x
  | add a b => a.model+b.model
  | sub a b => a.model-b.model
  | mul a b => a.model*b.model
  | div a b => a.model/b.model
  | min a b => Min.min a.model b.model
  | max a b => Max.max a.model b.model

/-- A finite scalar operation allowance for any replies. -/
def fee : Expr V→Nat
  | val _ => 0
  | lit _ => 1
  | add a b | sub a b | mul a b | div a b | min a b | max a b => a.fee+b.fee+1

-- Sketch: Every binary node evaluates the same two child
-- results. The two comparison nodes choose the mathematical
-- minimum or maximum of those results under exact replies.
theorem run_eval (e : Expr ℝ) : evalExact e.run=e.model := by
  induction e with
  | val x => rfl
  | lit x => rfl
  | add a b ha hb =>
    simp only [run,model,evalExact_bind]
    change evalExact a.run + evalExact b.run = a.model + b.model
    rw [ha,hb]
  | sub a b ha hb =>
    simp only [run,model,evalExact_bind]
    change evalExact a.run - evalExact b.run = a.model - b.model
    rw [ha,hb]
  | mul a b ha hb =>
    simp only [run,model,evalExact_bind]
    change evalExact a.run * evalExact b.run = a.model * b.model
    rw [ha,hb]
  | div a b ha hb =>
    simp only [run,model,evalExact_bind]
    change evalExact a.run / evalExact b.run = a.model / b.model
    rw [ha,hb]
  | min a b ha hb =>
    simp only [run,model,evalExact_bind,evalExact_ask,evalOp,ha,hb,evalExact_pure]
    by_cases h : a.model ≤ b.model <;> simp [h,min_def]
  | max a b ha hb =>
    simp only [run,model,evalExact_bind,evalExact_ask,evalOp,ha,hb,evalExact_pure]
    by_cases h : a.model ≤ b.model <;> simp [h,max_def]

-- Sketch: Sum the two child allowances and one request for the
-- parent; the selected comparison branch returns a stored child.
theorem run_within (e : Expr V) (hCost : Nat) :
    e.run.Within (opFee hCost) e.fee := by
  induction e with
  | val x => exact Method.within_pure _ _
  | lit x => exact Method.within_ask _ _
  | add a b ha hb =>
    exact (ha.bind fun x=>hb.bind fun y=>Method.within_ask (R:=OpRet V) (.add x y) (opFee hCost)).mono (by simp [fee,opFee];omega)
  | sub a b ha hb =>
    exact (ha.bind fun x=>hb.bind fun y=>Method.within_ask (R:=OpRet V) (.sub x y) (opFee hCost)).mono (by simp [fee,opFee];omega)
  | mul a b ha hb =>
    exact (ha.bind fun x=>hb.bind fun y=>Method.within_ask (R:=OpRet V) (.mul x y) (opFee hCost)).mono (by simp [fee,opFee];omega)
  | div a b ha hb =>
    exact (ha.bind fun x=>hb.bind fun y=>Method.within_ask (R:=OpRet V) (.div x y) (opFee hCost)).mono (by simp [fee,opFee];omega)
  | min a b ha hb =>
    exact (ha.bind fun x=>hb.bind fun y=>(Method.within_ask (R:=OpRet V) (.le x y) (opFee hCost)).bind
      (m:=0) (fun _=>Method.within_pure _ _)).mono (by simp [fee,opFee];omega)
  | max a b ha hb =>
    exact (ha.bind fun x=>hb.bind fun y=>(Method.within_ask (R:=OpRet V) (.le x y) (opFee hCost)).bind
      (m:=0) (fun _=>Method.within_pure _ _)).mono (by simp [fee,opFee];omega)

@[simp] theorem model_val (x : ℝ) : (val x).model=x := rfl
@[simp] theorem model_lit (x : ℚ) : (lit x : Expr ℝ).model=x := rfl
@[simp] theorem model_nat (n : Nat) : (OfNat.ofNat n : Expr ℝ).model=n := by rfl
@[simp] theorem model_add (a b : Expr ℝ) : (a+b).model=a.model+b.model := rfl
@[simp] theorem model_sub (a b : Expr ℝ) : (a-b).model=a.model-b.model := rfl
@[simp] theorem model_mul (a b : Expr ℝ) : (a*b).model=a.model*b.model := rfl
@[simp] theorem model_div (a b : Expr ℝ) : (a/b).model=a.model/b.model := rfl
@[simp] theorem model_min (a b : Expr ℝ) : (Min.min a b).model=Min.min a.model b.model := rfl
@[simp] theorem model_max (a b : Expr ℝ) : (Max.max a b).model=Max.max a.model b.model := rfl
@[simp] theorem model_sq (a : Expr ℝ) : a.sq.model=a.model^2 := by simp [sq,pow_two]
@[simp] theorem model_cube (a : Expr ℝ) : a.cube.model=a.model^3 := by simp [cube,pow_succ]

end Expr
end BlockFlow.Ipm.Nonlinear.Parameters
