import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Search
import BlockFlow.Ipm.Nonlinear.Parameters.Field

/-! # Exact field evaluation of H and H inverse

The branch index comes from bounded comparisons. After locating it,
the affine formula uses only a few field operations. The sign is
restored after evaluating the nonnegative absolute value. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Engine Spec Gen Parameters BlockFlow.Applications.Power.Arithmetic

variable {V : Type}

def hExpr (t p : V) (j : Nat) : Expr V :=
  Expr.val t / Expr.val p + Expr.lit (j:ℚ) - 1

def invExpr (x p : V) (j : Nat) : Expr V :=
  Expr.val p * (Expr.val x + 1 - Expr.lit (j:ℚ)) - 1

def hPositiveM (x : V) (f : Nat) : Method (OpRet V) V := do
  let t ← (Expr.val x+1).run
  match ← dyadicM t f with
  | none => Method.ask (R := OpRet V) (.const 0)
  | some k =>
    let j := min (k-1) (exponentCap f)
    let p ← powerTwoM (V := V) j
    (hExpr t p j).run

def invPositiveM (x : V) (f : Nat) : Method (OpRet V) V := do
  match ← natCeilM x f with
  | none => Method.ask (R := OpRet V) (.const 0)
  | some k =>
    let j := min (k-1) (exponentCap f)
    let p ← powerTwoM (V := V) j
    (invExpr x p j).run

-- Sketch: Once the funded search returns its true exponent,
-- the preceding affine piece agrees with H including endpoints.
theorem hPositiveM_eval (x : ℝ) (f : Nat) (hx : 0 ≤ x)
    (hc : x+1 ≤ (2 : ℝ) ^ exponentCap f) :
    evalExact (hPositiveM x f) = H x := by
  have hk := (scaleBits_le_iff (x+1) _).mpr hc
  have hj : scaleBits (x+1)-1 ≤ exponentCap f := (Nat.sub_le _ _).trans hk
  unfold hPositiveM
  rw [evalExact_bind,Expr.run_eval]
  have ht : (Expr.val x+1).model = x+1 := by norm_num [Expr.model,OfNat.ofNat]
  rw [ht]
  rw [evalExact_bind,dyadicM_eval _ _ hc]
  dsimp only
  rw [min_eq_left hj,evalExact_bind,powerTwoM_eval,Expr.run_eval]
  rw [BregGrid.H_affine _ hx (dyadic_branch hx).1 (dyadic_branch hx).2]
  norm_num [hExpr,Expr.model]

theorem invPositiveM_eval (x : ℝ) (f : Nat) (hx : 0 ≤ x)
    (hc : x ≤ (exponentCap f : ℝ)) :
    evalExact (invPositiveM x f) = Hinv x := by
  have hk : ⌈x⌉₊ ≤ exponentCap f := Nat.ceil_le.mpr hc
  have hj : ⌈x⌉₊-1 ≤ exponentCap f := (Nat.sub_le _ _).trans hk
  unfold invPositiveM
  rw [evalExact_bind,natCeilM_eval,if_pos (show ⌈x⌉₊ ≤ 2^f from hk)]
  dsimp only
  rw [min_eq_left hj,evalExact_bind,powerTwoM_eval,Expr.run_eval]
  rw [BregGrid.Hinv_affine _ hx (inverse_branch hx).1 (inverse_branch hx).2]
  norm_num [invExpr,Expr.model]

/-- A common public fee for the positive kernels. -/
def positiveFee (f : Nat) : Nat := (f+2)*(2*f+5)+2*f+12

theorem hPositiveM_within (x : V) (f hCost : Nat) :
    (hPositiveM x f).Within (opFee hCost) (positiveFee f) := by
  unfold hPositiveM
  refine ((Expr.run_within (Expr.val x+1) hCost).bind
    (m := (f+2)*(2*f+5)+(2*f+10)) ?_).mono ?_
  · intro t
    refine (dyadicM_within t f hCost).bind ?_
    intro k
    cases k with
    | none => exact (Method.within_ask (R := OpRet V) (.const 0) (opFee hCost)).mono (by
        simp [opFee])
    | some k =>
      refine ((powerTwoM_within (V := V) (min (k-1) (exponentCap f)) hCost).bind
        (m := 5) (fun p=>Expr.run_within (hExpr t p (min (k-1) (exponentCap f))) hCost)).mono ?_
      have hb := bits_cap f (k-1)
      change 2+2*bits (min (k-1) (exponentCap f))+5 ≤ _
      omega
  · unfold positiveFee
    change 2+((f+2)*(2*f+5)+(2*f+10)) ≤ _
    omega

theorem invPositiveM_within (x : V) (f hCost : Nat) :
    (invPositiveM x f).Within (opFee hCost) (positiveFee f) := by
  unfold invPositiveM
  refine ((natCeilM_within x f hCost).bind (m:=2*f+11) ?_).mono ?_
  · intro k
    cases k with
    | none => exact (Method.within_ask (R := OpRet V) (.const 0) (opFee hCost)).mono (by
        simp [opFee])
    | some k =>
      refine ((powerTwoM_within (V := V) (min (k-1) (exponentCap f)) hCost).bind
        (m := 7) (fun p=>Expr.run_within (invExpr x p (min (k-1) (exponentCap f))) hCost)).mono ?_
      have hb := bits_cap f (k-1)
      change 2+2*bits (min (k-1) (exponentCap f))+7 ≤ _
      omega
  · unfold positiveFee
    nlinarith

/-- Apply a positive evaluator to the magnitude and restore the
original sign using only represented arithmetic and comparisons. -/
def signedM (g : V → Method (OpRet V) V) (x : V) : Method (OpRet V) V := do
  let z ← Method.ask (R := OpRet V) (.const 0)
  let a : Bool ← Method.ask (R := OpRet V) (.le z x)
  let t ← Method.ask (R := OpRet V) (.abs x)
  let y ← g t
  if a then pure y else Method.ask (R := OpRet V) (.sub z y)

theorem signedM_eval (g : ℝ → Method (OpRet ℝ) ℝ) (x : ℝ) :
    evalExact (signedM g x) =
      if 0 ≤ x then evalExact (g |x|) else -evalExact (g |x|) := by
  unfold signedM
  simp only [evalExact_bind,evalExact_ask,evalOp,Rat.cast_zero]
  by_cases hx : 0 ≤ x
  · simp [hx]
  · simp only [hx,decide_false,Bool.false_eq_true,if_false]
    change ((0:ℚ):ℝ)-evalExact (g |x|) = _
    norm_num

theorem signedM_within (g : V → Method (OpRet V) V) (x : V) (C hCost : Nat)
    (hg : ∀ x, (g x).Within (opFee hCost) C) :
    (signedM g x).Within (opFee hCost) (C+4) := by
  unfold signedM
  refine ((Method.within_ask (R := OpRet V) (.const 0) (opFee hCost)).bind
    (m := 1+(1+(C+1))) ?_).mono (by change 1+(1+(1+(C+1))) ≤ _; omega)
  intro z
  have hle : (Method.ask (R := OpRet V) (.le z x) : Method (OpRet V) Bool).Within
      (opFee hCost) 1 := Method.within_ask _ _
  refine hle.bind ?_
  intro a
  refine (Method.within_ask (R := OpRet V) (.abs x) (opFee hCost)).bind ?_
  intro t
  refine (hg t).bind (m:=1) ?_
  intro y
  cases a
  · exact Method.within_ask _ _
  · exact Method.within_pure _ _

def hM (x : V) (f : Nat) := signedM (fun t => hPositiveM t f) x
def hinvM (x : V) (f : Nat) := signedM (fun t => invPositiveM t f) x

def fee (f : Nat) := positiveFee f+4

theorem hM_eval (x : ℝ) (f : Nat) (hc : |x| + 1 ≤ (2 : ℝ) ^ exponentCap f) :
    evalExact (hM x f) = H x := by
  rw [hM,signedM_eval,hPositiveM_eval _ _ (abs_nonneg x) hc]
  by_cases hx : 0 ≤ x
  · simp [hx,abs_of_nonneg hx]
  · simp [hx,abs_of_nonpos (le_of_not_ge hx),H_neg]

theorem hinvM_eval (x : ℝ) (f : Nat) (hc : |x| ≤ (exponentCap f : ℝ)) :
    evalExact (hinvM x f) = Hinv x := by
  rw [hinvM,signedM_eval,invPositiveM_eval _ _ (abs_nonneg x) hc]
  by_cases hx : 0 ≤ x
  · simp [hx,abs_of_nonneg hx]
  · simp [hx,abs_of_nonpos (le_of_not_ge hx),BregGrid.Hinv_odd]

theorem hM_within (x : V) (f hCost : Nat) :
    (hM x f).Within (opFee hCost) (fee f) :=
  signedM_within _ x _ hCost (hPositiveM_within · f hCost)

theorem hinvM_within (x : V) (f hCost : Nat) :
    (hinvM x f).Within (opFee hCost) (fee f) :=
  signedM_within _ x _ hCost (invPositiveM_within · f hCost)

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
