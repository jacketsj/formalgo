import BlockFlow.Word.BlockStep.Defs
import BlockFlow.Word.BlockStep.Facts

/-! Closed forms of the regularizer kernels at `ℚ`, valid on every input.

`qH f x` and `qHinv f x` are what the word program must compute even when the
exponent cap `2 ^ f` is exceeded. The closed forms test the cap by
`clog 2 k ≤ f`, so no number of size `2 ^ (2 ^ f)` or `2 ^ f` is formed. -/

namespace BlockFlow.Word.BlockStep.Region

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open Formalgo Formalgo.Lib.IR MachineKit.Control
open BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Rbcd.Ellipsoid.Solver BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open BlockFlow.Applications BlockFlow.Applications.Circuit
open BlockFlow.Applications.Circuit.Precision
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval
open BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open BlockFlow.Ipm.Nonlinear.Words.Runtime BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup Finset
open BlockFlow.Word BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.PriceRep
open SaddleSystem BlockSolver

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096

private theorem ratLink_powM {a b : ℚ} {x y : ℝ} (ha : ScalarRep a x) (hb : ScalarRep b y)
    (e : ℕ) : RatLink ScalarRep (Applications.Power.Arithmetic.powM a b e)
      (Applications.Power.Arithmetic.powM x y e) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [Applications.Power.Arithmetic.powM.eq_def a b, Applications.Power.Arithmetic.powM.eq_def x y]
    by_cases h : e = 0
    · simp only [h, dite_true]
      exact RatLink.pure ha
    · simp only [h, dite_false]
      refine (ih (e / 2) (by omega)).bind fun z z' hz => ?_
      refine (ratLink_mul hz hz).bind fun w w' hw => ?_
      split
      · exact RatLink.pure hw
      · exact ratLink_mul hw hb

private theorem ratLink_powerTwo (e : ℕ) :
    RatLink ScalarRep (Parameters.powerTwoM (V := ℚ) e) (Parameters.powerTwoM (V := ℝ) e) := by
  unfold Parameters.powerTwoM
  exact (ratLink_const 1).bind fun _ _ h1 => (ratLink_const 2).bind fun _ _ h2 =>
    ratLink_powM h1 h2 e

private theorem ratLink_ceilingSearch {t : ℕ → Method (OpRet ℚ) Bool}
    {t' : ℕ → Method (OpRet ℝ) Bool} (ht : ∀ j, RatLink Eq (t j) (t' j)) (fuel lo : ℕ) :
    RatLink Eq (Parameters.ceilingSearchM t fuel lo) (Parameters.ceilingSearchM t' fuel lo) := by
  induction fuel generalizing lo with
  | zero =>
    unfold Parameters.ceilingSearchM
    refine (ht lo).bind fun a b h => ?_
    subst h
    split <;> exact RatLink.pure rfl
  | succ fuel ih =>
    unfold Parameters.ceilingSearchM
    refine (ht _).bind fun a b h => ?_
    subst h
    split <;> exact ih _

private theorem ratLink_ceiling {t : ℕ → Method (OpRet ℚ) Bool}
    {t' : ℕ → Method (OpRet ℝ) Bool} (ht : ∀ j, RatLink Eq (t j) (t' j)) (fuel : ℕ) :
    RatLink Eq (Parameters.ceilingM t fuel) (Parameters.ceilingM t' fuel) := by
  unfold Parameters.ceilingM
  refine (ht _).bind fun a b h => ?_
  subst h
  split
  · exact (ratLink_ceilingSearch ht fuel 0).bind fun k k' h => RatLink.pure (by rw [h])
  · exact RatLink.pure rfl

private theorem ratLink_hPositive {x : ℚ} {y : ℝ} (hx : ScalarRep x y) (f : ℕ) :
    RatLink ScalarRep (hPositiveM x f) (hPositiveM y f) := by
  unfold hPositiveM
  simp only [hExpr, HAdd.hAdd, HSub.hSub, HDiv.hDiv, Add.add, Sub.sub, Div.div,
    OfNat.ofNat, Parameters.Expr.run]
  refine ((RatLink.pure hx).bind fun _ _ ha => (ratLink_const _).bind fun _ _ h1 =>
    ratLink_add ha h1).bind fun t t' ht => ?_
  have hd : RatLink Eq (dyadicM t f) (dyadicM t' f) := by
    refine ratLink_ceiling (fun j => ?_) f
    unfold powerTestM
    exact (ratLink_powerTwo _).bind fun _ _ hp => ratLink_le ht hp
  refine hd.bind fun k k' hk => ?_
  subst hk
  cases k with
  | none => exact ratLink_const 0
  | some k =>
    refine (ratLink_powerTwo _).bind fun p p' hp => ?_
    exact (((RatLink.pure ht).bind fun _ _ ha => (RatLink.pure hp).bind fun _ _ hb =>
      ratLink_div ha hb).bind fun _ _ ha => (ratLink_const _).bind fun _ _ hb =>
      ratLink_add ha hb).bind fun _ _ ha => (ratLink_const _).bind fun _ _ hb =>
      ratLink_sub ha hb

private theorem ratLink_invPositive {x : ℚ} {y : ℝ} (hx : ScalarRep x y) (f : ℕ) :
    RatLink ScalarRep (invPositiveM x f) (invPositiveM y f) := by
  unfold invPositiveM
  have hd : RatLink Eq (Parameters.natCeilM x f) (Parameters.natCeilM y f) := by
    refine ratLink_ceiling (fun j => ?_) f
    unfold Parameters.ceilTestM
    exact (ratLink_const _).bind fun _ _ hp => ratLink_le hx hp
  refine hd.bind fun k k' hk => ?_
  subst hk
  cases k with
  | none => exact ratLink_const 0
  | some k =>
    refine (ratLink_powerTwo _).bind fun p p' hp => ?_
    simp only [invExpr, HAdd.hAdd, HSub.hSub, HMul.hMul, Add.add, Sub.sub, Mul.mul,
      OfNat.ofNat, Parameters.Expr.run]
    exact ((RatLink.pure hp).bind fun _ _ ha =>
      (((RatLink.pure hx).bind fun _ _ hb => (ratLink_const _).bind fun _ _ h1 =>
        ratLink_add hb h1).bind fun _ _ hb => (ratLink_const _).bind fun _ _ hj =>
        ratLink_sub hb hj).bind fun _ _ hb => ratLink_mul ha hb).bind fun _ _ ha =>
      (ratLink_const _).bind fun _ _ h1 => ratLink_sub ha h1

private theorem ratLink_signed {g : ℚ → Method (OpRet ℚ) ℚ} {g' : ℝ → Method (OpRet ℝ) ℝ}
    (hg : ∀ x y, ScalarRep x y → RatLink ScalarRep (g x) (g' y)) {x : ℚ} {y : ℝ}
    (hx : ScalarRep x y) : RatLink ScalarRep (signedM g x) (signedM g' y) := by
  unfold signedM
  refine (ratLink_const 0).bind fun z z' hz => ?_
  refine (ratLink_le hz hx).bind fun a a' ha => ?_
  subst ha
  refine (ratLink_abs hx).bind fun t t' ht => ?_
  refine (hg t t' ht).bind fun w w' hw => ?_
  split
  · exact RatLink.pure hw
  · exact ratLink_sub hz hw

/-! ## The real side, without a cap hypothesis -/

private theorem dyadic_all (x : ℝ) (f : ℕ) :
    evalExact (dyadicM x f) =
      if scaleBits x ≤ 2 ^ f then some (scaleBits x) else none := by
  have test : ∀ j, evalExact (powerTestM x f j) = decide (scaleBits x ≤ min j (2 ^ f)) := by
    intro j
    unfold powerTestM
    rw [evalExact_bind]
    change decide (x ≤ evalExact (Parameters.powerTwoM (min j (exponentCap f)))) = _
    rw [Parameters.powerTwoM_eval]
    exact decide_eq_decide.mpr (Parameters.scaleBits_le_iff x _).symm
  unfold dyadicM
  by_cases h : scaleBits x ≤ 2 ^ f
  · have := Parameters.ceilingM_eval (powerTestM x f) (scaleBits x) (fun j => by
      rw [test]
      exact decide_eq_decide.mpr (by omega)) f
    rw [this]
  · unfold Parameters.ceilingM
    rw [evalExact_bind, test, if_neg h]
    simp only [min_self, h, decide_false, Bool.false_eq_true, if_false]
    rfl

/-- `H` on the nonnegative ray with the cap `2 ^ f`, `0` above the cap. -/
def hPos (f : ℕ) (t : ℚ) : ℚ :=
  let k := Nat.clog 2 ⌈t + 1⌉₊
  if Nat.clog 2 k ≤ f then (t + 1) / 2 ^ (k - 1) + ((k - 1 : ℕ) : ℚ) - 1 else 0

/-- `Hinv` on the nonnegative ray with the cap `2 ^ f`, `0` above the cap. -/
def invPos (f : ℕ) (t : ℚ) : ℚ :=
  let k := ⌈t⌉₊
  if Nat.clog 2 k ≤ f then 2 ^ (k - 1) * (t + 1 - ((k - 1 : ℕ) : ℚ)) - 1 else 0

private theorem natCeil_ratCast (t : ℚ) : ⌈(t : ℝ)⌉₊ = ⌈t⌉₊ :=
  eq_of_forall_ge_iff fun n => by
    rw [Nat.ceil_le, Nat.ceil_le]
    exact_mod_cast Iff.rfl

private theorem hPositive_all (t : ℚ) (ht : 0 ≤ t) (f : ℕ) :
    evalExact (hPositiveM (t : ℝ) f) = (hPos f t : ℝ) := by
  have he : ((Parameters.Expr.val (t : ℝ) + 1).model) = (t : ℝ) + 1 := by
    norm_num [Parameters.Expr.model, OfNat.ofNat]
  have hk : scaleBits ((t : ℝ) + 1) = Nat.clog 2 ⌈t + 1⌉₊ := by
    unfold scaleBits
    congr 1
    rw [show (t : ℝ) + 1 = ((t + 1 : ℚ) : ℝ) by push_cast; ring]
    exact natCeil_ratCast _
  set k := Nat.clog 2 ⌈t + 1⌉₊ with hkd
  have hc : k ≤ 2 ^ f ↔ Nat.clog 2 k ≤ f := (Nat.clog_le_iff_le_pow one_lt_two).symm
  unfold hPositiveM
  rw [evalExact_bind, Parameters.Expr.run_eval, he, evalExact_bind, dyadic_all, hk]
  unfold hPos
  simp only [← hkd]
  by_cases h : k ≤ 2 ^ f
  · rw [if_pos h, if_pos (hc.1 h)]
    dsimp only
    have hm : min (k - 1) (exponentCap f) = k - 1 := min_eq_left ((Nat.sub_le _ _).trans h)
    rw [hm, evalExact_bind, Parameters.powerTwoM_eval, Parameters.Expr.run_eval]
    norm_num [hExpr, Parameters.Expr.model]
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]
    rfl

private theorem invPositive_all (t : ℚ) (f : ℕ) :
    evalExact (invPositiveM (t : ℝ) f) = (invPos f t : ℝ) := by
  have hk : ⌈(t : ℝ)⌉₊ = ⌈t⌉₊ := natCeil_ratCast _
  set k := ⌈t⌉₊ with hkd
  have hc : k ≤ 2 ^ f ↔ Nat.clog 2 k ≤ f := (Nat.clog_le_iff_le_pow one_lt_two).symm
  unfold invPositiveM
  rw [evalExact_bind, Parameters.natCeilM_eval, hk]
  unfold invPos
  simp only [← hkd]
  by_cases h : k ≤ 2 ^ f
  · rw [if_pos h, if_pos (hc.1 h)]
    dsimp only
    have hm : min (k - 1) (exponentCap f) = k - 1 := min_eq_left ((Nat.sub_le _ _).trans h)
    rw [hm, evalExact_bind, Parameters.powerTwoM_eval, Parameters.Expr.run_eval]
    norm_num [invExpr, Parameters.Expr.model]
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h'))]
    rfl

private theorem signed_eval (g : ℝ → Method (OpRet ℝ) ℝ) (x : ℚ) (p : ℚ → ℚ)
    (hg : evalExact (g ((|x| : ℚ) : ℝ)) = (p |x| : ℝ)) :
    evalExact (signedM g (x : ℝ)) = ((if 0 ≤ x then p |x| else 0 - p |x| : ℚ) : ℝ) := by
  unfold signedM
  simp only [evalExact_bind, evalExact_ask, evalOp, Rat.cast_zero]
  rw [show |(x : ℝ)| = ((|x| : ℚ) : ℝ) by push_cast; rfl, hg]
  by_cases h : 0 ≤ x
  · have h' : (0 : ℝ) ≤ x := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬ (0 : ℝ) ≤ x := by exact_mod_cast h
    simp only [h, h', decide_false, Bool.false_eq_true, if_false, zero_sub, Rat.cast_neg]
    show ((0 : ℚ) : ℝ) - (p |x| : ℝ) = _
    rw [Rat.cast_zero, zero_sub]

/-- Signed closed form of `H` at `ℚ`. -/
def hClosed (f : ℕ) (x : ℚ) : ℚ := if 0 ≤ x then hPos f |x| else 0 - hPos f |x|

/-- Signed closed form of `Hinv` at `ℚ`. -/
def invClosed (f : ℕ) (x : ℚ) : ℚ := if 0 ≤ x then invPos f |x| else 0 - invPos f |x|

/-- The rational kernel never fails and equals its closed form, cap or not. -/
theorem evalRat_hM (x : ℚ) (f : ℕ) : evalRat (hM x f) = some (hClosed f x) := by
  have h : RatLink ScalarRep (hM x f) (hM (x : ℝ) f) :=
    ratLink_signed (fun _ _ h => ratLink_hPositive h f) rfl
  obtain ⟨a, ha, hr⟩ := h
  have he : evalExact (hM (x : ℝ) f) = (hClosed f x : ℝ) :=
    signed_eval (fun t => hPositiveM t f) x (hPos f)
      (hPositive_all |x| (abs_nonneg x) f)
  rw [he] at hr
  rw [ha]
  exact congrArg some (Rat.cast_injective hr)

theorem evalRat_hinvM (x : ℚ) (f : ℕ) : evalRat (hinvM x f) = some (invClosed f x) := by
  have h : RatLink ScalarRep (hinvM x f) (hinvM (x : ℝ) f) :=
    ratLink_signed (fun _ _ h => ratLink_invPositive h f) rfl
  obtain ⟨a, ha, hr⟩ := h
  have he : evalExact (hinvM (x : ℝ) f) = (invClosed f x : ℝ) :=
    signed_eval (fun t => invPositiveM t f) x (invPos f) (invPositive_all |x| f)
  rw [he] at hr
  rw [ha]
  exact congrArg some (Rat.cast_injective hr)

theorem qH_closed (f : ℕ) (x : ℚ) : qH f x = hClosed f x := by
  rw [qH, evalRat_hM]
  rfl

theorem qHinv_closed (f : ℕ) (x : ℚ) : qHinv f x = invClosed f x := by
  rw [qHinv, evalRat_hinvM]
  rfl

end BlockFlow.Word.BlockStep.Region
