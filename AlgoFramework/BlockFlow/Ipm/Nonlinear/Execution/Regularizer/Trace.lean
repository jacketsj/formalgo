import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Scalar
import Engine.AllowancePost

/-! # Query traces for deterministic exact scalar paths

The scalar replies are exact and hence deterministic. A trace
records a property of each visited query along that path.
The query predicate can be propagated through ordinary binds
and independent field-only methods. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Engine Spec

variable {A B : Type}

/-- A field query uses a literal, arithmetic, absolute value or a
comparison. -/
def FieldQuery {V : Type} : OpQ V → Prop
  | .H _ | .Hinv _ => False
  | _ => True

def Supported (f : Nat) : OpQ ℝ → Prop
  | .H x => |x|+1 ≤ (2 : ℝ) ^ exponentCap f
  | .Hinv x => |x| ≤ (exponentCap f : ℝ)
  | _ => True

def Trace (P : OpQ ℝ → Prop) : Method (OpRet ℝ) A → Prop
  | .done _ => True
  | .call q k => P q ∧ Trace P (k (evalOp q))

namespace Trace

variable {P Q : OpQ ℝ → Prop} {p : Method (OpRet ℝ) A}

theorem pure (x : A) : Trace P (.done x) := trivial

theorem ask {q : OpQ ℝ} (hq : P q) : Trace P (Method.ask (R:=OpRet ℝ) q) :=
  ⟨hq,trivial⟩

theorem mono (h : Trace P p) (imp : ∀ q, P q → Q q) : Trace Q p := by
  induction p with
  | done => trivial
  | call q k ih => exact ⟨imp q h.1,ih (evalOp q) h.2⟩

theorem bind (h : Trace P p) {f : A → Method (OpRet ℝ) B}
    (hf : Trace P (f (evalExact p))) : Trace P (p >>= f) := by
  induction p with
  | done => exact hf
  | call q k ih => exact ⟨h.1,ih (evalOp q) h.2 hf⟩

theorem map (h : Trace P p) (g : A → B) : Trace P (g <$> p) := h.bind (pure _)

/-- A uniform bound independent of the regularizer price excludes
those queries. Follow the exact reply branch and its nonnegative bill. -/
noncomputable def bill (pay : OpQ ℝ → Nat) : Method (OpRet ℝ) A → Nat
  | .done _ => 0
  | .call q k => pay q + bill pay (k (evalOp q))

theorem bill_bound {pay : OpQ ℝ → Nat} {C : Nat} (h : p.Within pay C) :
    bill pay p ≤ C := by
  induction p generalizing C with
  | done => exact Nat.zero_le _
  | call q k ih =>
    have htail := h (evalOp q)
    have hq : pay q ≤ C := by
      have aux (m : Method (OpRet ℝ) A) {post : A→Nat→Prop}
          (hm : m.Accounts pay post) : post (evalExact m) (bill pay m) := by
        induction m generalizing post with
        | done => exact hm
        | call q k ih => exact ih (evalOp q) (hm (evalOp q))
      have hh := aux _ htail
      omega
    have htail' : (k (evalOp q)).Within pay (C - pay q) :=
      htail.weaken (fun _ _ hu => by omega)
    have hh := ih (evalOp q) htail'
    change pay q + bill pay (k (evalOp q)) ≤ C
    omega

theorem field_of_bill {C : Nat} (h : bill (opFee (C + 1)) p ≤ C) :
    Trace FieldQuery p := by
  induction p with
  | done => trivial
  | call q k ih =>
    change opFee (C + 1) q + bill (opFee (C + 1)) (k (evalOp q)) ≤ C at h
    refine ⟨?_,ih (evalOp q) (by omega)⟩
    cases q <;> simp [FieldQuery] <;> simp [opFee] at h <;> omega

theorem field_of_within {C : Nat} (h : ∀ hCost, p.Within (opFee hCost) C) :
    Trace FieldQuery p :=
  field_of_bill (bill_bound (h (C + 1)))

theorem supported_of_field (f : Nat) (h : Trace FieldQuery p) : Trace (Supported f) p :=
  h.mono (fun q hq => by cases q <;> simp_all [FieldQuery,Supported])

theorem supported_of_within (f : Nat) {C : Nat}
    (h : ∀ hCost, p.Within (opFee hCost) C) :
    Trace (Supported f) p := supported_of_field f (field_of_within h)

end Trace

/-- Replace H and H inverse by the bounded field evaluators. -/
def lowerQuery {V : Type} (f : Nat) : Method.Reduction (OpRet V) (OpRet V)
  | .H x => hM x f
  | .Hinv x => hinvM x f
  | q => Method.ask q

theorem lowerQuery_eval (f : Nat) (q : OpQ ℝ) (h : Supported f q) :
    evalExact (lowerQuery f q) = evalOp q := by
  cases q with
  | H x => exact hM_eval x f h
  | Hinv x => exact hinvM_eval x f h
  | _ => rfl

theorem lowerQuery_within {V : Type} (f hCost : Nat) (q : OpQ V) :
    (lowerQuery f q).Within (opFee hCost) (opFee (fee f) q) := by
  cases q with
  | H x => exact hM_within x f hCost
  | Hinv x => exact hinvM_within x f hCost
  | _ => exact Method.within_ask _ _

def lower {V A : Type} (f : Nat) (p : Method (OpRet V) A) : Method (OpRet V) A :=
  p.link (lowerQuery f)

-- Sketch: Follow the original exact scalar path. Each visited
-- regularizer query has enough public comparison and power fuel.
theorem lower_eval (f : Nat) (p : Method (OpRet ℝ) A) (hp : Trace (Supported f) p) :
    evalExact (lower f p) = evalExact p := by
  induction p with
  | done => rfl
  | call q k ih =>
    change evalExact (lowerQuery f q >>= fun a => lower f (k a)) = _
    rw [evalExact_bind,lowerQuery_eval f q hp.1]
    exact ih _ hp.2

/-- Reuse the original algorithm's price bound. The substituted
methods have a uniform fee independent of any regularizer price. -/
theorem lower_within {V A : Type} (f : Nat) (p : Method (OpRet V) A)
    {C : Nat} (hp : p.Within (opFee (fee f)) C) (hCost : Nat) :
    (lower f p).Within (opFee hCost) C :=
  hp.link _ (lowerQuery_within f hCost)

theorem lower_field (f : Nat) (p : Method (OpRet ℝ) A)
    {C : Nat} (hp : p.Within (opFee (fee f)) C) :
    Trace FieldQuery (lower f p) :=
  Trace.field_of_within (lower_within f p hp)

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
