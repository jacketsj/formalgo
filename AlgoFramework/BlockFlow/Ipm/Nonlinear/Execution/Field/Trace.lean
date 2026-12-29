import BlockFlow.Ipm.Nonlinear.Execution.Exact
import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Trace

/-! # Query invariants for a controller with exact replies

Every continuation of a given query sees the same numerical value.
A uniform bound independent of both kernel prices excludes all
regularizer queries. -/
namespace BlockFlow.Ipm.Nonlinear.Execution.Field

open Engine Spec Regularizer

variable {A B : Type} {P : OpQ ℝ → Prop} {p : Code A}

def Safe (P : OpQ ℝ → Prop) : Code A → Prop
  | .done _ => True
  | .call q k => P q ∧ ∀ x, Safe P (k x)

theorem unique (q : OpQ ℝ) (x y : OpR q) : x = y := by
  cases q <;> exact Subtype.ext (x.property.trans y.property.symm)

theorem first {q : OpQ ℝ} {k : OpR q → Code A} (x : OpR q) :
    observe (.call q k) = observe (k x) := by
  rw [observe]
  exact congrArg (fun z => observe (k z)) (unique _ _ _)

theorem Safe.pure (x : A) : Safe P (pure x) := trivial

theorem Safe.bind (hp : Safe P p) {g : A → Code B} (hg : Safe P (g (observe p))) :
    Safe P (p >>= g) := by
  induction p with
  | done => exact hg
  | call q k ih =>
    refine ⟨hp.1,fun x => ih x (hp.2 x) ?_⟩
    rwa [first x] at hg

theorem Safe.link (u : Method (OpRet ℝ) A) (hu : Trace P u) :
    Safe P (u.link exact) := by
  induction u with
  | done => trivial
  | call q k ih =>
    have h := ih (evalOp q) hu.2
    cases q <;> refine ⟨hu.1,fun x => ?_⟩ <;>
      rcases x with ⟨_,rfl⟩ <;> exact h

theorem Safe.checked (hp : Safe P p) (Q : A → Prop) (h : Q (observe p)) :
    Safe P (Execution.checked p Q h) := by
  suffices ∀ hh : p.Ensures Q, Safe P (p.certify hh) from this _
  clear h
  induction p with
  | done => intro; trivial
  | call q k ih => exact fun hh => ⟨hp.1,fun x => ih x (hp.2 x) (hh x)⟩

theorem bill_exists {fee : OpQ ℝ → ℕ} {Q : A → ℕ → Prop} (h : p.Accounts fee Q) :
    ∃ a t, Q a t := by
  induction p generalizing Q with
  | done a => exact ⟨a,0,h⟩
  | call q k ih =>
    have hx : Nonempty (OpR q) := by cases q <;> exact ⟨⟨_,rfl⟩⟩
    obtain ⟨x⟩ := hx
    obtain ⟨a,t,ht⟩ := ih x (h x)
    exact ⟨a,fee q + t,ht⟩

theorem split_bill {q : OpQ ℝ} {k : OpR q → Code A} {fee : OpQ ℝ → ℕ} {n : ℕ}
    (h : (Method.call q k).Within fee n) :
    fee q ≤ n ∧ ∀ x, (k x).Within fee (n - fee q) := by
  have hx : Nonempty (OpR q) := by cases q <;> exact ⟨⟨_,rfl⟩⟩
  obtain ⟨x⟩ := hx
  obtain ⟨_,t,ht⟩ := bill_exists (h x)
  exact ⟨by omega,fun y => (h y).weaken (fun _ _ hu => by omega)⟩

-- Sketch: Charge a single forbidden query more than the entire
-- allowance. At each continuation dropping the prefix is safe.
theorem Safe.uniform {n : ℕ} (h : ∀ u, p.Within (opFee u) n) :
    Safe FieldQuery p := by
  induction p with
  | done => trivial
  | call q k ih =>
    refine ⟨?_,fun x => ih x fun u => ((split_bill (h u)).2 x).mono (Nat.sub_le _ _)⟩
    have hq := (split_bill (h (n+1))).1
    cases q <;> simp_all only [FieldQuery,opFee,Nat.not_succ_le_self]

theorem Safe.support (f : ℕ) (h : Safe FieldQuery p) : Safe (Supported f) p := by
  induction p with
  | done => trivial
  | call q k ih =>
    refine ⟨?_, fun x => ih x (h.2 x)⟩
    have hq := h.1
    cases q <;> simp_all only [FieldQuery,Supported]

end BlockFlow.Ipm.Nonlinear.Execution.Field
