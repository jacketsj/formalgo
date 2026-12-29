import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.ScaledProgram

set_option linter.all false

/-! # Fair-tape requests alongside exact field requests

A fresh tape request is made for every clipped solve. Field requests
have their defining arithmetic replies. The PMF interpreter draws a
fair tape at the requested length, conditional on the actual history.
The two price functions separate scalar operations from trial draws.
-/
namespace Formalgo.Algorithms.BlockConvexFlow.HighProgram

open BlockFlow BlockFlow.Spec Engine Ipm.Nonlinear.Execution Field

abbrev Question := Field.Question ⊕ ℕ

def Reply : Question → Type
  | .inl q => Field.Reply q
  | .inr _ => List Bool

abbrev Code := Method Reply

noncomputable def exactReply (q : Field.Question) : Field.Reply q := by
  rcases q with ⟨q,hq⟩
  cases q <;> exact ⟨_,rfl⟩

noncomputable def provide : ∀ q, PMF (Reply q)
  | .inl q => PMF.pure (exactReply q)
  | .inr n => fairBits n

def scalarFee : Question → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
def drawFee : Question → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

def lift (b : Basic A) : Code A :=
  b.link (fun q => Method.ask (.inl q))

private theorem first (q : Field.Question) (k : Field.Reply q → Basic A) (a : Field.Reply q) :
    run (Method.call q k) = run (k a) := by
  unfold run
  exact Field.first a

-- Sketch: Exact arithmetic leaves a unique continuation, while no
-- tape is drawn in a lifted deterministic computation.
theorem lift_law (b : Basic A) : (lift b).interpret provide = PMF.pure (run b) := by
  induction b with
  | done => rfl
  | call q k ih =>
    change (PMF.pure (exactReply q)).bind
      (fun a => (lift (k a)).interpret provide) = _
    rw [PMF.pure_bind, ih, first q k (exactReply q)]

theorem lift_within {b : Basic A} {C : ℕ} (h : b.Within (fun _ => 1) C) :
    (lift b).Within scalarFee C :=
  h.link _ (fun q => Method.within_ask (.inl q) scalarFee)

theorem lift_draw (b : Basic A) : (lift b).Within drawFee 0 := by
  have h : b.Within (fun _ => 0) 0 := by
    induction b with
    | done => exact Method.within_pure _ _
    | call q k ih =>
      intro a
      simpa only [Method.Within,Nat.zero_add] using ih a
  exact h.link _ (fun q => Method.within_ask (.inl q) drawFee)

/-- The exact reply types permit us to retain a deterministic
postcondition with no additional scalar requests. -/
theorem determined (b : Basic A) : b.Ensures (fun a => a = run b) := by
  induction b with
  | done => rfl
  | call q k ih =>
    intro a
    rw [first q k a]
    exact ih a

def checked (b : Basic A) (P : A → Prop) (h : P (run b)) : Basic {a // P a} :=
  b.certify ((determined b).weaken (fun _ he => he.symm ▸ h))

private theorem run_certify (b : Basic A) {P : A → Prop} (h : b.Ensures P) :
    (run (b.certify h)).val = run b := by
  induction b with
  | done => rfl
  | call q k ih =>
    change (run (.call q fun a => (k a).certify (h a))).val = run (.call q k)
    rw [first q _ (exactReply q),first q k (exactReply q)]
    exact ih _ _

theorem checked_run (b : Basic A) (P : A → Prop) (h : P (run b)) :
    run (checked b P h) = ⟨run b,h⟩ := Subtype.ext (run_certify b _)

theorem checked_within {b : Basic A} {C : ℕ} (hb : b.Within (fun _ => 1) C)
    (P : A → Prop) (h : P (run b)) : (checked b P h).Within (fun _ => 1) C :=
  hb.certify _

end Formalgo.Algorithms.BlockConvexFlow.HighProgram
