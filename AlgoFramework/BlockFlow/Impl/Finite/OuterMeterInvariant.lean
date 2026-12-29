import BlockFlow.Impl.Finite.OuterMeterLoop
import Engine.AllowancePost

/-! All-path work can use an independent structural invariant,
without assuming the probabilistic numerical correctness predicate.
For example, every reply of the numeric interval search preserves
its bounded endpoints even when the proposed witness is invalid. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine

variable {Q S A : Type} {R : Q → Type}

/-- Continuing replies retain the structural invariant; stopping
replies require no further work. -/
def continues (inv : S → Prop) : S ⊕ A → Prop
  | .inl s => inv s
  | .inr _ => True

/-- Every complete path within an all-reply structural invariant
fits the uniform per-step work allowance times fuel. -/
-- Sketch: Use the independent structural guarantee to apply the
-- work induction at the actual continuing state after each reply.
theorem meterLoop_work_on (step : S → Method R (FiniteMeter (S ⊕ A))) (empty : A)
    (B : FiniteWork) (inv : S → Prop)
    (h : ∀ s, inv s → (step s).Ensures (fun z => z.work ≤ B ∧ continues inv z.value))
    (n : ℕ) (s : S) (hs : inv s) :
    (meterLoop step empty n s).Ensures (fun z => z.work ≤ FiniteWork.scale n B) := by
  induction n generalizing s with
  | zero => rw [meterLoop,FiniteWork.scale_zero]; exact FiniteWork.le_refl _
  | succ n ih =>
    rw [meterLoop,Method.ensures_bind]
    refine (h s hs).weaken ?_
    intro z hz
    rw [FiniteWork.scale_succ]
    cases he : z.value with
    | inr a =>
      apply (Method.ensures_pure _ _).mpr
      rw [←FiniteWork.add_zero z.work]
      exact FiniteWork.add_le_add hz.1 (FiniteWork.zero_le _)
    | inl t =>
      rw [Method.ensures_bind]
      refine (ih t (by have hh := hz.2; rw [he] at hh; exact hh)).weaken ?_
      intro rest hr
      exact (Method.ensures_pure _ _).mpr (FiniteWork.add_le_add hz.1 hr)

/-- Uniform request bound along every path satisfying the same
independent continuation invariant. -/
-- Sketch: Apply the postcondition-sensitive bind theorem to
-- each actual continuing reply, spending one unit of fuel.
theorem meterLoop_within_on (step : S → Method R (FiniteMeter (S ⊕ A))) (empty : A)
    (price : Q → ℕ) (B : ℕ) (inv : S → Prop)
    (h : ∀ s, inv s → (step s).Within price B)
    (hp : ∀ s, inv s → (step s).Ensures (fun z => continues inv z.value))
    (n : ℕ) (s : S) (hs : inv s) : (meterLoop step empty n s).Within price (n*B) := by
  induction n generalizing s with
  | zero => exact Method.within_pure _ _
  | succ n ih =>
    rw [meterLoop,Nat.succ_mul,Nat.add_comm]
    apply (h s hs).bind_ensures (hp s hs)
    intro z hz
    cases he : z.value with
    | inr a => exact Method.within_pure _ _
    | inl t =>
      rw [he] at hz
      exact (ih t hz).bind (m:=0) (fun _ => Method.within_pure _ _)

end BlockFlow.Impl.Finite.Outer
