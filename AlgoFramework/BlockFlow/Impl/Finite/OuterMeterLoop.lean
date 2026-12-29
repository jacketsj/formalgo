import BlockFlow.Impl.Finite.OuterRefineService
import Engine.BinaryLawContract

/-! A bounded, directly executable early-return loop with all
three work counters retained. The probability theorem uses the
same conditional ranked step, and the all-path theorem adds work
only along the calls actually executed. -/

namespace BlockFlow.Impl.Finite.Outer
open Engine
open scoped ENNReal

variable {Q S A : Type} {R : Q → Type}

/-- Retain the actual accumulated work of every executed action. -/
def meterLoop (step : S → Method R (FiniteMeter (S ⊕ A))) (empty : A) :
    ℕ → S → Method R (FiniteMeter A)
  | 0, _ => pure ⟨empty,FiniteWork.zero⟩
  | n+1, s => do
    let z ← step s
    match z.value with
    | .inr a => pure ⟨a,z.work⟩
    | .inl t => do
      let rest ← meterLoop step empty n t
      pure (rest.prepend z.work)

/-- Uniform step allowance bounds every completed path. -/
-- Sketch: For a continuation add the first call's charge to the
-- induction allowance. A terminal branch incurs only that call.
theorem meterLoop_work (step : S → Method R (FiniteMeter (S ⊕ A))) (empty : A)
    (B : FiniteWork) (h : ∀ s, (step s).Ensures (fun z => z.work ≤ B)) (n : ℕ) (s : S) :
    (meterLoop step empty n s).Ensures (fun z => z.work ≤ FiniteWork.scale n B) := by
  induction n generalizing s with
  | zero => rw [meterLoop,FiniteWork.scale_zero]; exact FiniteWork.le_refl _
  | succ n ih =>
    rw [meterLoop,Method.ensures_bind]
    refine (h s).weaken ?_
    intro z hz
    rw [FiniteWork.scale_succ]
    cases he : z.value with
    | inr a =>
      apply (Method.ensures_pure _ _).mpr
      rw [←FiniteWork.add_zero z.work]
      exact FiniteWork.add_le_add hz (FiniteWork.zero_le _)
    | inl t =>
      rw [Method.ensures_bind]
      refine (ih t).weaken ?_
      intro rest hr
      exact (Method.ensures_pure _ _).mpr (FiniteWork.add_le_add hz hr)

/-- Every terminal result of a good ranked path is correct. The
conditional probability loss is at most fuel times local risk. -/
-- Sketch: Condition on the observed action. A successful
-- continuation decreases rank, and a final good answer has no
-- additional error. Positive live rank excludes timeout on a good path.
theorem meterLoop_almost (step : S → Method R (FiniteMeter (S ⊕ A))) (empty : A)
    (provide : ∀ q, PMF (R q)) (live : S → Prop) (rank : S → ℕ) (goal : A → Prop)
    {risk : ℝ≥0∞} (hpos : ∀ s, live s → 0 < rank s)
    (hstep : ∀ s, live s → Almost ((step s).interpret provide)
      (fun z => StopTape.progress live rank goal s z.value) risk)
    (n : ℕ) (s : S) (hs : live s) (hr : rank s ≤ n) :
    Almost ((meterLoop step empty n s).interpret provide) (fun z => goal z.value) (n*risk) := by
  induction n generalizing s with
  | zero => exact False.elim ((Nat.not_lt_of_le hr) (hpos s hs))
  | succ n ih =>
    rw [meterLoop,Method.interpret_bind,Nat.cast_succ,add_mul,one_mul,add_comm]
    apply (hstep s hs).bind
    intro z _ hz
    cases he : z.value with
    | inr a =>
      rw [he] at hz
      change goal a at hz
      change Almost (PMF.pure (⟨a,z.work⟩ : FiniteMeter A)) (fun z => goal z.value) _
      exact Almost.pure_of (P := fun z : FiniteMeter A => goal z.value) (b := ⟨a,z.work⟩) hz _
    | inl t =>
      rw [he] at hz
      obtain ⟨ht,hrank⟩ := hz
      rw [Method.interpret_bind]
      change Almost (((meterLoop step empty n t).interpret provide).map (FiniteMeter.prepend z.work)) _ _
      exact Almost.map _ (ih t ht (by omega))

/-- Random request accounting is independent of the recorded
structural, rational and integer work. -/
-- Sketch: Every action consumes its bounded requests; the
-- recursion is reached only on a continuing result.
theorem meterLoop_within (step : S → Method R (FiniteMeter (S ⊕ A))) (empty : A)
    {price : Q → ℕ} {B : ℕ} (h : ∀ s, (step s).Within price B) (n : ℕ) (s : S) :
    (meterLoop step empty n s).Within price (n*B) := by
  induction n generalizing s with
  | zero => exact Method.within_pure _ _
  | succ n ih =>
    rw [meterLoop,Nat.succ_mul,Nat.add_comm]
    apply (h s).bind
    intro z
    cases z.value with
    | inr a => exact Method.within_pure _ _
    | inl t => exact (ih t).bind (m:=0) (fun _ => Method.within_pure _ _)

end BlockFlow.Impl.Finite.Outer
