import Engine.MethodBudget
import Engine.AllowancePost

/-!
# Budgeted methods retaining the exact remaining fee

Return a failure tag and the unused scalar budget even on partial
paths. This permits local charged computations to stop with the
work already performed, rather than discarding it on an abort.
The budgeted trace has the same request tree as the original guard
after projecting its success or fallback value.
-/

namespace Engine.Method

variable {Q A B : Type} {R : Q → Type}

/-- Debit the fee at each accepted request. If the next request is
too expensive, retain the exact unused allowance and return failure. -/
def budgetedTrace (price : Q → ℕ) (b : ℕ) : Method R A → Method R (Option A × ℕ)
  | .done a => pure (some a, b)
  | .call q k =>
    if price q ≤ b then .call q fun x => budgetedTrace price (b - price q) (k x)
    else pure (none, b)

/-- Projecting a budgeted trace back to its fallback value recovers
the existing prepaid method on all reply paths. -/
-- Sketch: Both branches compare the same next request fee.
theorem budgetedTrace_erase (price : Q → ℕ) (b : ℕ) (p : Method R A)
    (fallback : A) :
    (fun z => z.1.getD fallback) <$> budgetedTrace price b p =
      budgeted price b fallback p := by
  induction p generalizing b with
  | done a => rfl
  | call q k ih =>
    simp only [budgetedTrace, budgeted]
    split
    · change (fun z => z.1.getD fallback) <$>
        (Method.call q fun x => budgetedTrace price (b - price q) (k x)) =
        Method.call q fun x => budgeted price (b - price q) fallback (k x)
      exact congrArg (Method.call q) (funext fun x => ih x (b - price q))
    · rfl

/-- The paid requests and unused allowance add to the original budget,
including when the guard aborts before an unaffordable request. -/
-- Sketch: Accepted calls debit the fee and recurse with equal credit;
-- an aborted or completed path pays no further fee.
theorem budgetedTrace_account (price : Q → ℕ) (b : ℕ) (p : Method R A) :
    (budgetedTrace price b p).Accounts price (fun z t => t + z.2 = b) := by
  induction p generalizing b with
  | done a => exact Nat.zero_add _
  | call q k ih =>
    unfold budgetedTrace
    split
    next h =>
      intro x
      exact (ih x (b - price q)).weaken fun _ _ hx => by omega
    next _ => exact Nat.zero_add _

/-- Retaining the unused allowance gives ordinary request bounds. -/
theorem budgetedTrace_within (price : Q → ℕ) (b : ℕ) (p : Method R A) :
    (budgetedTrace price b p).Within price b :=
  (budgetedTrace_account price b p).weaken (fun _ _ h => by omega)

/-- The remaining fee is always at most the original allowance. -/
-- Sketch: Follow the accepted call debits; failure returns the current credit.
theorem budgetedTrace_remaining (price : Q → ℕ) (b : ℕ) (p : Method R A) :
    (budgetedTrace price b p).Ensures (fun z => z.2 ≤ b) := by
  induction p generalizing b with
  | done a => exact le_rfl
  | call q k ih =>
    unfold budgetedTrace
    split
    · intro x
      exact (ih x (b - price q)).weaken fun _ h => Nat.le_trans h (Nat.sub_le _ _)
    · exact le_rfl

/-- An initial request must have been paid whenever a budgeted trace
reaches a successful returned value. -/
-- Sketch: The unaffordable branch has no success value, while the
-- other branch debits the first fee before its tail.
theorem budgetedTrace_call_paid (price : Q → ℕ) (b : ℕ) (q : Q) (k : R q → Method R A) :
    (budgetedTrace price b (.call q k)).Ensures
      (fun z => z.1 ≠ none → price q + z.2 ≤ b) := by
  unfold budgetedTrace
  split
  next h =>
    intro x
    exact (budgetedTrace_remaining price (b - price q) (k x)).weaken fun _ hb _ => by omega
  next _ => simp

/-- Sequential traces debit the same credit through both components.
An aborted first component does not begin the second. -/
-- Sketch: Induct on the first method, using the same fee check before
-- peeling a call or returning its abort tag.
theorem budgetedTrace_bind (price : Q → ℕ) (b : ℕ) (p : Method R A)
    (f : A → Method R B) :
    budgetedTrace price b (p >>= f) = (do
      let z ← budgetedTrace price b p
      match z.1 with
      | none => pure (none, z.2)
      | some a => budgetedTrace price z.2 (f a)) := by
  induction p generalizing b with
  | done a => rfl
  | call q k ih =>
    change budgetedTrace price b (Method.call q fun x => k x >>= f) = _
    simp only [budgetedTrace]
    split
    · exact congrArg (Method.call q) (funext fun x => ih x (b - price q))
    · rfl

/-- A trace that returns success preserves the original method's
postcondition; an abort has no proposed value. -/
-- Sketch: The successful branch follows the same replies of the
-- original method and the other branch is vacuous.
theorem budgetedTrace_success (price : Q → ℕ) (b : ℕ)
    {p : Method R A} {P : A → Prop} (h : p.Ensures P) :
    (budgetedTrace price b p).Ensures (fun z => ∀ a, z.1 = some a → P a) := by
  induction p generalizing b with
  | done a =>
    change P a at h
    intro y hy
    simp at hy
    simpa [← hy] using h
  | call q k ih =>
    unfold budgetedTrace
    split
    · exact fun x => ih x (b - price q) (h x)
    · simp

end Engine.Method
