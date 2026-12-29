import Engine.Allowance

/-!
# Budgeted open methods

A method over a priced interface can return a fallback answer
before making a question exceeding its remaining allowance.
The cap constrains requests even on arbitrary replies. A
projection to a nonempty admissible reply type commutes with
this cap when the projected method was already within budget.
-/

namespace Engine.Method

variable {Q A : Type} {R T : Q → Type}

/-- Check and debit the fee before each question, or return the
fallback. The local integer budget updates are distinct from
the priced interface requests. -/
def budgeted (price : Q → ℕ) (budget : ℕ) (fallback : A) : Method R A → Method R A
  | .done a => .done a
  | .call q k =>
    if price q ≤ budget then
      .call q fun r => budgeted price (budget - price q) fallback (k r)
    else .done fallback

/-- The budgeted method stays within its allowance on every
possible reply path. -/
-- Sketch: Each accepted question debits its fee before the
-- recursive continuation; an over-budget question is not asked.
theorem budgeted_within (price : Q → ℕ) (budget : ℕ) (fallback : A)
    (m : Method R A) : (budgeted price budget fallback m).Within price budget := by
  induction m generalizing budget with
  | done a => exact Nat.zero_le _
  | call q k ih =>
    simp only [budgeted]
    split
    next h =>
      intro r
      exact (ih r (budget - price q)).weaken (fun _ _ ht => by omega)
    next _ => exact Nat.zero_le _

/-- If every question has a reply, a method accounting contract
has a result and total fee satisfying its postcondition. -/
-- Sketch: Choose any reply at a question, and follow the
-- accounting contract for its inductively terminating tail.
theorem Accounts.exists_result (hne : ∀ q, Nonempty (R q)) {m : Method R A}
    {price : Q → ℕ} {P : A → ℕ → Prop} (h : m.Accounts price P) :
    ∃ a t, P a t := by
  induction m generalizing P with
  | done a => exact ⟨a, 0, h⟩
  | call q k ih =>
    obtain ⟨r⟩ := hne q
    obtain ⟨a, t, ht⟩ := ih r (h r)
    exact ⟨a, price q + t, ht⟩

/-- A cap leaves the linked method unchanged if its linked
version was already within budget. Here the linking reduction
asks the same question and projects its proof-bearing reply
to the original reply type. Every linked question has an
admissible reply. -/
-- Sketch: Extract a feasible bill from a linked continuation.
-- Nonnegative fees bound the first question's fee by the
-- current allowance. Apply induction to its linked tails
-- under the smaller residual budget.
theorem budgeted_link_eq (price : Q → ℕ) (budget : ℕ) (fallback : A)
    (m : Method R A) (impl : Reduction R T)
    (project : ∀ q, T q → R q)
    (himpl : ∀ q, impl q = .call q (fun r => .done (project q r)))
    (hne : ∀ q, Nonempty (T q)) (h : (m.link impl).Within price budget) :
    (budgeted price budget fallback m).link impl = m.link impl := by
  induction m generalizing budget with
  | done a => rfl
  | call q k ih =>
    have hcall : ∀ r : T q,
        ((k (project q r)).link impl).Accounts price (fun _ t => price q + t ≤ budget) := by
      simpa only [Method.link, himpl q, Method.thenDo, Method.Within, Method.Accounts] using h
    obtain ⟨r⟩ := hne q
    obtain ⟨_, t, ht⟩ := (hcall r).exists_result hne
    have hq : price q ≤ budget := by omega
    simp only [budgeted, if_pos hq, Method.link, himpl q, Method.thenDo]
    congr 1
    funext r
    apply ih (project q r) (budget - price q)
    exact (hcall r).weaken (fun _ _ ht => by omega)

end Engine.Method
