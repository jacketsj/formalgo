import Formalgo.Core.IOSpec
import Mathlib.Data.Nat.Size

/-! Deterministic recurrence contracts. No tape, layout, operation or bit-width
parameters are exposed to proofs. LLM-generated, unreviewed. -/

namespace Engine
open Formalgo

structure Iteration (S O : Type) where
  test : S → ℕ
  next : S → S
  result : S → O

namespace Iteration
variable {S O : Type}

/-- The last state and number of transitions are determined by the recurrence. -/
inductive Stops (a : Iteration S O) : S → S → ℕ → Prop
  | done {s} : a.test s = 0 → Stops a s s 0
  | step {s y k} : a.test s ≠ 0 → Stops a (a.next s) y k → Stops a s y (k+1)

def Solves (a : Iteration S O) (goal : IOSpec S O) (budget : S → ℕ) :=
  ∀ x, ∃ y k, a.Stops x y k ∧ k ≤ budget x ∧ goal.valid x (a.result y)

/-- A simple decreasing rank suffices when the output relation is invariant. -/
theorem byRank (a : Iteration S O) (goal : IOSpec S O) (rank : S → ℕ)
    (finish : ∀ s, a.test s = 0 → goal.valid s (a.result s))
    (preserve : ∀ s, a.test s ≠ 0 → ∀ y, goal.valid (a.next s) y → goal.valid s y)
    (progress : ∀ s, a.test s ≠ 0 → rank (a.next s) < rank s) :
    a.Solves goal rank := by
  intro x
  induction x using (measure rank).wf.induction with
  | h x ih =>
    by_cases h : a.test x = 0
    · exact ⟨x, 0, .done h, Nat.zero_le _, finish x h⟩
    · obtain ⟨y,k,hs,hk,hy⟩ := ih _ (progress x h)
      exact ⟨y,k+1,.step h hs, Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hk (progress x h)), preserve x h _ hy⟩

end Iteration
end Engine
