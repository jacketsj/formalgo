import Engine.Allowance
import Engine.Randomized

/-!
# Bounded tape execution with early return

The open method consumes supplied tickets in order. One action either
continues or returns. Its scalar fee bound is pathwise, irrespective
of the choice of tickets and replies. An empty tape returns a fallback.
-/

namespace Engine.StopTape

variable {Q T S A : Type} {R : Q → Type}

/-- The executable recursion is bounded by the supplied list. -/
def run (step : S → T → Method R (S ⊕ A)) (empty : A) : List T → S → Method R A
  | [], _ => pure empty
  | t :: ts, s => do
      let answer ← step s t
      match answer with
      | .inl s' => run step empty ts s'
      | .inr a => pure a

-- Sketch: Only a continuing answer can consume the suffix allowance.
theorem within {step : S → T → Method R (S ⊕ A)} {price : Q → ℕ} {b : ℕ}
    (h : ∀ s t, (step s t).Within price b) (empty : A) (ts : List T) (s : S) :
    (run step empty ts s).Within price (ts.length * b) := by
  induction ts generalizing s with
  | nil => exact Method.within_pure _ _
  | cons t ts ih =>
    rw [run, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply (h s t).bind
    rintro (s' | a)
    · exact ih s'
    · exact Method.within_pure _ _

/-- Closed deterministic observation, given a ticket and a step evaluator. -/
def replay (step : S → T → S ⊕ A) (empty : A) : List T → S → A
  | [], _ => empty
  | t :: ts, s => Sum.elim (replay step empty ts) id (step s t)

end Engine.StopTape
