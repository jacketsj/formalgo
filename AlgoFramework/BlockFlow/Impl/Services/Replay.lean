import BlockFlow.Impl.Services.Primitives
import Engine.MethodBudget

/-!
# Deterministic replay of scalar and binary methods

Each bit request consumes one tape entry and every scalar branch
keeps the remaining tape. Padding an exhausted list with zero
preserves pathwise safety. The distribution proof uses sufficiently
long tapes and never encounters padding.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Spec

variable {V A : Type}

/-- Eliminate binary requests using the supplied tape in order. -/
def replay : Method (Reply V) A → List (Fin 2) → Method (OpRet V) A
  | .done x, _ => pure x
  | .call .bit k, xs => replay (k (xs.headD 0)) xs.tail
  | .call (.scalar q) k, xs => .call q (fun x => replay (k x) xs)

-- Sketch: Each bit read follows one of the original continuations.
-- Scalar branching preserves the full set of possible replies.
theorem replay_ensures {m : Method (Reply V) A} {P : A → Prop} (h : m.Ensures P)
    (xs : List (Fin 2)) : (replay m xs).Ensures P := by
  induction m generalizing xs with
  | done => exact h
  | call q k ih =>
    cases q with
    | bit => exact ih (xs.headD 0) (h _) xs.tail
    | scalar q => exact fun x => ih x (h x) xs

-- Sketch: Along any replay path the scalar-only bill is bounded
-- by the corresponding combined bill with bit requests retained.
theorem replay_accounts {m : Method (Reply V) A} {P : A → ℕ → Prop} {hCost : ℕ}
    (h : m.Accounts (fee hCost) P) (xs : List (Fin 2)) :
    (replay m xs).Accounts (opFee hCost) (fun a t => ∃ u, t ≤ u ∧ P a u) := by
  induction m generalizing xs P with
  | done => exact ⟨0, le_rfl, h⟩
  | call q k ih =>
    cases q with
    | bit =>
      apply (ih (xs.headD 0) (h _) xs.tail).weaken
      rintro a t ⟨u, htu, hP⟩
      exact ⟨1 + u, htu.trans (Nat.le_add_left _ _), hP⟩
    | scalar q =>
      intro x
      apply (ih x (h x) xs).weaken
      rintro a t ⟨u, htu, hP⟩
      exact ⟨opFee hCost q + u, Nat.add_le_add_left htu _, hP⟩

-- Sketch: Dropping the nonnegative bit charge preserves the bound.
theorem replay_within {m : Method (Reply V) A} {hCost b : ℕ}
    (h : m.Within (fee hCost) b) (xs : List (Fin 2)) :
    (replay m xs).Within (opFee hCost) b := by
  apply (replay_accounts h xs).weaken
  rintro a t ⟨u, ht, hu⟩
  exact ht.trans hu

end BlockFlow.Impl.Services
