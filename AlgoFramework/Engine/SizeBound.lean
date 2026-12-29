import Mathlib.Logic.Function.Iterate

/-! Track a size observation while other fields change freely. A transition
can increase the observation by at most a fixed amount per call. Neither
the size nor the bound has to be evaluated by the transition itself. -/

namespace Engine.SizeBound

variable {S A : Type} {m n k : Nat}

theorem iterate (size : S → Nat) (step : S → S) (seed : S) (count : Nat)
    (start : size seed ≤ m) (rounds : count ≤ n)
    (inc : ∀ s, size (step s) ≤ size s + k) :
    size (step^[count] seed) ≤ m + n * k := by
  suffices h : size (step^[count] seed) ≤ m + count * k from
    Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right k rounds) m)
  clear rounds
  induction count with
  | zero => simpa using start
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.le_trans (inc _) (Nat.add_le_add_right ih _)

theorem fold (size : S → Nat) (step : S → A → S) (seed : S) (items : List A)
    (start : size seed ≤ m) (count : items.length ≤ n)
    (inc : ∀ s a, size (step s a) ≤ size s + k) :
    size (items.foldl step seed) ≤ m + n * k := by
  have h : size (items.foldl step seed) ≤ size seed + items.length * k := by
    clear start count
    induction items generalizing seed with
    | nil => simp
    | cons a xs ih =>
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul,
        Nat.add_comm (xs.length * k), ← Nat.add_assoc]
      exact Nat.le_trans (ih _) (Nat.add_le_add_right (inc seed a) _)
  exact Nat.le_trans h (Nat.add_le_add start (Nat.mul_le_mul_right _ count))

theorem branch (size : S → Nat) (p : Prop) [Decidable p] (s t : S)
    (yes : size s ≤ m + n) (no : size t ≤ m + k) :
    size (if p then s else t) ≤ m + max n k := by
  split
  · exact Nat.le_trans yes (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  · exact Nat.le_trans no (Nat.add_le_add_left (Nat.le_max_right _ _) _)

end Engine.SizeBound
