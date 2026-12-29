import Engine.Constraint
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange

namespace Engine.Constraint
variable {E S Q : Type}

/-- Compile a fold in an arbitrary mathematical state space through a summary.
The proof obligations mention just one transition and one observation. -/
def summarize (initial : S) (next : S → E → S) (observe : S → Prop)
    (encode : S → Q) (update : Q → E → Q) (accept : List Q)
    (commute : ∀ s e, update (encode s) e = encode (next s e))
    (read : ∀ s, encode s ∈ accept ↔ observe s) :
    Constraint E Q (fun xs => observe (xs.foldl next initial)) where
  start := encode initial
  update := update
  accept := accept
  correct xs := by
    suffices h : ∀ s, xs.foldl update (encode s) = encode (xs.foldl next s) by
      rw [h,read]
    induction xs with
    | nil => intro; rfl
    | cons x xs ih => simp only [List.foldl_cons,commute,ih, implies_true]

/-- A bound on an additive statistic needs just one overflow state,
even when the individual increments are arbitrarily large. -/
def atMost (weight : E → Nat) (limit : Nat) :
    Constraint E (Fin (limit+2)) (fun xs => (xs.map weight).sum ≤ limit) := by
  let cap (n : Nat) : Fin (limit+2) := ⟨min n (limit+1), by omega⟩
  let good : List (Fin (limit+2)) := (List.finRange _).filter (fun k => k.val ≤ limit)
  refine (summarize 0 (fun n e => n + weight e) (· ≤ limit)
    cap (fun q e => cap (q.val + weight e)) good ?_ ?_).congr ?_
  · intro s e
    apply Fin.ext
    simp only [cap]
    omega
  · intro s
    simp [cap,good]
  · intro xs
    have total (a : Nat) : xs.foldl (fun n e => n + weight e) a = a + (xs.map weight).sum := by
      induction xs generalizing a with
      | nil => simp
      | cons y ys ih => simp [ih, Nat.add_assoc]
    simp [total]

end Engine.Constraint
