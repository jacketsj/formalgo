import Mathlib.Data.List.Basic

namespace Engine

/-- A predicate on whole histories implemented by a summary and a finite
list of accepting states. Only a consumer enumerating states needs Fintype. -/
structure Constraint (E Q : Type) (P : List E → Prop) where
  start : Q
  update : Q → E → Q
  accept : List Q
  correct : ∀ xs, xs.foldl update start ∈ accept ↔ P xs

namespace Constraint
variable {E Q U : Type} {P R : List E → Prop}

/-- Use a pure fold directly when that is the mathematical specification. -/
def fold (init : Q) (step : Q → E → Q) (final : List Q) :
    Constraint E Q (fun xs => xs.foldl step init ∈ final) :=
  ⟨init,step,final,fun _ => Iff.rfl⟩

def congr (c : Constraint E Q P) (eq : ∀ xs, P xs ↔ R xs) :
    Constraint E Q R :=
  ⟨c.start,c.update,c.accept,fun xs => (c.correct xs).trans (eq xs)⟩

/-- Product states compile a conjunction, retaining the original predicates. -/
def both (c : Constraint E Q P) (d : Constraint E U R) :
    Constraint E (Q × U) (fun xs => P xs ∧ R xs) where
  start := (c.start,d.start)
  update q e := (c.update q.1 e,d.update q.2 e)
  accept := c.accept.flatMap fun a => d.accept.map (a,·)
  correct xs := by
    have go (ys : List E) (a : Q) (b : U) :
        ys.foldl (fun q e => (c.update q.1 e,d.update q.2 e)) (a,b) =
          (ys.foldl c.update a,ys.foldl d.update b) := by
      induction ys generalizing a b with
      | nil => rfl
      | cons y ys ih => exact ih _ _
    rw [go, ← c.correct xs, ← d.correct xs]
    simp [List.mem_flatMap]

/-- The common requirement that some event passed a test. -/
def any (test : E → Bool) :
    Constraint E Bool (fun xs => ∃ e ∈ xs, test e = true) where
  start := false
  update b e := b || test e
  accept := [true]
  correct xs := by
    have go (ys : List E) (a : Bool) :
        ys.foldl (fun b e => b || test e) a = true ↔ a = true ∨ ∃ e ∈ ys, test e = true := by
      induction ys generalizing a with
      | nil => simp
      | cons y ys ih => simp [ih, or_assoc]
    simp [go]

end Constraint
end Engine
