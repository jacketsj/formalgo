import Engine.Lookup
import Engine.Independent

/-! A table of decisions whose type records what a true entry means. -/
namespace Engine

structure Enumeration (A : Type) where
  keys : List A
  covers : ∀ a, a ∈ keys

def Enumeration.fin (n : Nat) : Enumeration (Fin n) :=
  ⟨List.finRange n,by simp⟩

structure Tests {A B : Type} (P : A → B → Prop) where
  check : A → B → Bool
  correct : ∀ a b, check a b = true ↔ P a b

namespace Tests
variable {A B V : Type} {P : A → B → Prop}

/-- Compute the answer for a row once, then test its different columns. -/
def thresholds {R : A → B → V → Prop} {score : V → Nat}
    (provide : ∀ a, Answer (R a) score) (limit : B → Nat) :
    Tests (fun a b => ∃ v, R a b v ∧ score v ≤ limit b) where
  check a := let solution := provide a; fun b => solution.within b (limit b)
  correct a b := (provide a).within_iff b (limit b)

def cache [DecidableEq A] [DecidableEq B] [Dictionary.Storage A] [Dictionary.Storage B]
    (t : Tests P) (rows : Enumeration A) (cols : Enumeration B) : Tests P :=
  let table := Dictionary.tabulate Dictionary.indexed rows.keys rows.covers fun a =>
    (Dictionary.tabulate Dictionary.indexed cols.keys cols.covers (t.check a)).get
  ⟨table.get,by intro a b; simp only [table,Dictionary.Cache.get_eq,t.correct]⟩

/-- Mathematical mass of the negative instances in a column. -/
noncomputable def miss [Fintype A] (law : Independent.Law A) (P : A → B → Prop) (b : B) : ℚ := by
  classical
  exact ∑ a, if P a b then 0 else law.mass a

theorem miss_eq [Fintype A] (t : Tests P) (law : Independent.Law A) (b : B) :
    (∑ a, if t.check a b then 0 else law.mass a) = miss law P b := by
  classical
  simp only [miss,t.correct]

end Tests
end Engine
