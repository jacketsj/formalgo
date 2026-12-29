import Engine.Outcomes
import Engine.Duration

/-! An open recurrence is one presentation of a mathematical transition system.
It introduces neither a representation of the provider nor a target machine. -/
namespace Engine

structure OpenIteration {Q : Type} (R : Q → Type) (S O : Type) where
  test : S → Nat
  next : S → Method R S
  result : S → O

namespace OpenIteration
variable {Q J S O : Type} {R : Q → Type} {T : J → Type}

def model (a : OpenIteration R S O) : Dynamics S O where
  step s t := a.test s ≠ 0 ∧ (a.next s).Returns t
  returns s o := a.test s = 0 ∧ a.result s = o

structure Solves (a : OpenIteration R S O) (goal : S → O → Prop) (budget : S → Nat) :
    Prop where
  correct : a.model.Correct goal
  duration : a.model.Duration budget

/-- Convenience for proofs where progress and preservation follow together. -/
theorem byRank (a : OpenIteration R S O) (goal : S → O → Prop) (rank : S → Nat)
    (finish : ∀ x, a.test x = 0 → goal x (a.result x))
    (step : ∀ x, a.test x ≠ 0 → (a.next x).Ensures
      (fun z => rank z < rank x ∧ ∀ y, goal z y → goal x y)) :
    a.Solves goal rank := by
  have localStep (s t) (h : a.model.step s t) :=
    (Method.ensures_iff _ _).mp (step s h.1) t h.2
  constructor
  · apply a.model.byPreservation
    · rintro s _ ⟨h,rfl⟩
      exact finish s h
    · exact fun s t h => (localStep s t h).2
  · exact a.model.byRank rank fun s t h => (localStep s t h).1

def link (a : OpenIteration R S O) (impl : Method.Reduction R T) : OpenIteration T S O where
  test := a.test
  next x := (a.next x).link impl
  result := a.result

theorem link_refines (a : OpenIteration R S O) (impl : Method.Reduction R T) :
    (a.link impl).model.Refines a.model where
  step := fun _ _ h => ⟨h.1,Method.Returns.link h.2⟩
  returns := fun _ _ h => h

theorem Solves.link {a : OpenIteration R S O} {goal : S → O → Prop}
    {budget : S → Nat} (h : a.Solves goal budget) (impl : Method.Reduction R T) :
    (a.link impl).Solves goal budget :=
  ⟨h.correct.refine (a.link_refines impl), h.duration.refine (a.link_refines impl)⟩

end OpenIteration
end Engine
