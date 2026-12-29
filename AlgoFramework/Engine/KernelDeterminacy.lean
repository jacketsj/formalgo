import Engine.Algorithm

/-! Determinacy of the standard deterministic kernel constructors.
An Algorithm's existence certificate alone does not rule out
other results. These compositional tests make determinacy
explicit where an all-run storage invariant requires it. -/
namespace Engine.Kernel

/-- Terminating runs of a deterministic component have the same
output, irrespective of the supplied metered proof. -/
def Determinate {A B : Type} (p : Kernel A B) : Prop :=
  ∀ {x y z i j},p.run x y i → p.run x z j → y=z

namespace Determinate
variable {A B C : Type} {p : Kernel A B} {q : Kernel B C}

theorem act (f : A → B) : Determinate (Kernel.act f) := by
  intro x y z i j h h'
  exact h.1.trans h'.1.symm

theorem thenDo (hp : Determinate p) (hq : Determinate q) : Determinate (p.thenDo q) := by
  intro x y z i j h h'
  obtain ⟨u,_,_,hu,hv,_⟩ := h
  obtain ⟨v,_,_,hu',hv',_⟩ := h'
  rw [hp hu hu'] at hv
  exact hq hv hv'

theorem first (hp : Determinate p) (C : Type) : Determinate (p.first C) := by
  intro x y z i j h h'
  exact Prod.ext (hp h.1 h'.1) (h.2.trans h'.2.symm)

theorem second (hp : Determinate p) (C : Type) : Determinate (p.second C) := by
  intro x y z i j h h'
  exact Prod.ext (h.2.trans h'.2.symm) (hp h.1 h'.1)

theorem branch {q : Kernel A B} (g : A → Prop) (hp : Determinate p) (hq : Determinate q) :
    Determinate (Kernel.branch g p q) := by
  intro x y z i j h h'
  rcases h with ⟨hg,_,hr,_⟩|⟨hg,_,hr,_⟩ <;>
    rcases h' with ⟨hg',_,hr',_⟩|⟨hg',_,hr',_⟩
  · exact hp hr hr'
  · exact False.elim (hg' hg)
  · exact False.elim (hg hg')
  · exact hq hr hr'

-- Sketch: Both finite traces select the same guard, and on a
-- successful iteration determinacy identifies the next state.
theorem loop {p : Kernel A A} (g : A → Prop) (hp : Determinate p) : Determinate (Kernel.loop g p) := by
  intro x y z i j h h'
  induction h generalizing z j with
  | stop hn =>
    cases h' with
    | stop => rfl
    | step h => exact False.elim (hn h)
  | step hg hbody htail ih =>
    cases h' with
    | stop hn => exact False.elim (hn hg)
    | step hg' hbody' htail' =>
      rw [←hp hbody hbody'] at htail'
      exact ih htail'

-- Sketch: Compare any observed run with the existing bounded
-- canonical run of the same deterministic algorithm.
theorem value {f : A → B} (a : Algorithm f) (h : Determinate a.kernel)
    {x : A} {y : B} {i : Nat} (hr : a.kernel.run x y i) : y=f x := by
  obtain ⟨z,_,hz,he,_⟩ := a.correct x
  exact (h hr hz).trans he

end Determinate
end Engine.Kernel
