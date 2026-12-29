import Engine.Author
open Engine

namespace Window

def update : Transition (ℕ × ℕ × ℕ) := fun key payload prev =>
  (if key = prev.1 ∨ key = prev.2.1 ∨ key = prev.2.2 then 1 else 0,
    (payload, prev.1, prev.2.1))

derive_machine efficient for stream update

theorem afterThree (s : ℕ × ℕ × ℕ) (k₁ k₂ k₃ x₁ x₂ x₃ : ℕ) :
    (update k₃ x₃ (update k₂ x₂ (update k₁ x₁ s).2).2).2 = (x₃, x₂, x₁) :=
  rfl

end Window
