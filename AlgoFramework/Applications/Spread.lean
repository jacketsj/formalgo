import Engine.Author
open Engine

namespace Spread

def update : Transition (ℕ × ℕ) := fun key payload p =>
  let hi := max payload p.1
  let lo := max (min payload p.1) p.2
  (if key ≤ lo then 1 else 0, (hi, lo))

theorem ordered (key payload : ℕ) (p : ℕ × ℕ) (h : p.2 ≤ p.1) :
    (update key payload p).2.2 ≤ (update key payload p).2.1 := by
  simp only [update]
  exact max_le (le_trans (min_le_right _ _) (le_max_right _ _))
    (le_trans h (le_max_right _ _))

derive_machine efficient for stream update

end Spread
