import MachineKit.Derive
open MachineKit Formalgo

namespace Score

def score {α : Type} [Semiring α] (x y : α) : α := (x + y) * (x + y) + x * y

derive_machine realScore for scalar (score (α := ℝ))
derive_machine integerScore for scalar (score (α := ℤ))
derive_machine rowScore for rows (score (α := ℕ))
derive_machine sparseScore for CompilerLab.Sparse.spec (score (α := ℕ))

example : score 2 3 = (31 : ℕ) := by decide

end Score
