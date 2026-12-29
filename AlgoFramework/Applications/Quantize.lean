import Engine.Author
open Engine

namespace Quantize

def impl : Sweep := fun i s => (i - 1, s.set i (s i / 8))

def P (i : ℕ) (s : Cells) (j y : ℕ) : Prop :=
  i < s.size → if 0 < j ∧ j ≤ i then 8*y ≤ s j ∧ s j ≤ 8*y+7 else y = s j

theorem correct : impl.Ensures P := by
  prove_steps [impl, P]

derive_machine fast from correct.refines

end Quantize
