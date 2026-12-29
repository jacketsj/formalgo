import Engine.Author
open Engine

namespace Clamp

def clamp : Sweep := fun i s =>
  (i - 1, if s i > 9 then s.set i 9 else s)

def clampSpec (i : ℕ) (s : Cells) (j y : ℕ) : Prop :=
  i < s.size → y = if 1 ≤ j ∧ j ≤ i then min (s j) 9 else s j

theorem clamp_correct : clamp.Ensures clampSpec := by
  prove_steps [clamp, clampSpec]

derive_machine clampMachine from clamp_correct.refines

end Clamp
