import Engine.Author
open Engine

namespace Replace

def replace : Sweep := fun i s =>
  (i - 1, if 3 ≤ s i ∧ s i ≤ 7 then s.set i 0 else s)

def replacement (i : ℕ) (s : Cells) (j y : ℕ) : Prop :=
  i < s.size → y = if 0 < j ∧ j ≤ i ∧ 3 ≤ s j ∧ s j ≤ 7 then 0 else s j

theorem replace_correct : replace.Ensures replacement := by
  prove_steps [replace, replacement]

derive_machine fast from replace_correct.refines

end Replace
