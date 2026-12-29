import Engine.Blocks
import Engine.Automatic

namespace Workshop.Order
open Engine Formalgo

abbrev swap : Iteration (Nat × Nat) Nat where
  test s := if s.2 < s.1 then 1 else 0
  next s := (s.2, s.1)
  result s := s.1

def spec : IOSpec (Nat × Nat) Nat := ⟨fun s y => y = min s.1 s.2⟩

theorem correct : swap.Solves spec (fun _ => 1) := by
  solve_iteration [spec]

derive_machine fast from correct
derive_machine many from correct.batch

end Workshop.Order
