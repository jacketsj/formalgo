import Engine.Automatic

namespace Workshop.Store
open Engine

def goal := Table.spec ([] : List ℕ) (fun _ x xs => x :: xs)
  (fun xs => (xs.map (fun x => x*x)).sum)

theorem correct : MachineKit.Refines (MachineKit.spec (fun _ x old => x*x + old)) goal := by
  apply Table.refines
  · rfl
  · intros; rfl

derive_machine fast from correct
end Workshop.Store
