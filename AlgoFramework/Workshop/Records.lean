import Engine.Automatic

namespace Workshop.Records

def yourSpec : Formalgo.IOSpec MachineKit.Input (List ℕ) :=
  Engine.Table.spec ([] : List (ℕ × ℕ)) (fun i x xs => (i, x) :: xs)
    (fun xs => (xs.map (fun p => (p.1 + p.2) * p.2)).sum)

derive_machine fast for yourSpec

end Workshop.Records
