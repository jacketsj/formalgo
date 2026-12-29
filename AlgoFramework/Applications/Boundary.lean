import Engine.AccessMap

namespace Applications.Boundary
open Engine.Access

def writeLarge : Request := fun _ i _ => do
  write i 65537
  read i

example : run writeLarge (0, [(0,0)]) = [0] := by decide
example : run writeLarge (1, [(0,0),(1,0)]) = [65537,0] := by decide

derive_machine constants for spec writeLarge

def grows : Request := fun _ i _ => do
  let a ← read i
  return a * a

/-- error: unsupported transaction value loaded * loaded -/
#guard_msgs in
derive_machine unsupported for spec grows

def wrong : Formalgo.IOSpec MachineKit.Input (List ℕ) := ⟨fun _ _ => False⟩

@[local machine_frontend Applications.Boundary.wrong]
def invalid : MachineKit.Frontend := fun _ => pure (Lean.mkConst ``constants)

/-- error: Applications.Boundary.invalid returned a theorem about a different specification -/
#guard_msgs in
derive_machine bogus for wrong

end Applications.Boundary
