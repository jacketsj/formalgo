import MachineKit.Model

/-! Stateful transactions over a bounded collection. Missing reads return zero.
Missing writes leave the collection unchanged. -/
namespace Engine.Access

abbrev Txn := StateM (Array ℕ)
abbrev Request := ℕ → ℕ → ℕ → Txn ℕ

/-- Increment up to the specified limit, leaving larger inputs unchanged. -/
def advance (limit j : ℕ) : ℕ := if j < limit then j+1 else j

def read (i : ℕ) : Txn ℕ := fun a => (a[i]?.getD 0, a)
def write (i x : ℕ) : Txn Unit := fun a => ((), a.setIfInBounds i x)

def trace (f : Request) (n : ℕ) (a : Array ℕ) : MachineKit.Requests → List ℕ
  | [] => []
  | (i,x)::xs =>
    let (y,b) := (f n i x).run a
    y :: trace f n b xs

def run (f : Request) (p : MachineKit.Input) :=
  trace f p.1 (Array.replicate p.1 0) p.2

def spec (f : Request) : Formalgo.IOSpec MachineKit.Input (List ℕ) :=
  ⟨fun p y => y = run f p⟩

end Engine.Access
