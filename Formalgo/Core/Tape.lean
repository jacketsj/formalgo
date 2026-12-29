import Mathlib.Tactic.TypeStar

/-!
# Tapes
These are more general than standard definitions of 'Tapes',
and can be used to represent arbitrary memory systems
-/

namespace Formalgo

/-- A memory with a cell for each address. -/
structure Tape (Address Value : Type*) where
  /-- The value at a given cell address. -/
  read : Address → Value

/-- Overwrite one cell. -/
def Tape.write {Address Value : Type*} [DecidableEq Address] (tape : Tape Address Value)
    (address : Address) (value : Value) : Tape Address Value :=
  ⟨fun i => if i = address then value else tape.read i⟩

/-- A memory backed by a tape `Tape Address Value` (possibly alongside extra machine state). -/
class TapeMemory (Memory : Type*) (Address Value : outParam Type*) where
  /-- Initial memory holding `tape`. -/
  init : Tape Address Value → Memory
  /-- The underlying tape of `memory`. -/
  tape : Memory → Tape Address Value

instance {Address Value : Type*} : TapeMemory (Tape Address Value) Address Value where
  init := id
  tape := id

end Formalgo
