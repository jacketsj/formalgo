import Formalgo.Core.TDAlgorithm

/-!
# Input channels
Extends a tape-based machine with a `receive` instruction that reads values sequentially from an
external stream `ℕ → Sample` into a cell.
-/

namespace Formalgo

/-- Instructions extended with `receive`, which reads the next value from an external stream into
a cell. -/
inductive Channel.Instruction (Base Address : Type*) where
  /-- An instruction of the underlying machine. -/
  | base (instruction : Base)
  /-- Read the next value from the channel into cell `destination`. -/
  | receive (destination : Address)

/-- A tape paired with a read position in an external channel. -/
structure Channel.Memory (Address Value : Type*) where
  /-- The underlying tape. -/
  tape : Tape Address Value
  /-- Number of values received from the channel so far. -/
  pos : ℕ := 0

instance {Address Value : Type*} :
    TapeMemory (Channel.Memory Address Value) Address Value where
  init tape := ⟨tape, 0⟩
  tape memory := memory.tape

/-- Extend `semantics` on a tape with a `receive` instruction that reads values sequentially from
a stream `ℕ → Sample`, decoded via `decode`, into `destination`. -/
def Semantics.withChannel {Instruction Address Value Sample : Type*} [DecidableEq Address]
    (semantics : Semantics Instruction Bool (Tape Address Value))
    (decode : Sample → Value) :
    MachineFamily (ℕ → Sample)
      (Semantics (Channel.Instruction Instruction Address) Bool (Channel.Memory Address Value)) :=
  ⟨fun stream => {
    exec
      | .base instruction, ⟨tape, pos⟩ =>
        let (outcome, tape) := semantics.exec instruction tape
        (outcome, ⟨tape, pos⟩)
      | .receive destination, ⟨tape, pos⟩ =>
        (some true, ⟨tape.write destination (decode (stream pos)), pos + 1⟩) }⟩

/-- Extend a tape-based TD machine with a `receive` instruction that reads values sequentially from
a stream `ℕ → Sample`, decoded via `decode w` at word size `w`, lifting addresses with
`liftAddress`. -/
def TDMachine.withChannel {Instruction Address Value : ℕ → Type*} {Sample : Type*}
    [∀ w, DecidableEq (Address w)]
    (machine : TDMachine Instruction (fun w => Tape (Address w) (Value w)))
    (liftAddress : ∀ {w w'}, w ≤ w' → Address w → Address w')
    (decode : ∀ w, Sample → Value w) :
    MachineFamily (ℕ → Sample)
      (TDMachine (fun w => Channel.Instruction (Instruction w) (Address w))
        (fun w => Channel.Memory (Address w) (Value w))) :=
  ⟨fun stream => {
    semantics w := ((machine.semantics w).withChannel (decode w)).on stream
    lift h
      | .base instruction => .base (machine.lift h instruction)
      | .receive destination => .receive (liftAddress h destination) }⟩

end Formalgo
