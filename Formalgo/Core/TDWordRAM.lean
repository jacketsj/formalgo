import Formalgo.Core.Channel
import Formalgo.Core.TDAlgorithm
import Formalgo.Core.WordRAM

/-!
# The transdichotomous (TD) word RAM
Programs for `w`-bit words are lifted to larger words by padding with `0`s. They can depend on
overflow, but not on words having exactly `w` bits.
-/

namespace Formalgo

/-- Pad an instruction for `w`-bit words to larger words. -/
def WordRAM.liftInstruction {w w' : ℕ} {Operation : Type*} (h : w ≤ w') :
    RAM.Instruction (BitVec w) (BitVec w) (RAM.Arithmetic (BitVec w) Operation) →
      RAM.Instruction (BitVec w') (BitVec w') (RAM.Arithmetic (BitVec w') Operation) :=
  .map (·.setWidth' h) (·.setWidth' h) (.map (·.setWidth' h))

/-- TD word RAM with a fixed list of operations. -/
def tdWordRAM (operations : List WordRAM.Operation) :
    TDMachine (fun w => RAM.Instruction (BitVec w) (BitVec w)
      (RAM.Arithmetic (BitVec w) {operation // operation ∈ operations}))
      (fun w => Tape (BitVec w) (BitVec w)) where
  semantics w := (wordRAM w operations).semantics
  lift := WordRAM.liftInstruction

/-- TD word RAM with `<`, `+` and `−`. -/
def TDWordRAM.withAddSub := tdWordRAM [.less, .add, .sub]

/-- TD word RAM with `<`, `+`, `−` and `*`. -/
def TDWordRAM.withMultiplication := tdWordRAM [.less, .add, .sub, .mul]

/-- TD word RAM with `<`, `+`, `−`, `*` and `/`. -/
def TDWordRAM.withDivision := tdWordRAM [.less, .add, .sub, .mul, .div]

/-- TD word RAM with every operation. -/
def TDWordRAM.standard :=
  tdWordRAM [.add, .sub, .mul, .div, .mod, .less, .and, .or, .xor, .shiftLeft, .shiftRight]

/-- Extend a `BitVec`-based TD machine with a `receive` instruction reading a `w`-bit word at
word size `w` from a stream of bit sequences. -/
def TDMachine.withWordChannel {Instruction : ℕ → Type*}
    (machine : TDMachine Instruction (fun w => Tape (BitVec w) (BitVec w))) :=
  machine.withChannel (fun h => (·.setWidth' h)) fun w (bits : ℕ → Bool) =>
    BitVec.ofNat w (Fin.foldr w (fun i acc => 2 * acc + if bits i then 1 else 0) 0)

end Formalgo
