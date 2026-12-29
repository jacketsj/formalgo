import Formalgo.Lib.IR.NatRAM

/-! Backend contract for exact natural-valued fragments of a RAM.
The representation of a cell, the permitted arithmetic and the address
interpretation are facts about the target, independent of the client. -/
namespace MachineKit.Portable
open Formalgo Formalgo.Lib.IR

structure Cells (V : Type) [Inhabited V] where
  pack : Nat → V
  unpack : V → Nat
  unpack_pack : ∀ n, unpack (pack n) = n
  blank : default = pack 0

def regAddr (r : NReg) := r.val
def memAddr (i : Nat) := 21 + (i + i)
def tapeAddr (i : Nat) := 20 + (i + i)

structure Target (V Op : Type) [Inhabited V] where
  cells : Cells V
  machine : RAM Nat V (RAM.Arithmetic Nat Op)
  op : NatBinOp → Op
  supports : List WordRAM.Operation
  address : ∀ n, machine.toAddress? (cells.pack n) = some n
  equal : ∀ (t : Tape Nat V) (l r x y : Nat),
    t.read l = cells.pack x → t.read r = cells.pack y →
    machine.extension.exec (.equal l r) t = (some (decide (x = y)), t)
  apply : ∀ (b : NatBinOp) (W x y z : Nat), b.toWordOp ∈ supports →
    b.eval W x y = some z → ∀ (t : Tape Nat V) (d l r : Nat),
    t.read l = cells.pack x → t.read r = cells.pack y →
    machine.extension.exec (.apply (op b) d l r) t = (some true, t.write d (cells.pack z))
  add : WordRAM.Operation.add ∈ supports

variable {V Op : Type} [Inhabited V]

/-- Two scratch cells (16,17) are unconstrained. Interleaving tape and
workspace allows unbounded online allocation without knowing input size. -/
structure Represents (c : Cells V) (s : NatState) (t : Tape Nat V) : Prop where
  reg : ∀ r, t.read (regAddr r) = c.pack (s.reg r)
  mem : ∀ i, t.read (memAddr i) = c.pack (s.mem i)
  tape : ∀ i, t.read (tapeAddr i) = c.pack (s.tape i)

abbrev Instr (V Op : Type) := RAM.Instruction Nat V (RAM.Arithmetic Nat Op)

end MachineKit.Portable
