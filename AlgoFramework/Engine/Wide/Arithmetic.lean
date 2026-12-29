import Engine.Wide.Instruction
import Engine.Wide.Bits
import MachineKit.VerifiedRegion

/-! # Arithmetic service for a binary word interpreter

Instruction selection and indirect addressing are separate
from arithmetic. Every physical cell written to persistent
memory must remain a bit, including on malformed operands.
-/
namespace Engine.Wide.VM
open Formalgo.Lib.IR MachineKit.Control

abbrev Args := Nat × Nat × Nat × List Nat × List Nat
abbrev Reply := List Nat × Nat

/-- Operation, literal, width, left and right operands. Only
a conditional branch uses the equality flag. -/
def calculate (op c a b : Nat) : Nat :=
  if op = 0 then c
  else if op = 1 then a+b
  else if op = 2 then a-b
  else if op = 3 then a*b
  else if op = 4 then a/b
  else if op = 5 then if a < b then 1 else 0
  else b

def result (op c L a b : Nat) : Reply :=
  (Bits.encode L (calculate op c a b), if op = 11 ∧ a = b then 1 else 0)

structure Arithmetic where
  out : Args → Reply
  code : VerifiedRegion out
  safe : ∀ x, ∀ v ∈ (out x).1, v ≤ 1
  exact_result : ∀ op c L a b, a < 2^L → b < 2^L →
    (op = 2 → b ≤ a) → calculate op c a b < 2^L →
    out (op,c,L,Bits.encode L a,Bits.encode L b) = result op c L a b
  priced : ∃ K d : Nat, ∀ op c L a b, a < 2^L → b < 2^L →
    (op = 2 → b ≤ a) → calculate op c a b < 2^L →
    code.plan.cost (op,c,L,Bits.encode L a,Bits.encode L b) ≤ K*(L+1)^d

end Engine.Wide.VM
