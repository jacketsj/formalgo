import Formalgo.Lib.IR.NatRAM
import Engine.Coordinates
import MachineKit.SizeLaws

/-! # Fixed program table for the small-word interpreter

Each instruction uses seven natural cells. The table holds
both successor counters, so branch targets and ordinary
fallthrough use the same dispatch. These cells depend only
on the compiled program, independently of all input data.
-/
namespace Engine.Wide.VM
open Formalgo.Lib.IR MachineKit.Control

/-- Operation, destination, left and right indices, literal,
and the two continuations. -/
abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat

def tag (r : Row) := r.1
def dest (r : Row) := r.2.1
def left (r : Row) := r.2.2.1
def right (r : Row) := r.2.2.2.1
def literal (r : Row) := r.2.2.2.2.1
def yes (r : Row) := r.2.2.2.2.2.1
def no (r : Row) := r.2.2.2.2.2.2

def opcode : NatBinOp → Nat
  | .add => 1
  | .sub => 2
  | .mul => 3
  | .div => 4
  | .less => 5

def row (pc : Nat) : NatInstr → Row
  | .const d c => (0,d,0,0,c,pc+1,pc+1)
  | .bin op d a b => (opcode op,d,a,b,0,pc+1,pc+1)
  | .copy d b => (6,d,0,b,0,pc+1,pc+1)
  | .loadMem d a => (7,d,a,0,0,pc+1,pc+1)
  | .storeMem a b => (8,0,a,b,0,pc+1,pc+1)
  | .loadTape d a => (9,d,a,0,0,pc+1,pc+1)
  | .storeTape a b => (10,0,a,b,0,pc+1,pc+1)
  | .branchEq a b t f => (11,b,a,b,0,t,f)
  | .jump t => (12,0,0,0,0,t,t)
  | .halt => (13,0,0,0,0,pc,pc)

def tableFrom (pc : Nat) : NatProg → List Nat
  | [] => []
  | i::is =>
    let r := row pc i
    tag r :: dest r :: left r :: right r :: literal r :: yes r :: no r :: tableFrom (pc+1) is

def table := tableFrom 0

def fetch (xs : List Nat) (pc : Nat) : Row :=
  let i := 7*pc
  (xs.getD i 0,xs.getD (i+1) 0,xs.getD (i+2) 0,xs.getD (i+3) 0,
    xs.getD (i+4) 0,xs.getD (i+5) 0,xs.getD (i+6) 0)

-- Sketch: Remove one seven-cell record per skipped instruction.
theorem fetch_from (p : NatProg) (k pc : Nat) {i : NatInstr} (h : p[pc]? = some i) :
    fetch (tableFrom k p) pc = row (k+pc) i := by
  induction p generalizing pc k with
  | nil => simp at h
  | cons j js ih =>
    cases pc with
    | zero =>
      obtain rfl := Option.some.inj h
      rfl
    | succ pc =>
      rw [show k+pc.succ = k+1+pc by omega,← ih (k+1) pc h]
      simp only [fetch,tableFrom,List.getD,Nat.mul_succ,Nat.add_assoc]
      rfl

theorem fetch_table {p : NatProg} {pc : Nat} {i : NatInstr} (h : p[pc]? = some i) :
    fetch (table p) pc = row pc i := by
  rw [table,fetch_from p 0 pc h,zero_add]

theorem fetch_scalar {m : Nat} {xs : List Nat} (h : SizeOK m xs)
    (hm : 0 < m) (pc : Nat) :
    yes (fetch xs pc) < m ∧ no (fetch xs pc) < m :=
  ⟨SizeOK.nat_iff.mp (SizeOK.get (i := 7*pc+5) h hm),
    SizeOK.nat_iff.mp (SizeOK.get (i := 7*pc+6) h hm)⟩

end Engine.Wide.VM
