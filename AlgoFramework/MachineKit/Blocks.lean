import MachineKit.Portable
import Mathlib.Data.Fintype.Prod

/-! One flat instruction becomes a bounded block of real RAM or integer RAM
instructions. Register instructions are padded by self-copies. Only memory
accesses need the full block to form an address. -/
namespace MachineKit.Portable
open Formalgo Formalgo.Lib.IR

variable {V Op : Type} [Inhabited V]

structure Block (V Op : Type) where
  first : Instr V Op
  second : Instr V Op
  third : Instr V Op
  last : Instr V Op
  dest : Bool → Nat

namespace Target
variable (m : Target V Op)

def simple (i : Instr V Op) (next : Bool → Nat) : Block V Op :=
  ⟨.copy 16 16, .copy 16 16, .copy 16 16, i, next⟩

def indirect (base : Nat) (ptr : NReg) (i : Instr V Op) (next : Nat) : Block V Op :=
  ⟨.const 16 (m.cells.pack base),
   .extension (.apply (m.op .add) 17 (regAddr ptr) (regAddr ptr)),
   .extension (.apply (m.op .add) 17 16 17), i, fun _ => next⟩

def lower (pc : Nat) : NatInstr → Block V Op
  | .const d v => simple (.const (regAddr d) (m.cells.pack v)) (fun _ => pc + 1)
  | .copy d s => simple (.copy (regAddr d) (regAddr s)) (fun _ => pc + 1)
  | .bin b d l r =>
    simple (.extension (.apply (m.op b) (regAddr d) (regAddr l) (regAddr r))) (fun _ => pc + 1)
  | .loadMem d p => m.indirect 21 p (.load (regAddr d) 17) (pc + 1)
  | .storeMem p s => m.indirect 21 p (.store 17 (regAddr s)) (pc + 1)
  | .loadTape d p => m.indirect 20 p (.load (regAddr d) 17) (pc + 1)
  | .storeTape p s => m.indirect 20 p (.store 17 (regAddr s)) (pc + 1)
  | .branchEq l r t f =>
    simple (.extension (.equal (regAddr l) (regAddr r))) (fun b => if b then t else f)
  | .jump n => simple (.copy 16 16) (fun _ => n)
  | .halt => simple .halt (fun _ => pc)

abbrev PC (p : NatProg) := Fin (p.length + 1) × Fin 4

def index (p : NatProg) (i : Nat) : Fin (p.length + 1) :=
  ⟨min i p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩

def fetch (p : NatProg) (pc : Fin (p.length + 1)) :=
  m.lower pc.val (p[pc.val]?.getD .halt)

def program (p : NatProg) : Program (PC p) (Instr V Op) Bool where
  init := (index p 0, 0)
  next
    | (i,0), _ => (i,1)
    | (i,1), _ => (i,2)
    | (i,2), _ => (i,3)
    | (i,3), b => (index p ((m.fetch p i).dest b),0)
  instruction
    | (i,0) => (m.fetch p i).first
    | (i,1) => (m.fetch p i).second
    | (i,2) => (m.fetch p i).third
    | (i,3) => (m.fetch p i).last

theorem fetch_eq {p : NatProg} {pc : Nat} {i : NatInstr} (h : p[pc]? = some i) :
    m.fetch p (index p pc) = m.lower pc i := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  simp only [fetch,index,min_eq_left lt.le,h,Option.getD_some]

def Executes (b : Block V Op) (t u : Tape Nat V) (pc : Nat) : Prop :=
  ∃ x y z result,
    m.machine.semantics.exec b.first t = (some true,x) ∧
    m.machine.semantics.exec b.second x = (some true,y) ∧
    m.machine.semantics.exec b.third y = (some true,z) ∧
    m.machine.semantics.exec b.last z = (some result,u) ∧ b.dest result = pc

theorem skip (t : Tape Nat V) :
    m.machine.semantics.exec (.copy 16 16) t = (some true,t) := by
  change (some true, t.write 16 (t.read 16)) = _
  suffices t.write 16 (t.read 16) = t by rw [this]
  cases t with
  | mk f =>
    apply congrArg Tape.mk
    funext i
    by_cases h : i = 16 <;> simp [h]

theorem simple_exec {t u : Tape Nat V} {b : Bool} {i : Instr V Op}
    (h : m.machine.semantics.exec i t = (some b, u)) (next : Bool → Nat) :
    m.Executes (simple i next) t u (next b) :=
  ⟨t,t,t,b,m.skip t,m.skip t,m.skip t,h,rfl⟩

variable {p : NatProg} {pc pc' : Nat} {i : NatInstr} {t u : Tape Nat V}

/-- A single block composes with an arbitrary continuation. -/
theorem advance (h : p[pc]? = some i) (e : m.Executes (m.lower pc i) t u pc') (n : Nat) :
    (m.program p).run m.machine.semantics (n + 4) ⟨(index p pc,0),t⟩ =
    (m.program p).run m.machine.semantics n ⟨(index p pc',0),u⟩ := by
  obtain ⟨x,y,z,b,h₀,h₁,h₂,h₃,hb⟩ := e
  have fetch := m.fetch_eq h
  simp only [Program.run, Program.step, program, fetch, h₀,h₁,h₂,h₃,hb]

theorem stop (h : p[pc]? = some .halt) (t : Tape Nat V) :
    (m.program p).run m.machine.semantics 4 ⟨(index p pc,0),t⟩ =
    .halted ⟨(index p pc,3),t⟩ := by
  have fetch := m.fetch_eq h
  simp only [Program.run, Program.step, program, fetch, lower, simple, m.skip]
  rfl

end Target
end MachineKit.Portable
