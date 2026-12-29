import MachineKit.Frame
import MachineKit.Blocks

namespace MachineKit.Portable.Target
open Formalgo Formalgo.Lib.IR

variable {V Op : Type} [Inhabited V] (m : Target V Op)
    {s : NatState} {t : Tape Nat V}

theorem constant (h : Represents m.cells s t) (d : NReg) (v : Nat) :
    ∃ u, m.Executes (m.lower s.pc (.const d v)) t u (s.pc + 1) ∧
      Represents m.cells {s with pc := s.pc + 1, reg := Function.update s.reg d v} u := by
  refine ⟨_, ?_, (h.reg_write d v).atPC _⟩
  exact m.simple_exec (i := .const (regAddr d) (m.cells.pack v)) (b := true)
    rfl (fun _ => s.pc + 1)

theorem copy (h : Represents m.cells s t) (d r : NReg) :
    ∃ u, m.Executes (m.lower s.pc (.copy d r)) t u (s.pc + 1) ∧
      Represents m.cells {s with pc := s.pc + 1, reg := Function.update s.reg d (s.reg r)} u := by
  refine ⟨_, ?_, (h.reg_write d (s.reg r)).atPC _⟩
  exact m.simple_exec (i := .copy (regAddr d) (regAddr r)) (b := true)
    (by simp only [RAM.semantics, h.reg]) (fun _ => s.pc + 1)

theorem binary (h : Represents m.cells s t) (b : NatBinOp) (d l r : NReg)
    {W v : Nat} (ok : b.toWordOp ∈ m.supports)
    (value : b.eval W (s.reg l) (s.reg r) = some v) :
    ∃ u, m.Executes (m.lower s.pc (.bin b d l r)) t u (s.pc + 1) ∧
      Represents m.cells {s with pc := s.pc + 1, reg := Function.update s.reg d v} u := by
  refine ⟨_, ?_, (h.reg_write d v).atPC _⟩
  exact m.simple_exec (i := .extension (.apply (m.op b) (regAddr d) (regAddr l) (regAddr r)))
    (b := true) (m.apply b W _ _ _ ok value t _ _ _ (h.reg l) (h.reg r)) (fun _ => s.pc + 1)

theorem branch (h : Represents m.cells s t) (l r : NReg) (yes no : Nat) :
    m.Executes (m.lower s.pc (.branchEq l r yes no)) t t
      (if s.reg l = s.reg r then yes else no) := by
  have he := m.simple_exec (i := .extension (.equal (regAddr l) (regAddr r)))
    (t := t) (u := t) (b := decide (s.reg l = s.reg r))
    (m.equal t _ _ _ _ (h.reg l) (h.reg r)) (fun b => if b then yes else no)
  simpa only [lower, decide_eq_true_eq] using he

theorem jump (t : Tape Nat V) (pc next : Nat) :
    m.Executes (m.lower pc (.jump next)) t t next :=
  m.simple_exec (m.skip t) (fun _ => next)

end MachineKit.Portable.Target
