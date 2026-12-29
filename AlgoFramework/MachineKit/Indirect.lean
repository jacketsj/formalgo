import MachineKit.Frame
import MachineKit.Blocks

namespace MachineKit.Portable.Target
open Formalgo Formalgo.Lib.IR

variable {V Op : Type} [Inhabited V] (m : Target V Op)
    {s : NatState} {t : Tape Nat V}

/-- The address computation modifies only the scratch cells. -/
private theorem indirect_exec (h : Represents m.cells s t) (base : Nat) (p : NReg) :
    ∃ z, Represents m.cells s z ∧
      z.read 17 = m.cells.pack (base + (s.reg p + s.reg p)) ∧
      ∀ (i : Instr V Op) (u : Tape Nat V) (next : Nat),
        m.machine.semantics.exec i z = (some true, u) →
        m.Executes (m.indirect base p i next) t u next := by
  let v := s.reg p
  let x := t.write 16 (m.cells.pack base)
  let y := x.write 17 (m.cells.pack (v + v))
  let z := y.write 17 (m.cells.pack (base + (v + v)))
  have hx : Represents m.cells s x := h.scratch 16 base (by decide) (by decide)
  have hy : Represents m.cells s y := hx.scratch 17 (v + v) (by decide) (by decide)
  have hz : Represents m.cells s z := hy.scratch 17 (base + (v + v)) (by decide) (by decide)
  have e₁ : m.machine.semantics.exec
      (.extension (.apply (m.op .add) 17 (regAddr p) (regAddr p))) x = (some true, y) :=
    m.apply .add (v + v + 1) v v (v + v) m.add (by simp [NatBinOp.eval])
      x 17 (regAddr p) (regAddr p) (hx.reg p) (hx.reg p)
  have e₂ : m.machine.semantics.exec
      (.extension (.apply (m.op .add) 17 16 17)) y = (some true, z) :=
    m.apply .add (base + (v + v) + 1) base (v + v) (base + (v + v)) m.add
      (by simp [NatBinOp.eval]) y 17 16 17
      (by simp [y, x, Tape.write]) (by simp [y, Tape.write])
  refine ⟨z, hz, by simp [z, Tape.write, v], ?_⟩
  intro i u next hi
  exact ⟨x, y, z, true, rfl, e₁, e₂, hi, rfl⟩

theorem loadMem (h : Represents m.cells s t) (d p : NReg) :
    ∃ u, m.Executes (m.lower s.pc (.loadMem d p)) t u (s.pc + 1) ∧
      Represents m.cells
        {s with pc := s.pc + 1, reg := Function.update s.reg d (s.mem (s.reg p))} u := by
  obtain ⟨z, hz, addr, exec⟩ := m.indirect_exec h 21 p
  refine ⟨_, ?_, (hz.reg_write d (s.mem (s.reg p))).atPC _⟩
  apply exec (.load (regAddr d) 17) _ (s.pc + 1)
  simp only [RAM.semantics, addr, m.address]
  rw [show z.read (21 + (s.reg p + s.reg p)) =
      m.cells.pack (s.mem (s.reg p)) from hz.mem (s.reg p)]

theorem loadTape (h : Represents m.cells s t) (d p : NReg) :
    ∃ u, m.Executes (m.lower s.pc (.loadTape d p)) t u (s.pc + 1) ∧
      Represents m.cells
        {s with pc := s.pc + 1, reg := Function.update s.reg d (s.tape (s.reg p))} u := by
  obtain ⟨z, hz, addr, exec⟩ := m.indirect_exec h 20 p
  refine ⟨_, ?_, (hz.reg_write d (s.tape (s.reg p))).atPC _⟩
  apply exec (.load (regAddr d) 17) _ (s.pc + 1)
  simp only [RAM.semantics, addr, m.address]
  rw [show z.read (20 + (s.reg p + s.reg p)) =
      m.cells.pack (s.tape (s.reg p)) from hz.tape (s.reg p)]

theorem storeMem (h : Represents m.cells s t) (p r : NReg) :
    ∃ u, m.Executes (m.lower s.pc (.storeMem p r)) t u (s.pc + 1) ∧
      Represents m.cells
        {s with pc := s.pc + 1, mem := Function.update s.mem (s.reg p) (s.reg r)} u := by
  obtain ⟨z, hz, addr, exec⟩ := m.indirect_exec h 21 p
  refine ⟨_, ?_, (hz.mem_write (s.reg p) (s.reg r)).atPC _⟩
  apply exec (.store 17 (regAddr r)) _ (s.pc + 1)
  simp only [RAM.semantics, addr, m.address, hz.reg]
  rfl

theorem storeTape (h : Represents m.cells s t) (p r : NReg) :
    ∃ u, m.Executes (m.lower s.pc (.storeTape p r)) t u (s.pc + 1) ∧
      Represents m.cells
        {s with pc := s.pc + 1, tape := Function.update s.tape (s.reg p) (s.reg r)} u := by
  obtain ⟨z, hz, addr, exec⟩ := m.indirect_exec h 20 p
  refine ⟨_, ?_, (hz.tape_write (s.reg p) (s.reg r)).atPC _⟩
  apply exec (.store 17 (regAddr r)) _ (s.pc + 1)
  simp only [RAM.semantics, addr, m.address, hz.reg]
  rfl

end MachineKit.Portable.Target
