import MachineKit.Portable

/-! Cell updates preserve the representation of the other regions. -/
namespace MachineKit.Portable.Represents

open Formalgo Formalgo.Lib.IR

variable {V : Type} [Inhabited V] {c : Cells V} {s : NatState} {t : Tape Nat V}

theorem reg_write (h : Represents c s t) (r : NReg) (v : Nat) :
    Represents c {s with reg := Function.update s.reg r v}
      (t.write (regAddr r) (c.pack v)) := by
  constructor
  · intro q
    by_cases he : q = r
    · subst q
      simp [Tape.write]
    · have hn : regAddr q ≠ regAddr r := fun e => he (Fin.ext e)
      simp [Tape.write, hn, he, h.reg q]
  · intro i
    have hn : memAddr i ≠ regAddr r := by
      have := r.isLt
      unfold memAddr regAddr
      omega
    simp [Tape.write, hn, h.mem i]
  · intro i
    have hn : tapeAddr i ≠ regAddr r := by
      have := r.isLt
      unfold tapeAddr regAddr
      omega
    simp [Tape.write, hn, h.tape i]

theorem mem_write (h : Represents c s t) (i v : Nat) :
    Represents c {s with mem := Function.update s.mem i v}
      (t.write (memAddr i) (c.pack v)) := by
  constructor
  · intro r
    have hn : regAddr r ≠ memAddr i := by
      have := r.isLt
      unfold regAddr memAddr
      omega
    simp [Tape.write, hn, h.reg r]
  · intro j
    by_cases he : j = i
    · subst j
      simp [Tape.write]
    · have hn : memAddr j ≠ memAddr i := by
        unfold memAddr
        omega
      simp [Tape.write, hn, he, h.mem j]
  · intro j
    have hn : tapeAddr j ≠ memAddr i := by
      unfold tapeAddr memAddr
      omega
    simp [Tape.write, hn, h.tape j]

theorem tape_write (h : Represents c s t) (i v : Nat) :
    Represents c {s with tape := Function.update s.tape i v}
      (t.write (tapeAddr i) (c.pack v)) := by
  constructor
  · intro r
    have hn : regAddr r ≠ tapeAddr i := by
      have := r.isLt
      unfold regAddr tapeAddr
      omega
    simp [Tape.write, hn, h.reg r]
  · intro j
    have hn : memAddr j ≠ tapeAddr i := by
      unfold memAddr tapeAddr
      omega
    simp [Tape.write, hn, h.mem j]
  · intro j
    by_cases he : j = i
    · subst j
      simp [Tape.write]
    · have hn : tapeAddr j ≠ tapeAddr i := by
        unfold tapeAddr
        omega
      simp [Tape.write, hn, he, h.tape j]

theorem scratch (h : Represents c s t) (i v : Nat) (lo : 16 ≤ i) (hi : i < 20) :
    Represents c s (t.write i (c.pack v)) := by
  constructor
  · intro r
    have hn : regAddr r ≠ i := by
      have := r.isLt
      unfold regAddr
      omega
    simp [Tape.write, hn, h.reg r]
  · intro j
    have hn : memAddr j ≠ i := by
      unfold memAddr
      omega
    simp [Tape.write, hn, h.mem j]
  · intro j
    have hn : tapeAddr j ≠ i := by
      unfold tapeAddr
      omega
    simp [Tape.write, hn, h.tape j]

theorem atPC (h : Represents c s t) (pc : Nat) :
    Represents c {s with pc := pc} t :=
  ⟨h.reg, h.mem, h.tape⟩

end MachineKit.Portable.Represents
