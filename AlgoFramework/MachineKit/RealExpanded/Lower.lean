import MachineKit.RealExpanded.Layout
import MachineKit.ExactTargets

/-!
# Variable-length instruction lowering to native real fragments

Ordinary natural operations retain the existing exact real target
mapping. Unlike the fixed four-instruction portable lowering, a
natural division executes the checked dyadic quotient loop. The
control graph of each lowered instruction is finite and independent
of operand values.
-/
namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine Engine.NativeReal
open MachineKit.Portable (regAddr reals)

/-- Compute the interleaved address using the first two scratch
cells; then perform the caller's one indirect access. -/
def addressCode (offset : Nat) (p : NReg) : Code :=
  ((((constant 16 (offset:ℝ)).thenDo (binary .add 17 (regAddr p) (regAddr p))).thenDo
    (binary .add 17 17 17)).thenDo (binary .add 17 24 17)).thenDo
      (binary .add 17 17 16)

/-- The lowered binary operation. Only actual natural division uses
a nonconstant-time fragment. -/
noncomputable def binaryCode (op : NatBinOp) (d l r : NReg) : Code :=
  if op = .div then Quotient.code 16 (regAddr l) (regAddr r) (regAddr d)
  else CodeFragment.single (.extension (.apply (reals.op op) (regAddr d) (regAddr l) (regAddr r)))

/-- Instruction fragment including the actual branch test or halt.
The sequencer handles a branch's last Boolean result separately. -/
noncomputable def lower : NatInstr → Code
  | .const d v => constant (regAddr d) (v:ℝ)
  | .copy d s => copy (regAddr d) (regAddr s)
  | .bin op d l r => binaryCode op d l r
  | .loadMem d p => (addressCode 1 p).thenDo (load (regAddr d) 17)
  | .storeMem p s => (addressCode 1 p).thenDo (store 17 (regAddr s))
  | .loadTape d p => (addressCode 0 p).thenDo (load (regAddr d) 17)
  | .storeTape p s => (addressCode 0 p).thenDo (store 17 (regAddr s))
  | .branchEq l r _ _ => CodeFragment.single (equal (regAddr l) (regAddr r))
  | .jump _ => copy 16 16
  | .halt => CodeFragment.single .halt

/-- The exit after each completed fragment; the branch instruction
uses its native comparison result and all other fragments advance
unconditionally or jump to the specified source pc. -/
def destination (pc : Nat) (i : NatInstr) (b : Bool) : Nat :=
  match i with
  | .branchEq _ _ yes no => if b then yes else no
  | .jump n => n
  | .halt => pc
  | _ => pc+1

-- Sketch: Every lowering has a first actual hardware instruction.
-- The quotient routine starts with its six-instruction setup.
theorem lower_hasEntry (i : NatInstr) : (lower i).entry.isSome = true := by
  cases i with
  | bin op d l r => cases op <;> rfl
  | _ => rfl

/-- Uniform bound on the native work of one natural instruction at
a supplied source value cap. -/
def instructionFee (W : Nat) : Nat := 11*Nat.clog 2 W+12

-- Sketch: Double the natural pointer twice, add the protected
-- runtime base, then select the physical channel by its offset.
-- All written cells belong to the two scratch registers.
theorem addressCode_runs {B : Nat} {s : NatState} {t : Memory} (h : Rep B s t)
    (offset : Nat) (p : NReg) :
    ∃ u, (addressCode offset p).Runs sem t u 5 ∧ Rep B s u ∧
      u.read 17 = ((B+4*s.reg p+offset:Nat):ℝ) ∧ PreservesOutside t u (structuralCell B) := by
  let v := s.reg p
  let t₁ := t.write 16 (offset:ℝ)
  let t₂ := t₁.write 17 ((v+v:Nat):ℝ)
  let t₃ := t₂.write 17 ((4*v:Nat):ℝ)
  let t₄ := t₃.write 17 ((B+4*v:Nat):ℝ)
  let u := t₄.write 17 ((B+4*v+offset:Nat):ℝ)
  have h₁ := h.scratch 16 (offset:ℝ) (by decide) (by decide)
  have h₂ := h₁.scratch 17 ((v+v:Nat):ℝ) (by decide) (by decide)
  have h₃ := h₂.scratch 17 ((4*v:Nat):ℝ) (by decide) (by decide)
  have h₄ := h₃.scratch 17 ((B+4*v:Nat):ℝ) (by decide) (by decide)
  have hu := h₄.scratch 17 ((B+4*v+offset:Nat):ℝ) (by decide) (by decide)
  have hr₁ := constant_runs t 16 (offset:ℝ)
  have hr₂ : (binary .add 17 (regAddr p) (regAddr p)).Runs sem t₁ t₂ 1 := by
    have hread : t₁.read (regAddr p) = (v:ℝ) := h₁.reg p
    have hval : evalOp .add (t₁.read (regAddr p)) (t₁.read (regAddr p)) = ((v+v:Nat):ℝ) := by
      rw [hread,Nat.cast_add]
      rfl
    simpa only [t₂,hval] using binary_runs t₁ .add 17 (regAddr p) (regAddr p)
  have hq : t₂.read 17 = ((v+v:Nat):ℝ) := by simp [t₂,Tape.write]
  have hr₃ : (binary .add 17 17 17).Runs sem t₂ t₃ 1 := by
    have he : evalOp .add (t₂.read 17) (t₂.read 17) = ((4*v:Nat):ℝ) := by
      rw [hq]
      push_cast
      simp [evalOp]
      ring
    simpa only [t₃,he] using binary_runs t₂ .add 17 17 17
  have hq' : t₃.read 17 = ((4*v:Nat):ℝ) := by simp [t₃,Tape.write]
  have hbase : t₃.read 24 = (B:ℝ) := h₃.base
  have hr₄ : (binary .add 17 24 17).Runs sem t₃ t₄ 1 := by
    have he : evalOp .add (t₃.read 24) (t₃.read 17) = ((B+4*v:Nat):ℝ) := by
      rw [hbase,hq',Nat.cast_add]
      rfl
    simpa only [t₄,he] using binary_runs t₃ .add 17 24 17
  have hp : t₄.read 16 = (offset:ℝ) := by simp [t₄,t₃,t₂,t₁,Tape.write]
  have hq'' : t₄.read 17 = ((B+4*v:Nat):ℝ) := by simp [t₄,Tape.write]
  have hr₅ : (binary .add 17 17 16).Runs sem t₄ u 1 := by
    have he : evalOp .add (t₄.read 17) (t₄.read 16) = ((B+4*v+offset:Nat):ℝ) := by
      rw [hq'',hp]
      push_cast
      rfl
    simpa only [u,he] using binary_runs t₄ .add 17 17 16
  exact ⟨u,(((hr₁.thenDo hr₂).thenDo hr₃).thenDo hr₄).thenDo hr₅,hu,by simp [u,Tape.write,v],
    structural_trans (structural_trans (structural_trans (structural_trans
      (structural_write B t 16 _ (Or.inl (by decide))) (structural_write B t₁ 17 _ (Or.inl (by decide))))
      (structural_write B t₂ 17 _ (Or.inl (by decide)))) (structural_write B t₃ 17 _ (Or.inl (by decide))))
      (structural_write B t₄ 17 _ (Or.inl (by decide)))⟩

end MachineKit.RealExpanded
