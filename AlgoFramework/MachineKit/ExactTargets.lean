import MachineKit.Portable
import Formalgo.Core.IntegerRAM
import Formalgo.Core.RealRAM

namespace MachineKit.Portable
open Formalgo Formalgo.Lib.IR

abbrev IntegerOp :=
  {op : IntegerRAM.Operation // op ∈ [.less, .add, .sub, .mul, .div]}

abbrev RealOp :=
  {op : RealRAM.Operation // op ∈ [.less, .add, .sub, .mul, .div]}

private def integerOp : NatBinOp → IntegerOp
  | .less => ⟨.less, by simp⟩
  | .add => ⟨.add, by simp⟩
  | .sub => ⟨.sub, by simp⟩
  | .mul => ⟨.mul, by simp⟩
  | .div => ⟨.div, by simp⟩

private def realOp : NatBinOp → RealOp
  | .less => ⟨.less, by simp⟩
  | .add => ⟨.add, by simp⟩
  | .sub => ⟨.sub, by simp⟩
  | .mul => ⟨.mul, by simp⟩
  | .div => ⟨.div, by simp⟩

/-- Naturals are represented exactly by nonnegative integer cells.
Truncating division on these cells agrees with natural division. -/
def integers : Target ℤ IntegerOp where
  cells := {
    pack := fun n => (n : ℤ)
    unpack := Int.toNat
    unpack_pack := by simp
    blank := rfl }
  machine := IntegerRAM.withDivision
  op := integerOp
  supports := [.less, .add, .sub, .mul, .div]
  address := by
    intro n
    simp [IntegerRAM.withDivision, integerRAM]
  equal := by
    intro t l r x y hl hr
    change t.read l = (x : ℤ) at hl
    change t.read r = (y : ℤ) at hr
    simp [IntegerRAM.withDivision, integerRAM, RAM.arithmetic, hl, hr]
  apply := by
    intro b W x y z _ he t d l r hl hr
    change t.read l = (x : ℤ) at hl
    change t.read r = (y : ℤ) at hr
    simp only [IntegerRAM.withDivision, integerRAM, RAM.arithmetic, hl, hr]
    cases b <;> simp only [NatBinOp.eval] at he
    · split at he
      · cases he
        simp [integerOp]
      · contradiction
    · split at he
      · rename_i h
        cases he
        simp [integerOp, Int.natCast_sub h.1]
      · contradiction
    · split at he
      · cases he
        simp [integerOp]
      · contradiction
    · split at he
      · cases he
        simp [integerOp]
      · contradiction
    · split at he
      · cases he
        by_cases h : x < y <;> simp [integerOp, h]
      · contradiction
  add := by simp

/-- Naturals are represented exactly by real cells. Real arithmetic agrees
with natural addition, bounded subtraction, multiplication and comparison.
The supported fragment excludes division. -/
noncomputable def reals : Target ℝ RealOp where
  cells := {
    pack := fun n => (n : ℝ)
    unpack := fun x => ⌊x⌋₊
    unpack_pack := by simp
    blank := by
      change (0 : ℝ) = ((0 : Nat) : ℝ)
      simp }
  machine := RealRAM.withDivision
  op := realOp
  supports := [.less, .add, .sub, .mul]
  address := by
    intro n
    simp [RealRAM.withDivision, realRAM]
  equal := by
    intro t l r x y hl hr
    change t.read l = (x : ℝ) at hl
    change t.read r = (y : ℝ) at hr
    simp [RealRAM.withDivision, realRAM, RAM.arithmetic, hl, hr]
  apply := by
    intro b W x y z hs he t d l r hl hr
    change t.read l = (x : ℝ) at hl
    change t.read r = (y : ℝ) at hr
    simp only [RealRAM.withDivision, realRAM, RAM.arithmetic, hl, hr]
    cases b <;> simp only [NatBinOp.eval] at he
    · split at he
      · cases he
        simp [realOp]
      · contradiction
    · split at he
      · rename_i h
        cases he
        simp [realOp, Nat.cast_sub h.1]
      · contradiction
    · split at he
      · cases he
        simp [realOp]
      · contradiction
    · simp [NatBinOp.toWordOp] at hs
    · split at he
      · cases he
        by_cases h : x < y <;> simp [realOp, h]
      · contradiction
  add := by simp

theorem integers_supported (prog : NatProg) : prog.supported integers.supports := by
  change prog.supported [.less, .add, .sub, .mul, .div]
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro ins _
  cases ins with
  | bin op _ _ _ => cases op <;> simp [NatInstr.supported, NatBinOp.toWordOp]
  | _ => trivial

theorem reals_supported (prog : NatProg)
    (h : ∀ d l r, NatInstr.bin .div d l r ∉ prog) :
    prog.supported reals.supports := by
  change prog.supported [.less, .add, .sub, .mul]
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro ins hi
  cases ins with
  | bin op d l r =>
    cases op with
    | div => exact False.elim (h d l r hi)
    | _ => simp [NatInstr.supported, NatBinOp.toWordOp]
  | _ => trivial

end MachineKit.Portable
