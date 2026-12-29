import Engine.Wide.ArithmeticPrice
import Engine.Wide.BitsMulExact
import Engine.Wide.BitsDivExact

/-! # Complete checked binary arithmetic service

The generic dispatch contract is instantiated with the actual
shift-and-add multiplication and restoring division regions.
Both have quadratic source work on represented fixed-width inputs,
including natural division by zero. -/
namespace Engine.Wide.VM

open Engine MachineKit.Control

noncomputable def mulProvider : BinaryProvider (·*·) where
  out := Bits.mul
  code := Bits.mulRegion
  exact := Bits.mul_exact
  priced := ⟨40,2,by
    intro L a b ha hb hc
    simpa only [Bits.length_encode] using Bits.mulCost (Bits.encode L a,Bits.encode L b)⟩

noncomputable def divProvider : BinaryProvider (·/·) where
  out := Bits.div
  code := Bits.divRegion
  exact := fun L a b ha hb _=>Bits.div_exact L a b ha hb
  priced := ⟨240,2,by
    intro L a b ha hb hc
    have h := Bits.divCost (Bits.encode L a,Bits.encode L b)
    simp only [Bits.length_encode] at h
    calc
      _ ≤ 60*(L+L+1)^2 := h
      _ ≤ 60*(2*(L+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring⟩

/-- The complete small-word implementation of one wide arithmetic
instruction's operation, including malformed-input bit safety. -/
noncomputable def binaryArithmetic : Arithmetic := makeArithmetic mulProvider divProvider

instance : Growth binaryArithmetic.code.plan.cost := binaryArithmetic.code.growth

build_word binaryArithmeticCompiled from
  (Mobile.certificate binaryArithmetic.code.code binaryArithmetic.code.plan.correct)

end Engine.Wide.VM
