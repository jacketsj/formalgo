import Engine.Library.BinaryGcdWord
import Engine.RationalReductionWord

/-! Canonical signed rational reduction and binary gcd regression. The
compiled certificates cover all inputs, including zero denominators.
The examples keep the intended output representation independently
visible and exercise both signs and cancellation. -/

namespace RationalReductionTest
open Engine.RationalWords

#machine_check Engine.Library.BinaryGcd.compiled
#machine_check reduceCompiled

example : reduce ((12, 0), 18) = ((2, 0), 3) := rfl
example : reduce ((2, 44), 30) = ((0, 7), 5) := rfl
example : reduce ((80, 80), 3) = zero := rfl
example : reduce ((0, 12), 0) = zero := rfl
example : reduce (encode (-(15 : ℚ) / 21)) = encode (-(5 : ℚ) / 7) := by
  rw [reduce_encode]
  congr 1
  norm_num

example : Engine.Library.BinaryGcd.algorithm.kernel.Solves
    (fun x y => y = x.1.gcd x.2) Engine.Library.BinaryGcd.work :=
  Engine.Library.BinaryGcd.solves

example : Engine.Library.BinaryGcd.algorithm.cost (84,30) ≤ 4 * 7 + 7 :=
  Engine.Library.BinaryGcd.cost_le_bits (w := 7) (by decide) (by decide)

end RationalReductionTest
