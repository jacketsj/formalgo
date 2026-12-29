import BlockFlow.Gen.BinaryRounding.Words.PassCorrect
import BlockFlow.Gen.BinaryRounding.EulerRound
import Engine.Library.EulerWords.BinaryLoop

/-! Exact full deterministic binary rounding iteration. Each
actual compiled bit receives the same immutable graph and cost
environment and realizes the represented next source numerator.
The public denominator bit count determines the exact number
of such passes. -/

namespace BlockFlow.Gen.BinaryRounding.Words
open Engine Engine.Library Engine.FixedGrid Engine.Library.EulerWords

variable {n m : ℕ} {g : Euler.Input n m} {cost N : Vector ℤ m} {x : BinaryPass.Input}

/-- The full physical binary loop gives the exact source
integer numerator vector for any public bit count. -/
-- Sketch: The source recursion applies one bit before its
-- recursive continuation. The physical iteration has the same
-- order by the exact per-bit representation theorem.
theorem PassRep.bits (h : PassRep x g cost N) (b : ℕ) :
    IntVectorRep (BinaryLoop.output (b,x)) (roundBitsPlan g cost b N).value := by
  induction b generalizing x N with
  | zero => exact h.numerator
  | succ b ih =>
    change IntVectorRep ((BinaryLoop.bit^[b+1]) x).2
      (roundBitsPlan g cost b (roundPassPlan g cost N).value).value
    rw [Function.iterate_succ_apply]
    exact ih h.step

/-- Exact physical binary loop result starting from the
canonical raw view of an integer vector. -/
theorem bits_output (g : Euler.Input n m) (cost N : Vector ℤ m) (b : ℕ) :
    IntVectorRep (BinaryLoop.output (b,passInput g cost N)) (roundBitsPlan g cost b N).value :=
  (passInput_rep g cost N).bits b

end BlockFlow.Gen.BinaryRounding.Words
