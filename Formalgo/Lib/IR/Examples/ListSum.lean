import Formalgo.Lib.IR.Examples.ListSumSource
import Formalgo.Lib.IR.Compile

/-!
# Compiling the list sum example

LLM-generated; not checked by a human.

The source proof imports only the specification and notation modules.
-/

namespace Formalgo.Lib.IR.Examples.ListSum

/-- List sum is solvable in linear time with comparison, addition, and subtraction. -/
theorem solvableWithin :
    ∃ C, (tdWordRAM [.less, .add, .sub]).SolvableWithin spec
      (fun xs => C * (xs.length + 1)) := by
  obtain ⟨C, hC⟩ := AlgoIR.solvableWithin_of_exec_noMulDiv prog prog_wf prog_noMulDiv spec
    valueBound stepBound (by intro xs; simp [valueBound]) polynomial_bounds realizes
  refine ⟨5 * C, ?_⟩
  convert hC using 1
  funext xs
  simp only [stepBound, encode_list, List.length_cons]
  rw [show 4 * xs.length + 3 + (xs.length + 1) + 1 = 5 * (xs.length + 1) by omega,
    ← Nat.mul_assoc, Nat.mul_comm C 5]

end Formalgo.Lib.IR.Examples.ListSum
