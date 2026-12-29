import BlockFlow.Applications.Circuit.Precision.Physical.Evaluator
import MachineKit.VerifiedWord

set_option linter.all false
/-! # Evaluating represented circuit tables on words

The input contains the precision, scale, cap, output index, input words
and gate table. The answer contains the value and signed gradient.
The clock charges the encoded input and the evaluator's complete plan.
The evaluator receives already encoded leaves. -/
namespace Formalgo.Algorithms.BlockConvexFlow

open BlockFlow.Applications.Circuit.Precision.Physical
open Engine Formalgo Formalgo.Lib.IR MachineKit.Control MachineKit.Portable

theorem circuitEvaluatorOnWords : ∃ C : Nat, (tdWordRAM wordArithmetic).SolvableWithin
    ⟨fun (x : Static) (y : Answer) => y = verifiedEvaluator.run x⟩
    (fun x => C * total verifiedEvaluator.region.plan.cost x) :=
  verifiedEvaluator.region.word

end Formalgo.Algorithms.BlockConvexFlow
