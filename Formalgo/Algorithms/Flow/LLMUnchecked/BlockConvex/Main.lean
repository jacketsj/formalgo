import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Quantized
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.CircuitEvaluation
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.CircuitDegree
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.CircuitWidth
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.RationalCircuit
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StoredCircuit
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StoredApplications
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StageLoop
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.TrialScale
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StoredEdgeBits
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.CircuitPrecision
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.NativeStartup
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.NativeScalar
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.NearLinear
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.Work
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.CheckAnswer
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.NativeObjective
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.EdgeProgram
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.HighGuarantee
import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordApplications

set_option linter.all false

/-! # Block-convex flow and its applications

Start with `blockConvexFlowInNearLinearWork` in `NearLinear.lean`.
`blockConvexFlowProgram` in `Statement.lean` also allows empty blocks.
The programs for applications are in `CircuitProgram`,
`PowerProgram`, `EdgeProgram` and `HighGuarantee`. The result on fair bits is
`blockConvexFlowWithBits` in `Tape.lean`.
The output law `blockConvexFlow` in `Law.lean` is used by
`linearCost`, `quadraticCost`, `weightedPowers`, `highPowers`,
`circuitCosts` and `circuitFlow`.

`nativeCircuitStartup` computes the scale and numerical schedule.
`nativeScalarCalls` covers the real RAM instructions for arithmetic
requests. `checkCircuitAnswer` runs the final price test on the real RAM.
`circuitPrecision` gives finite value and gradient accuracy and scalar work.
`circuitEvaluationBounds` supplies the evaluator's degree bounds.
`CircuitWidth.wordSize_le_degree` converts a polynomial input metric
bound to a word bound for the given program.
`storedBlockConvexFlow` and `storedCircuitFlow` install integer trial state.
`StoredTape.counted` bounds the fraction of rejecting bit strings.
`StageLoop.Contract` lifts progress, safety, work and bit bounds
for one represented action to the max-flow controller loop.
See `StoredApplications` for the weighted power, edge and scaling results.
All nine public word-RAM theorems (`tCirc`, `tLin`, `tQuad`, `tPow`, `tHigh`,
`tMinCost`, `tSquareOverLinear`, `tKCommodity`, `tKMultiflow`) are published
in `WordApplications.lean` (against `WordSpec.lean`) and audited in
`AlgoFramework/MachineTests/PublicBlockFlow.lean`. -/
