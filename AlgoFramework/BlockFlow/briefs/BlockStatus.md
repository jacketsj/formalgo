# Block-convex flow

> **Word-RAM formalization complete (D73).** All nine public word-RAM theorems are published in
> [WordApplications](../../../Formalgo/Algorithms/BlockConvexFlow/WordApplications.lean) and audited
> in [PublicBlockFlow](../../MachineTests/PublicBlockFlow.lean) (`#print axioms` shows
> `[propext, Classical.choice, Quot.sound]` only; `#machine_check` passes on all nine `tdWordRAM`
> witnesses; both exact max-flow theorems in
> [MaxFlow/Statement](../../../Formalgo/Algorithms/MaxFlow/Statement.lean) remain unchanged and pass
> [PublicMaxFlow](../../MachineTests/PublicMaxFlow.lean)).

The branch `block-convex-flow` starts at the checked public
[max-flow program](MachineStatus.md) in `fe22bdd1`. The goal is
Theorem 1.1 of the [paper](../../../ref/block-convex-flow.pdf),
including Õ(m L k² (k² + T) / √ε) randomized real RAM operations.

The [delivery plan](Delivery.md) tracks the full proof. See [current work](Resume.md) for the highest checked consumers, remaining premises and build commands.
Use [public contracts](PublicResults.md) for release conditions and [Assembly](Assembly.md) for their proofs. [Earlier integration notes](Completion.md) preserve the original source references.

## Public theorems

Run `lake build Formalgo.Algorithms.BlockConvexFlow.Checks BlockFlow.Block.Checks MachineTests.PublicMaxFlow MachineTests.NativeRealRegisterProgram MachineTests.BlockCircuit MachineTests.RationalCircuit BlockFlow.Ipm.Nonlinear.Words.Runtime.Examples BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionExamples BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentTickWords BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.TightSolve BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentBoundedAnswer`
from the repository root. [Checks](../../../Formalgo/Algorithms/BlockConvexFlow/Checks.lean) audits the
dependencies of the public declarations. Examples cover parallel arcs
with lower bounds, boundary competitors, a shared cost across disconnected
components and the edgeless case.

| Start here | Guarantee |
| --- | --- |
| [CircuitDegree](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitDegree.lean) and [CircuitWidth](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitWidth.lean) | Gate bounds for the evaluator and two conditional word-size estimates for a given TD program. The [finite variant](CircuitWidth.md) still needs its actual encoded metric bound and complete execution. |
| [StageLoop](../../../Formalgo/Algorithms/BlockConvexFlow/StageLoop.lean) | The max-flow metered loop lifts one represented action to all-tape safety, work, bit and rejection bounds. The step implementation and its physical price remain open. |
| [TapeCount](../../../Formalgo/Algorithms/BlockConvexFlow/TapeCount.lean) | Counts rejecting strings for the stored general and circuit laws using the max-flow count theorem. Transfer to a physical program requires its rejection implication on prescribed tapes or its own probability proof. |
| [StoredBits](../../../Formalgo/Algorithms/BlockConvexFlow/StoredBits.lean) | General and circuit solvers consume one Boolean tape. Every success satisfies the dual inequality and compares to any feasible flow. The code still uses mathematical arithmetic for the outer stages and local search. |
| [StoredEdgeBits](../../../Formalgo/Algorithms/BlockConvexFlow/StoredEdgeBits.lean) | The same tape guarantee for overlapping weighted powers and linear and quadratic edge costs. |
| [StoredApplications](../../../Formalgo/Algorithms/BlockConvexFlow/StoredApplications.lean) | The high-power search has a purely relative error bound for the stored solver law. |
| [NearLinear](../../../Formalgo/Algorithms/BlockConvexFlow/NearLinear.lean) | `blockConvexFlowInNearLinearWork` bounds all random bits plus arithmetic requests by one Õ(m L k² (k² + T) / √ε) allowance if each block contains a group. The certificate includes the dual inequality. |
| [Quantized](../../../Formalgo/Algorithms/BlockConvexFlow/Quantized.lean) | `quantizedGuarantee` uses integer capacities for the hierarchy. The bit budget and failure bound are unchanged. Every successful return on any tape certifies the original flow and price inequalities. |
| [RationalCircuit](../../../Formalgo/Algorithms/BlockConvexFlow/RationalCircuit.lean) | `rationalCircuitEvaluation` includes normalization of signed rational inputs and gate literals. It bounds the word-RAM time, value error and weighted derivative error of one program. |
| [CircuitEvaluation](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitEvaluation.lean) | `circuitEvaluation` proves the value and gradient accuracy and total time of one word RAM program on represented leaves. |
| [FieldProgram](../../../Formalgo/Algorithms/BlockConvexFlow/FieldProgram.lean) | `fieldProgram_eq` and `fieldProgram_law` identify the arithmetic program and its output distribution. |
| [PowerProgram](../../../Formalgo/Algorithms/BlockConvexFlow/PowerProgram.lean) | `powerProgram_guarantee` includes sparse setup and charges repeated squaring. |
| [EdgeProgram](../../../Formalgo/Algorithms/BlockConvexFlow/EdgeProgram.lean) | `linearProgram_guarantee` and `quadraticProgram_guarantee` use local prices 72 and 82 respectively. |
| [HighGuarantee](../../../Formalgo/Algorithms/BlockConvexFlow/HighGuarantee.lean) | `PowerInput.highPowersProgram` gives purely relative accuracy, field work, tape and call counts with fixed constants for inputs having at most max(2,m)ᵇ calls. |
| [HighProgram](../../../Formalgo/Algorithms/BlockConvexFlow/HighProgram.lean) | `PowerInput.highProgram_almost` proves relative accuracy with fresh fair tapes. `highProgram_work` and `highProgram_randomness` count all trials for a given amplified risk exponent. The iteration and tape sizes are public schedules. |
| [Spec](../../../Formalgo/Algorithms/BlockConvexFlow/Spec.lean) and [Statement](../../../Formalgo/Algorithms/BlockConvexFlow/Statement.lean) | `blockConvexFlowProgram` bounds scalar work and bits on every prescribed tape. It bounds failure by max(2,R)⁻ᵃ. Every success returns an interior flow and prices. The computed lower bound is at most OPT and the cost is at most (1+ε) times that bound plus δ. |
| [Program](../../../Formalgo/Algorithms/BlockConvexFlow/Program.lean) and [Law](../../../Formalgo/Algorithms/BlockConvexFlow/Law.lean) | `program_eq` identifies the answer and bits consumed on each tape. `program_law` identifies the output distribution with `solve`, used by the applications. |
| [CircuitProgram](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitProgram.lean) | `circuitProgram_guarantee` bounds preparation, scalar work and failure and compares the answer against every feasible flow. |
| [Tape](../../../Formalgo/Algorithms/BlockConvexFlow/Tape.lean) | `blockConvexFlowWithBits` accepts a list of Booleans. It bounds the number of bits read, certifies every answer and bounds rejection for independent fair bits. |
| [Randomness](../../../Formalgo/Algorithms/BlockConvexFlow/Randomness.lean) | `blockRandomBits` bounds the entire tape by Õ(m k L / √ε) when K ≤ m and keeps an extra logarithmic factor in K otherwise. |
| [Arithmetic](../../../Formalgo/Algorithms/BlockConvexFlow/Arithmetic.lean) and [Refinements](../../../Formalgo/Algorithms/BlockConvexFlow/Refinements.lean) | `withCosts_eq` gives pointwise equality with the tape solver. `blockRefinementWork` prices the numerical method on every tape. |
| [CircuitWork](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitWork.lean) | `circuitRefinementWork` instantiates the numerical method with the prepared forward and reverse passes. The local price is at most 26 times the maximum circuit size plus the arity and 8. |
| [Work](../../../Formalgo/Algorithms/BlockConvexFlow/Work.lean) | `blockResponseWork` bounds the total allowance for rounded block responses on every path, including every retry. Projecting out the record recovers the solver distribution. |
| [Powers](../../../Formalgo/Algorithms/BlockConvexFlow/Powers.lean) | `weightedPowers` handles overlapping nonnegative linear forms of group loads raised to the same positive integer power. |
| [EdgeCosts](../../../Formalgo/Algorithms/BlockConvexFlow/EdgeCosts.lean) | `linearCost` restores the constant term from nonzero lower bounds. `quadraticCost` uses shifted flows. |
| [HighPowers](../../../Formalgo/Algorithms/BlockConvexFlow/HighPowers.lean) | `highPowers` gives purely relative error from a supplied bracket for the p-th root of OPT. Adaptive calls use the linear tangent continuation of the power above one. |
| [Circuits](../../../Formalgo/Algorithms/BlockConvexFlow/Circuits.lean) | `circuitCosts` compares against every feasible competitor. `circuitFlow` gives the price guarantee of §8 using curvature twice the maximum degree. |

## Proof route

1. [Curvature](../Gen/Curvature/General.lean) allows C¹ interior costs with finitely
   many exceptional points on each positive segment. The bound on the
   smooth pieces is equivalent to the formulation in the paper.
   [Problem](../Core/Problem.lean) fixes the group loads and balance
   equations. [Components](../Block/Components/Instance.lean) joins one
   vertex per weak component, using the supplied flow to set demands.
   Every block keeps its original arguments. Pulling back prices
   preserves every edge difference.
2. [Capped](../Block/Capped.lean) combines the adaptive hierarchy and
   the [rounded response solver](../Ipm/Nonlinear/Cap/Backend.lean).
   [Work](../Ipm/Nonlinear/Work/Price.lean) sums the per-attempt caps.
   [Response](../Ipm/Nonlinear/Work/Response.lean) prices a single call
   with a local gradient provider and a bounded scalar service.
3. [Solve](../Ipm/Nonlinear/Concrete/Solve.lean) uses an explicit
   forest correction and a certificate test at every objective stage.
   [Certificate](../Block/Certificate.lean) proves soundness independently
   of the algorithm. [Statement](../Block/Statement.lean) also proves
   strong duality.
4. [Reverse](../Applications/Circuit/Reverse/Service.lean) charges a
   forward and reverse pass through a circuit with shared operands.

## Scope of the work estimate

[Raw](../Ipm/Nonlinear/Raw/Run.lean) uses arithmetic guards, so the
program can run even when a sampled hierarchy misses its quality
guarantee. [Installed](../Ipm/Nonlinear/Tape/Installed/Public.lean)
draws local hierarchy signs and numerical trials from the same tape.
[TotalBound](../Ipm/Nonlinear/Tape/Installed/TotalBound.lean) accounts for every adaptive draw.
[Parameters](../Ipm/Nonlinear/Parameters/Rounded.lean) supplies
dyadic choices for both the guarded and certified refinement.

[Solve](../Ipm/Nonlinear/Execution/Solve.lean) starts with the input
arrays and cost routines, computes a scale, sets up the sampler and
runs the guarded numerical driver through the final certificate test.
[Total](../Ipm/Nonlinear/Execution/Total.lean) gives one bound for this
composition. With k at least one, T the local value and gradient price,
and K the number of declared blocks, the bound is

    Õ((m k² (k² + T) + K (1 + T)) L / √ε).

When each block has a group, K ≤ m and the first term absorbs the
second. With more blocks the statement includes a log factor in K.
The constants and the log exponent may depend on the failure exponent.

The Lean term `Within` charges the scalar requests of an
`Engine.Method`. The general result requires a uniform bound on
each value and gradient callback. The price is independent of the
two regularizer operations, which rules out calling those operations
in the supplied routines. The driver computes the precision from
the starting data. [Grid rounding](../Ipm/Nonlinear/Execution/Hierarchy/Charged.lean)
uses a bounded comparison search. The [field compiler](../Ipm/Nonlinear/Execution/Field/Basic.lean)
implements the regularizer and its inverse and restricts the question
type to constants, arithmetic, absolute value and comparison.

## Machine coverage

[NativeScalar](../../../Formalgo/Algorithms/BlockConvexFlow/NativeScalar.lean)
proves `nativeScalarCalls` for every tape of the prescribed length.
The [service](../Ipm/Nonlinear/Native/Scalar/Service.lean) reads a
tag, two operands and a precision. It implements all nine operations
in a 17-cell window, preserving the left operand and precision.
The [regularizer](../Ipm/Nonlinear/Native/Kernel/Evaluate.lean) and
its inverse bisect the range and recover trial powers by repeated
squaring. Dispatch and evaluation together take at most three times
the arithmetic allowance summed over all calls. The caller places
operands and literals and invokes the routine.

[NativePrice](../../../Formalgo/Algorithms/BlockConvexFlow/NativePrice.lean)
and [CheckAnswer](../../../Formalgo/Algorithms/BlockConvexFlow/CheckAnswer.lean)
give standard `Outputs` and `HaltsWithin` theorems. Every successful
answer from the circuit solver passes the price test. It returns
the computed objective, lower bound and zero rejection flag within
117m + 30J + 189s + 32 instructions. The test assumes interior
feasibility, which the solver proves separately.

[NativeObjective](../../../Formalgo/Algorithms/BlockConvexFlow/NativeObjective.lean)
states a real RAM result for evaluating the whole objective and
its gradient with respect to the group loads. Its input contains
the edge columns and a packed program for the sum circuit. With
s = 1 + K + the sum of circuit sizes, the instruction bound is
31m + 30J + 189s + 7. This includes clearing the load bank, indirect
reads and writes, all loop tests, and the forward and reverse
passes. The [register tests](../../MachineTests/NativeRealRegisterProgram.lean)
exercise a repeated operand. The [structural compiler](../../MachineKit/RealExpanded/Certificate.lean)
supports natural control programs while preserving real payloads.
[Invoke](../../MachineKit/RealExpanded/Invoke.lean) provides the packet
interface, output reserve and cleanup for repeated calls.
[NativeStartup](../../../Formalgo/Algorithms/BlockConvexFlow/NativeStartup.lean)
computes the objective, scale, derived controls, trial count and
regularizer precision. Its standard real RAM input includes the width,
joined vertex count and packed aggregate circuit. There is no
connectedness assumption. It requires at least one edge.

[TrialSelect](../Ipm/Nonlinear/Native/Sampler/TrialSelect.lean) consumes
the trial bits and uses a two-level sampler in physical memory.
[Add](../Ipm/Nonlinear/Native/SparseRow/Add.lean) and
[Dot](../Ipm/Nonlinear/Native/SparseRow/Dot.lean) charge each stored
entry, including repeated keys. [Price](../Ipm/Nonlinear/Native/Patch/Price.lean)
computes a price from a loaded row, updates both sampler weights in the
heap and leaves the changed entries in registers.

[CircuitPrecision](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitPrecision.lean)
covers a finite circuit's scalar work given represented leaves. If
R bounds gate count and each degree, 2ᵇ ≥ 512 R⁴/ε suffices for
value error εC(x) and derivative error εC(x)/xⱼ at each positive
input. [CircuitEvaluation](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitEvaluation.lean)
applies that guarantee to the same program checked by
[BlockCircuit](../../MachineTests/BlockCircuit.lean). For n gates and
J coordinates the serialized input has 6n + 3J + 6 words. The time
including the input is O((n+J+1)(b+log R+1)). The caller supplies
the encoded gates and rounded leaves with an exponent bound E.
The storage cap follows from those leaves and the degree bounds.
The [rational evaluator](../../../Formalgo/Algorithms/BlockConvexFlow/RationalCircuit.lean)
accepts numerator parts and denominators up to 2ᵂ. Its input length
is still 6n + 3J + 6. The time is O((n+J+1)(b+W+log R+1)).
[Local.rational_live](../Applications/Circuit/Local/Rational.lean)
uses its gradient for a guarded response when the moved coordinates
have the supplied rational representations.

[Funded.guarantee](../Ipm/Nonlinear/Words/Runtime/Guarantee.lean)
bounds the source work, proves every returned state satisfies the
true residual tolerance, and bounds failure by 4⁻ʳ after 2r attempts.
[Installed](../Ipm/Nonlinear/Words/Runtime/Program.lean) records the
input, table, block and residual obligations. The source clock charges
the actual selector, scatter, price, reset and comparison plans. The
caller supplies the cost of the block payload and residual estimates.
[Examples](../Ipm/Nonlinear/Words/Runtime/Examples.lean) checks the
packed loop with singleton and coupled sparse payloads, the exact stop
threshold, exhausted fuel and idle draws. Separate word RAM regions cover
[selection](../Ipm/Nonlinear/Words/CappedSelect.lean),
[vector writes](../Ipm/Nonlinear/Words/Update/Word.lean) and
[reset](../Ipm/Nonlinear/Words/Runtime/Reset.lean).
Reset takes the initial column weights and top masses as inputs.

[callApprox_of_grouped](../Ipm/Nonlinear/Cache/Live/Response.lean)
uses the guarded solver with an explicit local derivative tolerance.
Its hypotheses include represented source data, live cache records,
local curvature and a weighted error bound on each interior probe.
[Prediction](../Ipm/Nonlinear/Words/Runtime/Prediction.lean) bounds
price errors using cached dot products for general block dimensions.

[Family.sound and Family.almost](../Ipm/Nonlinear/Words/Runtime/Driver.lean)
transfer a family of installed stored trials to the adaptive driver.
[CallSetup](../Ipm/Nonlinear/Words/Runtime/CallSetup.lean) isolates
the remaining response, block update and F evaluation requirements.
The [circuit response](../Applications/Circuit/Local/FamilyAt.lean)
uses a mathematical completion on arbitrary real queries. Its
[packet agreement](../Applications/Circuit/Local/Completed.lean)
applies separately to each represented query.
[CombinedWords](../Ipm/Nonlinear/Words/Runtime/CombinedWords.lean)
compiles both residual scans on a supplied array of F estimates.
[AggregateWords](../Ipm/Nonlinear/Words/Runtime/AggregateWords.lean)
compiles a price correction from the signed block change and rate.
These regions have separate machine checks. The surrounding adaptive
driver still uses mathematical stage and graph operations.

[BoundedAnswer.word](../Ipm/Nonlinear/Words/Runtime/ResidentBoundedAnswer.lean)
compiles repeated updates with a verified local answer routine. Its size proof includes
malformed inputs. [TightSolve](../Rbcd/Ellipsoid/Solver/Regrid/TightSolve.lean)
proves arithmetic work and correctness of a projected search assuming the domain,
gradient and projection contracts. Supplying the physical local routine and its
runtime cost data remains open.

The full solver still needs physical storage, indexing and control
proofs for the same execution. Pure data manipulation in continuations
has no automatic charge. Construction of a packed native circuit
stream is outside the native evaluator's execution bound. The circuit
word RAM result also needs finite-precision evaluation throughout
the driver. See the [board](../TASKS.md).
