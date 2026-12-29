# Historical integration notes for block-convex flow

> **Superseded as the plan by [WORD_RAM_PLAN.md](../WORD_RAM_PLAN.md) (D73).** Kept as a source reference. Real-RAM parts are retired. Where this file conflicts with the main plan, the main plan wins.

**Earlier plan, retained for source references.** Use [public contracts](PublicResults.md) for the seven current results, [Assembly](Assembly.md) for proof order and [Resume](Resume.md) for assignments. The original funded cut-source task `C-BCClient` is closed. The public machine consumer is tracked separately under `C-BCSpec` and `C-BCInterfaces`.

The release unit is a theorem about one executable solver, its input,
output, probability law and running time. Organize the proofs by the
services their callers need. Machine details belong in the service
implementations and public wrappers.

Use [BlockStatus](BlockStatus.md) for checked declarations,
[TASKS](../TASKS.md) for owners and dependencies, and
[MachineStatus](MachineStatus.md) for max-flow reuse. Board counts
include earlier work and give no completion percentage.

## Release criteria

| Client | What a reader must be able to verify | Existing source theorem |
| --- | --- | --- |
| General, Theorem 1.1 | Directed network, grouped loads, local routine of cost T, interior start, L, ε, δ. On success return a feasible flow and prices satisfying (3). Failure at most R⁻ᵃ. Total work Õ(m k²(k²+T)L/√ε) for nonempty blocks. Keep the explicit surcharge for empty blocks. | [NearLinear](../../../Formalgo/Algorithms/BlockConvexFlow/NearLinear.lean) and [Statement](../../../Formalgo/Algorithms/BlockConvexFlow/Statement.lean) |
| Circuit costs, §8 | Install actual circuits, specialize L to twice the degree bound and set δ to ε/2. Show the price inequality and time in terms of gate count, arity and degree. For j/U inputs under the paper's magnitude and starting-cost bounds, supply the finite program under the [simplified gate and word-size conditions](CircuitWidth.md). | [CircuitProgram](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitProgram.lean) and [CircuitPrecision](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitPrecision.lean) |
| Linear and quadratic edges | Shift lower bounds. Restore the linear constant on return. | [EdgeProgram](../../../Formalgo/Algorithms/BlockConvexFlow/EdgeProgram.lean) |
| Weighted powers | Include preparing sparse overlapping forms and evaluating powers, including repeated operands. | [PowerProgram](../../../Formalgo/Algorithms/BlockConvexFlow/PowerProgram.lean) |
| High powers, Lemma 7.1 | Use the bracket on the root of OPT, charge clipped search calls, tape slices and amplification, and give relative error alone. | [HighGuarantee](../../../Formalgo/Algorithms/BlockConvexFlow/HighGuarantee.lean) |
| Exact integral max flow | Preserve both public theorems and the ordinary graph interface unchanged. | [Statement](../../../Formalgo/Algorithms/MaxFlow/Statement.lean) |

Fix code and public constants before choosing an instance or bit tape.
For oracle inputs require an implementation of the local routine,
including reads and writes. A scalar price alone cannot supply that
code. Keep input size, cost encoding size and precision explicit.
Charge vertex or component handling unless there is a proved bound
in terms of edge count.

## Original proof order

1. **Public client.** Preserve `Valid`, `BlockInstance.Certified`,
   restoration after joining components and the edgeless case.
   Parameterize the tape result over a funded `CutSource`. Apply it
   to the quantized hierarchy. Preserve the original proof. They can have
   different output laws, so transfer the guarantees separately.
2. **One numerical transition.** Establish acceptance at the true
   residual tolerance or separation of a retained ball under explicit
   gradient error. Take zero error for exact calls. Instantiate the
   same rounded ellipsoid controller. In parallel establish the
   sampler, graph and evaluator contracts below.
3. **One stopped trial.** Prove a tick preserves the decoded state,
   accounting for block response, price correction, sparse writes
   and selection. Bound the potential change from each local error.
   Invoke the projected trial theorem and sliced retry composition.
   Charge checks, reset, rejection and exhaustion. Exercise one
   coupled two-coordinate block and a singleton before expanding.
4. **One refinement.** Run trim, hierarchy, job construction, trial,
   residual test and state update on the same stored state. Reserve
   explicit slack for grid errors and prove the stage invariant and
   cost. Require a concrete provider for each executed operation.
5. **One solve.** Apply the scheduled driver, tape law and budget.
   Track primal and price bounds through stage changes. Close exact
   balance and certificate readout, including outward error in finite
   comparisons. Check each failure branch against the same clock.
6. **Public programs.** Build ordinary inputs and read outputs around
   that solve. Specialize local costs once per application. Include
   initialization, cursor movement, allocation, clamping and final
   verification. Prove the width and time for the very same finite
   program. Audit the top-level hypotheses against §§1, 7 and 8.

## Earlier integration snapshot

[The transaction tests](../Ipm/Nonlinear/Words/Runtime/TransactionExamples.lean)
check coupled, singleton and empty blocks, including signed changes,
a rounded-zero incidence and the complete cache, norm and heap.
The table records the earlier work toward a complete numerical solve.

| Boundary | Checked result | Next obligation |
| --- | --- | --- |
| Public client | [quantizedGuarantee](../../../Formalgo/Algorithms/BlockConvexFlow/Quantized.lean) preserves per-tape safety and the risk and bit bounds with integer hierarchy capacities. | Prove the cost and state guarantees for the executed solver. This result uses mathematical arithmetic. |
| Graph call | [Prepare.call and invoke_correct](../Ipm/Nonlinear/Native/Hierarchy/Prepare/Invoke.lean) run the shared hierarchy on original endpoints, split numerators, controls and a resident tape. | Compute numerators and controls from stored data. Apply the returned cursor increment. Charge setup and copying. |
| Circuit call | [rationalCircuitEvaluation](../../../Formalgo/Algorithms/BlockConvexFlow/RationalCircuit.lean) includes preparation from signed ratios, time and numerical accuracy. | Produce the represented ratios and establish their widths at each executed probe. |
| Search region | [family_grouped](../Applications/Circuit/Local/FamilyAt.lean) supplies the mathematical group response at the stored tolerance. | Establish the correspondence of all executed finite probes with [the completed oracle](../Applications/Circuit/Local/Completed.lean), including the search arithmetic. |
| Probe accuracy | [probeAccuracy_bounds](../Ipm/Nonlinear/Cache/Live/Accuracy.lean) splits the allowed error into an absolute and a residual-dependent term at a guarded probe. | Supply this tolerance with a uniform precision schedule. Bound the storage used for scale conversion, division and rounding. |
| Selection and writes | [Setup](../Ipm/Nonlinear/Words/Runtime/Setup.lean) uses one common grid, compact sampler tables and initial cache. [BlockBatch](../Ipm/Nonlinear/Words/Runtime/BlockBatch.lean) derives the price, cache and leaf equations from local aggregates. | [The compiled transaction](../Ipm/Nonlinear/Words/Runtime/GlobalBlockTransaction.lean) now gathers these records. Generate its local answer and charge initial table construction. |
| Retry | [Funded.guarantee](../Ipm/Nonlinear/Words/Runtime/Guarantee.lean) includes resets, residual checks and failures in the source clock. [Family](../Ipm/Nonlinear/Words/Runtime/Driver.lean) transfers the trial law to the adaptive solve. | Supply the block and F estimates, charge both and link the entire stored loop to the machine. |

### Numerical dependencies

1. Take half the available regularity radius as the guard margin.
   Translate the lower-face test and keep the true residual equation.
   Prove every moved load at an evaluated probe is bounded away from zero.
2. Compare the tangent plane at the probe to the stage baseline.
   For the scale `sⱼ = Xⱼ / (α h Rᵢ)` from the block equation,
   bound `|zⱼ-Xⱼ|/sⱼ`, `sⱼ/zⱼ` and the non-cost terms. This gives
   a bound on τ times the probe cost affine in the residual norm.
   Section 8 allows that norm to be large. The cost bound at a
   well-behaved iterate alone leaves these probes uncovered.
3. Use the circuit's weighted absolute derivative error, including
   cancellation. Budget the absolute and relative terms of the
   residual error separately. Use the ω/2 stopping test and the
   retained half ball at tolerance ω/3.
4. Expose the decoded primal and price to
   [GridProjectedTrial](../Rbcd/Scalar/GridProjectedTrial.lean).
   Include caches and tree validity in the invariant. Require the
   per-step error ρ to satisfy Kρ ≤ ζ/16. The retry theorem needs
   an expected fee bound for every live state. Use
   [draw_congr_live](../Ipm/Nonlinear/Cap/Congr.lean) to replace the
   analytical fee with the physical one on reachable states.
5. Verify the clock on that same transition. Charge a block before
   invoking its solver. Include idle selections, early stops, empty
   fuel, failed residual checks and tape movement.

## Where to reuse max flow

| Workstream | Reuse unchanged | Reuse boundary and acceptance check |
| --- | --- | --- |
| C-BCClient, C-BCGraph | [Installed.solveTape](../Ipm/Nonlinear/Tape/Installed/Solve.lean), [graphRegion](../MaxFlow/Bridge/WordInstalled.lean), CMG and repair | Physical split capacities must meet the grid premise. Floor scaled weights, apply quality slack and [WindowReplay](../Ipm/Nonlinear/Native/Hierarchy/WindowReplay.lean). Check family and cursor. Bound actual visits and magnitude independently of the rest of the tape. |
| C-BCSampler | [Storage.sample](../../Engine/FixedGridSampler.lean), natural heap and forest | [SamplerRep](../Impl/Finite/SamplerRep.lean) uses a singleton coordinate map. Prove scaled top and column identities from [arbitrary block tables](../Ipm/Nonlinear/Words/Sampler/Contract.lean). Test repeated keys, zero weights, padding and idle selection. |
| C-BCGrad | [Evaluator contract](../Applications/Circuit/Precision/Physical/Contract.lean), signed grid transfer and division | Apply the full table call and its proved storage bound. Charge rational leaf preparation. Test shared operands, cancellation, large exponent gaps and empty coordinates. |
| C-BCCut | [RoundedSolve](../Rbcd/Ellipsoid/Solver/RoundedSolve.lean), [Monotone](../Rbcd/Ellipsoid/Solver/Monotone.lean) | [ScalarData.F_eq](../Rbcd/Scalar/Data.lean) fixes a single-coordinate barrier formula. Replace that response provider. Derive the precision needed by the gradient test, margin box and cut normal. |
| C-BCTrial | [GridLyap](../Rbcd/Scalar/GridLyap.lean), [projected trial tail](../Rbcd/Scalar/GridProjectedTrial.lean), [retry law](../Ipm/Nonlinear/Cache/Law.lean) | Supply response closeness, price perturbation and sampling error. Prove the total fits the noise allowance. Include all modified arrays in the invariant. |
| C-BCStageRun | [Driver](../Ipm/Nonlinear/Execution/Field/Driver.lean), [balanced exit](../Block/CorrectedExit.lean), [startup](../../../Formalgo/Algorithms/BlockConvexFlow/NativeStartup.lean) | Connect actual refinements and output checks to the public schedule. Reuse the max-flow controller pattern, with the nonlinear stage facts in place of a constant gradient. |
| C-BCIO, C-BCReal, C-BCWord | [Public max-flow pipeline](../MaxFlow/Public/Pipeline.lean), [logarithmic words](../Algo/LogWordFlow.lean) | Reuse graph and tape machinery. Add partition, costs, lower bounds, start and price output. Demonstrate that packed inputs are constructed within the clock. |
| C-BCEdge, C-BCPower, C-BCPublish | Application reductions above | Instantiate the public driver. Audit the final declarations against the mathematical statements and run the max-flow regression. |
