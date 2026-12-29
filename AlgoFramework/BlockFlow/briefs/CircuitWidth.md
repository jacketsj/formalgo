# Finite circuit scope and word size

The finite application is a **variant of §8**, with the same dual guarantee, runtime target and rational data assumptions. Use one explicit bit tape and the existing numerical solver. This change is local to the finite application. The general theorem, real circuit application and other clients keep their previous scope.

## Public statement to prove

Write m = |V| + |E|, K for the number of stored blocks, s for the maximum circuit size, and d for the [maximum formal output degree](../Applications/Circuit/DegreeBound.lean), floored at one. Let N = 2 + m + K + U + s and Rw = max(N,d). The K term covers empty blocks. With the paper's nonempty partition K ≤ m.

| Claim | Current finite target |
| --- | --- |
| Circuit data | Topologically ordered shared DAGs with nonnegative constants, addition, multiplication and division safe at zero. Retain block locality, convexity, j/U data with abs(j) ≤ U² and starting cost ≤ U. Require the maximum formal degree of **all stored gates** to be at most d. |
| Cost and risk | Return feasible flow and prices satisfying C ≤ (1+ε) dual + ε on every success. Keep the time dependence on d, arity, gate count and ε in [§8](paper.txt), including the explicit input charges in [PublicResults](PublicResults.md). Keep amplification and the all-tapes halt bound. |
| General width | O(1 + log Rw) per word for the same compiled program. No polynomial bound on d is required here. |
| Shorter width | For each fixed c, when d ≤ N^c, derive O(1 + log N) for the identical witness. The degree premise is local to this corollary. No runtime degree test or second solver. |

The gate condition allows repeated squaring and repeated operands. Formal degree never decreases along a path to the output. Therefore every gate contributing to an output meets the condition. A high-degree unused gate can violate it. For instance, storing x, x², x⁴ but returning x² gives maximum stored degree four and output degree two. Storing just x and x² suffices. Check both output choices in [Checks](../../../Formalgo/Algorithms/BlockConvexFlow/Checks.lean).

## Which scale controls the solver

Use R = 2Rw for the finite schedule and amplification. For the real circuit client include s and K in the maximum with the mathematical scale. [BlockInstance.R](../Core/Problem.lean) sums the edge scales. It omits s, K and U, so it can be larger or smaller than the relevant client scale. [Valid.problem](../../../Formalgo/Algorithms/BlockConvexFlow/Spec.lean) fixes that sum-based scale via `joinProblem`. A bound on its failure probability cannot simply be relabeled with a larger denominator.

For nonempty input [Valid.problemAtScale and countedAtScale](../../../Formalgo/Algorithms/BlockConvexFlow/TrialScale.lean) now accept pointwise `DataBounds` and original graph size. Instantiate them as follows.

* From the exact j/U data prove capacity ≤ U, positive coefficients and starting margins ≥ 1/U, coefficients ≤ U, ε⁻¹ ≤ U and δ⁻¹ ≤ 2U for δ = ε/2. Include the promised starting cost ≤ U and L = 2d. This proves all pointwise bounds at 2Rw without summing the edges. For larger scales use `DataBounds.mono`. Handle empty input directly.
* Compute schedule, retry counts and reservation at that scale. `countedAtScale` is checked for the installed reference with the corresponding budget. A new rounded implementation still needs [its own progress and counting proof](Assembly.md#one-action-is-the-integration-boundary) and the certified starting cost change in [NumericalPlan](NumericalPlan.md). Test small fixed graphs with increasing U and s, including unused gates and empty blocks.
* The width parameter is Rw. Quantities such as 2 raised to a polylogarithmic precision may exceed polynomial magnitude. Build those within the charged wide arithmetic representation. Keep the public encoding and all native control words within the proved metric bounds.

## What the current implementation actually reserves

[stepScale](../Ipm/Nonlinear/Raw/Budget.lean) contains L = 2d. [trialSteps and numericalBudget](../Ipm/Nonlinear/Tape/TrialRaw.lean) reserve random rows for that horizon. [TDAlgorithm.wordSize](../../../Formalgo/Core/TDAlgorithm.lean) includes the length and largest encoded cell. This is why the general bound includes d. The paper's working-storage argument does not charge an explicit random tape as addressable input. No claim of an error in the paper follows.

## Reusable proof and remaining obligations

1. **Gate bound.** [CircuitDegree](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitDegree.lean) bounds every stored vertex and the output. Given the gate condition, `circuitEvaluationBounds` supplies the three degree and size premises of [rationalCircuitEvaluation](../../../Formalgo/Algorithms/BlockConvexFlow/RationalCircuit.lean). Compute degrees by one topological scan. Charge it and prove agreement with the DAG. The condition is an input hypothesis, never a precomputed machine table.
2. **Actual public encoding.** Use [max-flow Width](../MaxFlow/Public/Width.lean) and [WordMetric](../../Engine/WordMetric.lean). Prove separately that every encoded cell and the total encoding length, including the prescribed tape and headers, fit Rw^k for a uniform k. For length use the full bit budget, ε ≥ 1/U and the explicit cost of all gate lists. For cells use signed parts, positive U and bounds on indices. Then apply `WordMetric.metric_le`. Do not pass degree or precision as unverified advice.
3. **Execution.** Prove compiler growth in the actual input metric, in addition to the upper bound on that metric. In particular, justify d-dependent allocations by a lower bound on the prescribed tape length or a charged representation of the input. Bound intermediate sizes, addresses, time and bit consumption on all branches of the same program. Follow [the direct compiler path](MaxFlowPort.md#publishing-the-compiled-program) when its premises hold. A polynomial space bound does not pay for initialization, so charge actual writes.
4. **Publication.** [CircuitWidth](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitWidth.lean) proves `wordSize_le_degree` and `wordSize_le_polynomial_degree` for any given TD machine and polynomial metric bound. Apply them to the witness from step 3. The constants depend on the fixed machine, metric exponent and, for the corollary, c. The lemmas alone supply neither the encoded metric estimate nor a solver.

## Future strengthening

* To remove the gate condition, supply a charged preprocessor marking vertices reachable backwards from each output and compacting the DAG in topological order. Preserve sharing, operand order, safety, value and gradient. Prove the gate condition for the resulting DAG and use the same evaluator contract.
* To remove d from the width bound for unrestricted degree, prove the stronger metric bound for a suitable realization of the randomness and storage interfaces. With the current full explicit tape this remains open. Streaming would need a formal execution and distribution argument compatible with the public machine model. Keep that work separate from the release and retain the same success predicate and cost accounting.
