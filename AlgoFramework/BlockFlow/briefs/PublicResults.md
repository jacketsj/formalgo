# Public contracts and application proofs

> **Superseded as the plan by [WORD_RAM_PLAN.md](../WORD_RAM_PLAN.md) (D73).** Kept as a source reference. Real-RAM parts are retired. Where this file conflicts with the main plan, the main plan wins.

These are proposed release interfaces. See [BlockStatus](BlockStatus.md) for the checked arithmetic and tape results. Preserve their names. Index the machine statements from [Main](../../../Formalgo/Algorithms/BlockConvexFlow/Main.lean) and give them a short public entry file under `Formalgo/Algorithms/BlockConvexFlow`. Suggested name `MachineStatement.lean`.

## One public specification

Follow [ShortestPaths](../../../Formalgo/Algorithms/ShortestPaths/Statement.lean) for Formalgo `IOSpec` and [MaxFlow](../../../Formalgo/Algorithms/MaxFlow/Spec.lean) for randomized trials. Keep the specification independent of the implementation.

| Public field | Representation and obligation |
| --- | --- |
| Network | Reuse [Network, Partition and Interior](../Applications/Network.lean). Encode vertex count, ordered directed edges, bounds, demands, start, positive coefficients, group identifiers, group-to-block map, block count and accuracies. Preserve parallel edges, loops and isolated vertices. Adjacency alone loses per-edge identity. Use existing pair and list codecs and prove injectivity as for `Trial.data`. |
| General costs | Fix code uniformly over instances with a specified cost-data encoding. Given a block identifier and positive local coordinates the routine returns value and gradient within T including memory access and preserves caller data. Supply curvature L and the assumptions of [Valid](../../../Formalgo/Algorithms/BlockConvexFlow/Spec.lean). No free start-up bounds, precomputed answers, trace or graph-dependent code. |
| Concrete costs | Encode gates, weighted rows or edge coefficients. Derive offsets, counts, degrees and widths. The finite theorem uses signed j/U, abs(j) ≤ U², positive U and starting cost ≤ U, including the stated representation of ε. |
| Randomness | Fix budget b(x) before the tape. Count exceptional strings on exactly b(x) fair bits via [TapeCount](../../../Formalgo/Algorithms/BlockConvexFlow/TapeCount.lean). Prove every actual rejection falls in that set. No test can read a proof of correctness or exceptional-set membership. |
| Output | Rejection flag or success with flows and prices in original order. Decode finite answers with explicit signs and scales. Prove lengths, exact balance, box membership and (3). Allow rejection only on exceptional tapes. Require the claimed certificate on every success. |

The trial record holds serializable fields and a tape. Fix the evaluator's interpretation once and derive `BlockInstance` from those fields. Two arbitrary Lean cost functions cannot be recovered from identical graph data. When using [Domain.ofInjective](../../Engine/Domain.lean) supply an inhabited raw packet type, restricting correctness to valid inputs, or a proved valid default for a subtype. Charge all computed offsets, prepared views, component joins and restoration.

For each exponent a, produce constants for time and bits, a predicate bad and an actual machine. Use the [client scale](CircuitWidth.md#which-scale-controls-the-solver) for circuit clients. Prove b(x) ≤ time(x), mass(bad,x) ≤ max(2,R(x))⁻ᵃ and the following conclusions.

* General and real applications use `RealRAM.withDivision.semantics.SolvableWithin`. Concrete clients discharge the cost-code premise.
* Finite circuit results use `(tdWordRAM [.less, .add, .sub, .mul, .div]).SolvableWithin` and an explicit finite-control `TDAlgorithm` witnessing `Solves`, `HaltsWithin` and `wordSize`. Obtain both statements from the stronger witness. Require every stored gate degree ≤ the maximum output degree d for this client. Include d in the logarithmic width bound, and remove it for polynomial d as a corollary.
* Display the time formula and scale parameters. M = |V| + |E| for paper time. In Lean `I.m` counts edges. Charge vertex processing and input length and prove absorption. Keep the explicit empty-block term as in [sizeFactor](../../../Formalgo/Algorithms/BlockConvexFlow/Statement.lean). Use the occupied-block convention for the paper corollary.
* General success gives C ≤ (1+ε) lower + δ and lower ≤ dual ≤ OPT. The circuit corollary gives C ≤ (1+ε) dual + ε. Edge and weighted results compare against every feasible competitor, including boundary flows. High powers require a high-probability relative guarantee. The start used on a failed query does not certify all tapes.

## Application composition

Prove one transport lemma for a verified preprocessor, solver and postprocessor. The preprocessor constructs a valid core instance and maps feasible flows in both directions. The postprocessor relates the original objective to the core certificate. Transfer the tape law and sum the three physical costs. Use this lemma for the single-call cases. High powers wrap it in the existing adaptive search.

| Client | Existing proof | Physical adapter, estimate and test |
| --- | --- | --- |
| General | [Certificate](../Block/Certificate.lean), [restoration](../../../Formalgo/Algorithms/BlockConvexFlow/Restore.lean) | Preprocess and restore once. Prove Õ(M L k²(k²+T)/√ε). Test no edges, shared costs across components and nonzero lower bounds. |
| Real circuit | [circuitFlow](../../../Formalgo/Algorithms/BlockConvexFlow/Circuits.lean), [circuitProgram_guarantee](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitProgram.lean) | Install forward and reverse code. Require convexity and safe division at zero. Use L = 2dmax, T = O(smax + k), δ = ε/2. Charge gate scans. Derive Õ(M dmax k²(k²+smax)/√ε). Test repeated operands, zero gates and shared nodes. |
| Finite circuit | [rationalCircuitEvaluation](../../../Formalgo/Algorithms/BlockConvexFlow/RationalCircuit.lean), [moved probes](../Applications/Circuit/Local/Completed.lean) | Use exact decoded rationals, uniform precision and outward rounding. Use the [finite scope and word-size corollary](CircuitWidth.md). Test cancellation, mixed exponents, large degree and unused gates. |
| Weighted powers | [Weights.compare](../Applications/Energy.lean), [Power.Services](../Applications/Power/Services.lean) | For r rows per block evaluate totals, repeated squares and gradient contributions. Charge encoded coefficients and indexing. L = p, scalar fee ≤ 30(r+1)(k+bits(p)+1). Prove the physical price. Test zero and overlapping rows. |
| Linear | [linear_cost](../Applications/EdgeCosts.lean) | Diagonal w ≥ 0, p = 1. Restore ∑ wₑℓₑ to compare ∑ wₑ fₑ. Test positive lower bounds and zero weights. |
| Quadratic | [quadratic_cost](../Applications/EdgeCosts.lean) | Same diagonal adapter with p = 2. Check ∑ (wₑ(fₑ−ℓₑ))², including the weight inside the square. Both edge clients charge constant work per local call. |
| High powers | [highPowers_of_query](../../../Formalgo/Algorithms/BlockConvexFlow/HighPowers.lean), [search bounds](../../../Formalgo/Algorithms/BlockConvexFlow/HighGuarantee.lean) | Apply the construction below to any supplied base evaluator meeting the paper hypotheses. Test p = 1, endpoint equality and adaptive rejection. |
| Integral max flow | [Both public statements](../../../Formalgo/Algorithms/MaxFlow/Statement.lean) | Keep as a regression client throughout. Preserve exact maximum flow, minimum cut and the input encoding. |

### High powers, Lemma 7.1

1. From the bracket [l,u] for OPT^(1/p), start at l/2 and 4u. Implement H(t) = tᵖ up to one and 1 + p(t−1) above it, including the gradient at one. Use [the scaled envelope](../../../Formalgo/Algorithms/BlockConvexFlow/ScaledProgramEnvelope.lean) and the bound r ≥ l/2 for every query, even after failures.
2. At each scale r solve H(F/r) with errors ε/2 and ε/16. Accept at cost at most 1/2. Retain the rejected endpoint and accepted flow and bisect to ratio ≤ 1+1/(2p). Only a successful query with cost above threshold on the good event gives OPT/rᵖ > 1/4. A failed solver call is exceptional. Charge it in the union bound. A fallback start supplies feasibility alone.
3. Carry one tape cursor. Use [replay_law](../../../Formalgo/Algorithms/BlockConvexFlow/StoredDraw.lean) and [the adaptive allowance](../../../Formalgo/Algorithms/BlockConvexFlow/HighProgramRandom.lean) for fresh conditional bits. [Search.calls_le](../Applications/Scaling/Search/Work.lean) gives at most 6 + 3k × scaleBits R calls including endpoints for p,u ≤ R^k and l ≥ R^-k. Bound this by R^b with uniform b and use risk exponent a+b per call. [highPowersProgram](../../../Formalgo/Algorithms/BlockConvexFlow/HighGuarantee.lean) uses **edge count** in its call and risk bounds. For a public scale including all vertices, apply the search proof to the stronger per-query bound before weakening to edge count. Test many isolated vertices at fixed edge count.
4. Apply the bracket-to-relative-error proof and [work sum](../../../Formalgo/Algorithms/BlockConvexFlow/HighProgramWork.lean). Prove time and risk for the full program including each wrapper, fallback and tape movement. No additive δ remains.
