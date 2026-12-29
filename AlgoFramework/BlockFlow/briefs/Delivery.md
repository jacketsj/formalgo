# Block-convex flow from the existing max-flow machine

> **Superseded as the plan by [WORD_RAM_PLAN.md](../WORD_RAM_PLAN.md) (D73).** Kept as a source reference. Real-RAM parts are retired. Where this file conflicts with the main plan, the main plan wins.

[Manager guide](../COORDINATION.md) · [Proof guide](../CONTRIBUTING.md) · [Current work and owners](Resume.md) · [Lean results by file](BlockStatus.md) · [Proof board](../TASKS.md) · [Paper](../../../ref/block-convex-flow.pdf).

## What would finish the project?

**The checked max-flow program is the starting point. All seven new public machine conclusions are open.** A compiled integral max-flow solver accepts capacities and returns a maximum flow and cut. Its interface has no place to pass nonlinear costs or recover approximate dual prices. Reuse the implementation **below** that specialization. Keep the hierarchy, numerical update machinery, bounded loops, tape laws and compiler. Generalize the selected block operation, source of the sparse rows and stage decisions. Plug in the block-flow correctness results already proved on this branch. No second development of max flow, convergence or the machine model is planned.

| Milestone in proof order | Evidence in hand | Required integration result before moving on |
| --- | --- | --- |
| 1. Public contract and compiler | Max-flow publication, block certificate and [counting on stored trials](../../../Formalgo/Algorithms/BlockConvexFlow/TapeCount.lean) | A client unpacks the desired result from a *conditional* theorem. Its remaining inputs are an actual encoded run, time, acceptance, rejection coverage and where applicable width. Use the [existing compiler exits](MaxFlowPort.md#publishing-the-compiled-program). |
| 2. One compiled numerical solve | Graph invocation, bounded update loop, residual scans, arithmetic local search and finite circuit evaluation each have separate proofs | On represented rows, route a runtime cost packet into one selected coupled block and the final check. Prove reset, retry, cursor, success and work for the resulting attempt. First test the compiler with a small data-dependent callback. Replace it by the certified solver before claiming this milestone. |
| 3. One compiled stage from ordinary input | Mathematical startup, trim, refinement and exit, plus graph code and stored trial laws | Generate those rows from the directed graph and strict start. Run the hierarchy, numerical solve, readout, balance correction and price test. Show the accepted candidate refers to the original edges. Show a failed test returns the next legal state or a charged rejection. |
| 4. Theorem 1.1 | Stage induction, amplification and arithmetic work estimates | Iterate the stage in the framework. Discharge the premises of 1 for that execution using native real operations and the supplied cost routine. Account for failed paths, memory traffic and bits. Publish the real RAM theorem. |
| 5. Real circuits and the finite §8 variant | Circuit reduction and word program for a single evaluation | Real circuits instantiate 4. Finite circuits instantiate the common stage proof with rounded operations, exact balance and a width proof for the complete program. Use [degree-dependent word size](CircuitWidth.md), with a shorter bound for polynomial degree. |
| 6. Four other applications | Weighted, linear, quadratic and high-power reductions | Prove one charged input/output transformation around 4. Use it for weighted powers and specialize twice for edges. High powers need an adaptive loop over 4 with fresh slices and a relative guarantee. [Test every public theorem separately](PublicResults.md#application-composition). |

**Order of work.** These are acceptance tests, not a serial queue. Start the public consumer, numerical interface and precision analysis, and physical layout together. Check retry and residual compilation with supplied inputs immediately. Work on graph preparation and balanced exit alongside the local solve. Test one coupled case through all three before multiplying by the schedule. Prove the finite encoding bound independently of real publication. A real application is free to finish as soon as its own prerequisites hold.

**Stop conditions for rework.** If replacing the selected callback requires a second sampler or stage proof, first identify the exact hypothesis the current one lacks and generalize that hypothesis with the old client checked. If a tick copies a global array, fix ownership before proving asymptotics. If rounding changes a decision, prove the new decision safe and its failure probability bounded before reusing a tape theorem. If a plan needs more address bits than the public theorem permits, isolate the affected provider. Do not relax the theorem.

Run `python3 -B AlgoFramework/BlockFlow/tools/release_plan.py` for the live dependencies and assignments. [First deliverables and owners](Resume.md#first-deliverable-in-lean) translate these results into parallel work.

## Where to start

| Question | Authoritative plan |
| --- | --- |
| What must the public theorems say? | [Public contracts and every application](PublicResults.md) |
| What do we prove first and how do the proofs compose? | [Assembly, correctness and cost](Assembly.md) and [task dependencies](../TASKS.md) |
| What can we take from max flow? | [Compiler and reuse map](MaxFlowPort.md) |
| What changes when arithmetic is rounded? | [Numerical proof obligations](NumericalPlan.md) |
| How do we run a coupled block from actual machine data? | [Memory layout, update, residual and retry plan](ResidentPlan.md) |
| Which circuits and word bound does the finite theorem cover? | [Finite scope, width proof and later strengthening](CircuitWidth.md) |

## The release test

Read [MaxFlow/Statement.lean](../../../Formalgo/Algorithms/MaxFlow/Statement.lean). Require the same quantifier order here. Fix a failure exponent and, for the oracle result, code implementing the cost interface. Produce one program and budget constants **before** receiving any instance or tape. Prove all four facts about that program.

1. It reads an ordinary directed graph with bounds, demands, positive weights, group and block membership, cost data, strict feasible start, accuracy and bits. The caller never supplies a search answer, cut system, prepared machine state, residual, or execution trace.
2. On every prescribed tape it halts in budget, including rejection. Every success returns a feasible flow and vertex prices. The computable lower bound in [the certificate](../Block/Certificate.lean) is at most the dual and certifies cost ≤ (1 + ε) OPT + δ.
3. Under uniform fair bits the probability of rejection is at most max(2,R)⁻ᵃ. Include failed calls, caps, retries and unused bits.
4. The general real RAM time is Õ(m L k²(k² + T)/√ε), with m counting vertices and edges, k the maximum arity and T the local value/gradient time. Keep explicit input and empty-block costs where needed. The circuit word theorem also bounds the word size of the **same** program.

**Current boundary.** The [general arithmetic theorem](../../../Formalgo/Algorithms/BlockConvexFlow/NearLinear.lean) counts scalar requests and bits. The [stored replay theorem](../../../Formalgo/Algorithms/BlockConvexFlow/StoredBits.lean) proves correctness and risk for a different implementation. The [compiled max-flow theorem](../../../Formalgo/Algorithms/MaxFlow/Statement.lean) covers integral max flow. None of these three facts by itself proves machine time for block flow. No end-to-end block machine theorem has been established.

## Strategy and dependency order

Generalize the middle of the max-flow proof once. The reduction of integral max flow to a scalar decision, binary search on the flow value, Euler rounding and min-cut extraction stay with max flow. Start the general program at the block input and stop it at the feasible primal and dual certificate. The existing shared convergence, hierarchy, sampling, storage, tape and compiler results sit between these boundaries.

```text
public directed input ── A prepare graph, groups, cost code and strict start
                         │
                         B schedule objective stages and refinements
                         ├─ C trim flows, call hierarchy and build sparse system
                         ├─ D solve system and retry if necessary
                         │  ├─ D1 draw and apply a price or block update
                         │  │  └─ D2 solve a selected block using E value/gradient
                         │  └─ D3 evaluate residuals, test and reset
                         └─ F repair exact balance and verify prices using E
                              │
                         G compile, bound whole program and expose public theorem
                              └─ H specialize cost routines and scaling
```

**Proof order.** Begin with the public specifications and the common composition theorem in [Assembly](Assembly.md). Settle the evaluator and representation contracts and check the width issue before committing to the allocator. Establish E → D2 and D1 → D3 in parallel, then close D on an actual system. A → C can proceed independently. B consumes C and D one refinement at a time. F tests a balanced candidate after each eligible stage. A failed test can cause B to advance the scale. G composes A, B and F. Prove the representation and cost at each boundary as it is built. H reuses G. A through F describe the execution. G and H are proofs and specializations of that execution.

| Part | Checked asset to reuse | Concrete missing implementation and test |
| --- | --- | --- |
| A · input | [Directed max-flow specification](../../../Formalgo/Algorithms/MaxFlow/Spec.lean), [component joining](../Block/Components/Instance.lean), [startup](../../../Formalgo/Algorithms/BlockConvexFlow/NativeStartup.lean) | Extend input records and verified scans. Shift lower bounds and demands, index both partitions, retain original order, join components without splitting a shared cost, handle no edges. Derive every startup field from public data. Charge vertex, edge and cost data reads. |
| B · schedule | [Stage proof](../Ipm/Nonlinear/StageTransfer.lean) and [binary controller](../Ipm/Nonlinear/Tape/Installed/Packed/Controller.lean) | Implement the controller on stored state. Halve the linear term, drop it, then double objective scale and prices until the certificate passes or the cap is reached. Within each stage reduce the error target by refinements. Preserve the stage invariant after rounding, control failure and track the tape cursor. |
| C · refinement setup | [Trim](../Ipm/Nonlinear/Trim.lean), [hierarchy call](../Ipm/Nonlinear/Native/Hierarchy/Prepare/Invoke.lean), [trial setup](../Ipm/Nonlinear/Words/Runtime/Setup.lean) | Execute the group bisections, derive split capacities and controls, run the shared graph code, apply its cursor increment and construct row, column, heap and block tables. Prove the initial memory represents the resulting saddle system. Costs must scale with sparse incidence counts. |
| D1 · iterations | [Compiled loop](../Ipm/Nonlinear/Words/Runtime/ResidentLoopRegion.lean) over [the two updates](../Ipm/Nonlinear/Words/Runtime/ResidentTickWords.lean) | Reuse the [raw size proof](../Ipm/Nonlinear/Words/Runtime/ResidentInvariant.lean) and [bounded answer wrapper](../Ipm/Nonlinear/Words/Runtime/ResidentBoundedAnswer.lean). Thread a read-only cost packet through the loop and supply a verified D2 provider and branch costs. Decode physical draws to the reference trial. Prove preservation of the actual heap, cache and prices. Debit expensive work only on selected block visits. |
| D2 · coupled block | [Guarded residual criterion](../Rbcd/BlockSolver/Inexact/Guarded.lean), [projected search](../Rbcd/Ellipsoid/Solver/Regrid/TightSolve.lean) and [signed ratios](../Rbcd/Ellipsoid/Solver/Regrid/Projection.lean) | Read the selected coordinates, compute the rate and RHS, run the guarded search, and return a grid response to D1. Prove accuracy at the actual probes, bounded temporary width and charged work. Recover the original singleton case and test a genuinely coupled block. |
| D3 · retry | [Residual scans](../Ipm/Nonlinear/Words/Runtime/CombinedWords.lean), [reset](../Ipm/Nonlinear/Words/Runtime/Reset.lean), [installed program](../Ipm/Nonlinear/Words/Runtime/Program.lean) | Compute the final operator estimates via E. Run both residual tests, install the [existing retry controller](ResidentPlan.md#reuse-the-retry-controller-and-fixed-slices) and advance by the full reservation. Show the compiled result implements the accepted iterate or failure for every draw sequence. |
| E · evaluation | [Real objective](../../../Formalgo/Algorithms/BlockConvexFlow/NativeObjective.lean) and [rational circuit](../../../Formalgo/Algorithms/BlockConvexFlow/RationalCircuit.lean) | Install one local value/gradient service used by D2, D3 and F. For real inputs use supplied code and its access cost. For circuits construct inputs at the current point, prove weighted error and width, and include gate, read and normalization costs. |
| F · output | [Forest correction and exit](../Ipm/Nonlinear/Concrete/Solve.lean), [price test](../../../Formalgo/Algorithms/BlockConvexFlow/CheckAnswer.lean), [restoration](../../../Formalgo/Algorithms/BlockConvexFlow/Restore.lean) | Compute balanced flows on a spanning forest, rescale prices, verify the objective inequality and undo joining and shifting. For finite inputs round before exact tree sums and round the certificate outward. Show soundness on every return and acceptance at the target scale. |
| G · machine | [Max-flow pipeline](../MaxFlow/Public/Pipeline.lean), [time](../MaxFlow/Public/Work.lean), [trials](../MaxFlow/Public/Trials.lean), [width](../MaxFlow/Public/Width.lean) | Compose the verified regions and specialize the compiler at the public encoding. Bound initialization, sparse memory traffic, control, every capped call, tape and readout. Prove correctness, probability, halting time and finite width for one executable. |

## Why these proofs fit together

* **D2 to D.** Use `IsApproxBlockResponse` at the tighter stored tolerance, then [stored_callApprox](../Ipm/Nonlinear/Cache/Live/Stored.lean) and [Service](../Ipm/Nonlinear/Words/Runtime/Backend.lean). A different rounded center can produce a different valid response. Avoid forcing equality to the old search trajectory. Use `Setup.installed` for the selected response with its block and final-estimate proofs. Its `Installed.sound` and `Installed.almost` give the reusable trial theorem.
* **D to B.** Use the existing [packed controller](../Ipm/Nonlinear/Tape/Installed/Packed/Controller.lean) where the reference transition agrees. For rounded states, prove [one metered action](Assembly.md#one-action-is-the-integration-boundary) returns a legal next state or certified terminal answer with the required conditional probability. The checked [StageLoop.Contract](../../../Formalgo/Algorithms/BlockConvexFlow/StageLoop.lean) lifts this to the whole tape via the max-flow loop.
* **Time to G.** Bound one local search by Õ(k²) cuts at Õ(k²+T) work each. Sum over the paid block visits, separately charging cheap draws and sparse setup. Multiply by retries and the stage schedule using the existing [work bounds](../Ipm/Nonlinear/Work/Price.lean). Prove a bound on the compiled plan cost for the actual service. A request count for another implementation cannot supply this step.
* **Precision to G.** Choose a single sufficient schedule from input bounds. Check guard margins at probes, final residual error, rounding after trim and refinement, exact balance on the output grid and outward comparison at exit. A finite allocation for each particular input does not establish the logarithmic width bound.

## H · what every application adds

Every row needs its own short public machine theorem and a client importing that theorem. All rows below are open at machine level. The links give the existing mathematical or arithmetic reductions.

| Public result | Apply the shared solver with | Additional proof specific to this client |
| --- | --- | --- |
| [General, Thm 1.1](../../../Formalgo/Algorithms/BlockConvexFlow/Statement.lean) | Real input, curvature L, implemented local evaluator of cost T | G plus a human-readable input, certificate, probability and time statement |
| [Real circuits, §8](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitProgram.lean) | k = maximum arity, L = twice maximum degree, T linear in maximum gate count plus row access, δ = ε/2 | Install forward and reverse evaluation. Prove cost ≤ (1+ε) dual + ε. |
| [Finite circuits, §8 variant](CircuitWidth.md) | j/U data, starting cost ≤ U, all stored gate degrees ≤ maximum output degree d | Recover the same inequality with rounding. Prove O(log max(N,d)) bits per word and O(log N) for polynomial d on the same machine. |
| [Linear edges](../../../Formalgo/Algorithms/BlockConvexFlow/EdgeProgram.lean) | Singleton loads and affine evaluation | Shift and restore the constant from lower bounds, including the final objective comparison |
| [Quadratic edges](../../../Formalgo/Algorithms/BlockConvexFlow/EdgeProgram.lean) | Singleton loads and quadratic evaluation | Prove shifted cost and gradient and charge their implementation |
| [Weighted powers](../../../Formalgo/Algorithms/BlockConvexFlow/PowerProgram.lean) | Sparse forms over group loads | Charge preprocessing, overlaps, repeated operands and powering |
| [High powers, Lemma 7.1](../../../Formalgo/Algorithms/BlockConvexFlow/HighGuarantee.lean) | Tangent-clipped costs and a supplied bracket on the root of OPT | Compile adaptive scale search around G. Bound every query and its fresh tape, amplify for the call count and obtain purely relative error |
| [Integral max flow](../../../Formalgo/Algorithms/MaxFlow/Statement.lean) | Existing specialization | Keep both public theorems and their graph encoding passing throughout |
