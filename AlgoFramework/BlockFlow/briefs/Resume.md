# Block-flow checkpoint and assignments

> **Superseded as the plan by [WORD_RAM_PLAN.md](../WORD_RAM_PLAN.md) (D73).** Kept as a source reference. Real-RAM parts are retired. Where this file conflicts with the main plan, the main plan wins.

[Manager guide](../COORDINATION.md) · [Theorem map](Delivery.md) · [Public contracts](PublicResults.md) · [Live board](../TASKS.md) · [Verification](#review-and-restart)

## Current integration point

**All nine public word-RAM theorems are proved, published, and axiom-verified** in
[WordApplications](../../../Formalgo/Algorithms/BlockConvexFlow/WordApplications.lean) (`tCirc`,
`tLin`, `tQuad`, `tPow`, `tHigh`, `tMinCost`, `tSquareOverLinear`, `tKCommodity`, `tKMultiflow`)
and audited via `#print axioms` and `#machine_check` in
[PublicBlockFlow](../../MachineTests/PublicBlockFlow.lean) (`[propext, Classical.choice, Quot.sound]`
only). The [exact max-flow program](../../../Formalgo/Algorithms/MaxFlow/Statement.lean) remains
unchanged and verified in [PublicMaxFlow](../../MachineTests/PublicMaxFlow.lean). The block-flow [public index](../../../Formalgo/Algorithms/BlockConvexFlow/Main.lean) collects arithmetic guarantees and individual machine components.

**Next for the manager** · Own `C-BCSpec` and give three workers the [independent designs](#allocation-of-work) below. First make a machine client state exactly what an implementation must prove. `C-BCClient` already covers a funded cut source. Reuse that result for probability where the execution agrees.

### First deliverable in Lean

| Design and sequence | Deliverable | Acceptance test |
| --- | --- | --- |
| Manager starts `C-BCSpec` | [Public trial and result](PublicResults.md#one-public-specification) following [MaxFlow.Spec](../../../Formalgo/Algorithms/MaxFlow/Spec.lean). Fix the evaluator interpretation and include the actual input, bit budget, acceptance, exceptional set, risk, time and applicable word bound. | A client like [PublicMaxFlow.expanded](../../MachineTests/PublicMaxFlow.lean) unpacks these claims from an assumed target. Reject unconditional failure and incorrect flow lengths. |
| After Spec, assign `C-BCIO` | Serialize the graph, cost data and tape. Prove injectivity and decode signed flows and prices in original order. | Test parallel arcs, shared blocks, rejection flags and disconnected graphs. Identify every field computed by the machine. |
| After Spec, manager integrates `C-BCInterfaces` | [Conditional composition theorem](Assembly.md#1-first-prove-a-consumer-for-each-interface) from an encoded run, time and counted correctness for the same witness. | Relate the decoded result to `BlockInstance.Certified` and its dual and competitor consequences. List every remaining provider premise. |

### Checked components

| Checked | Still supplied by the caller |
| --- | --- |
| [Circuit gate bounds](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitDegree.lean) and [two TD width lemmas](../../../Formalgo/Algorithms/BlockConvexFlow/CircuitWidth.lean) at `dc63913d` | WidthPlan needs the actual encoding and tape metric proof. Apply both lemmas to the same finite program. The alternative solver task was retired under D72. |
| [StageLoop.Contract](../../../Formalgo/Algorithms/BlockConvexFlow/StageLoop.lean), `Checks.stageLoopClient` and [arbitrary cursor test](../../MachineTests/BlockStageLoop.lean) at `1b4f50d1` | StageRun needs the five one-action premises, initial state bounds, compiled replay, rollback and physical time. The loop proof is conditional. |
| [Valid.countedAtScale](../../../Formalgo/Algorithms/BlockConvexFlow/TrialScale.lean) at `f3bdcf57` | Startup supplies the pointwise bounds at the [actual client scale](CircuitWidth.md#which-scale-controls-the-solver). The lemma uses the installed reference and its reservation. Reprove progress and count for a changed execution. |
| [Counted rejection](../../../Formalgo/Algorithms/BlockConvexFlow/TapeCount.lean) at `0627003d` imported by [Checks](../../../Formalgo/Algorithms/BlockConvexFlow/Checks.lean) | Prove the compiled rejection implies stored failure on the same prescribed bits, or prove the new run's own fair-bit law. |
| [General and circuit replay](../../../Formalgo/Algorithms/BlockConvexFlow/StoredBits.lean) and [edge replay](../../../Formalgo/Algorithms/BlockConvexFlow/StoredEdgeBits.lean) | Mathematical outer stages and local response. [High powers](../../../Formalgo/Algorithms/BlockConvexFlow/StoredApplications.lean) use an adaptive probability law. |
| [BoundedAnswer.word](../Ipm/Nonlinear/Words/Runtime/ResidentBoundedAnswer.lean) (BCF346, `0e7fb04f`) via [Loop.region](../Ipm/Nonlinear/Words/Runtime/ResidentLoopRegion.lean) | Verified local answer routine, initial tables and resident draws. Covers repeated updates. The closed zero and empty examples test compilation only. |
| [tightSolveM_correct and tightSolveM_within](../Rbcd/Ellipsoid/Solver/Regrid/TightSolve.lean) | Domain, gradient, projection agreement and geometric bounds. This is an arithmetic search with logarithmic dimension in root precision. |
| [Rational circuit evaluation](../../../Formalgo/Algorithms/BlockConvexFlow/RationalCircuit.lean) | Input packet, represented leaves, degree and precision from each actual point. |
| [Hierarchy invocation](../Ipm/Nonlinear/Native/Hierarchy/Prepare/Invoke.lean) and [residual scans](../Ipm/Nonlinear/Words/Runtime/CombinedWords.lean) | Split weights and controls for the first, final F estimates for the second. No end-to-end stage consumes both physical results yet. |

### Integration checks before assigning providers

| Handoff | Check before composing the proofs |
| --- | --- |
| Trim → Graph → Refine | [Pass the actual trimmed state](NumericalPlan.md#interface-to-freeze-before-composing-c-and-d) through cuts, controls, `Passes` and readout. Keep slack and loads exact during trim. Test a different quantized weight. |
| Eval → Check → Trial | [Prove safe acceptance on every return](ResidentPlan.md#acceptance-under-a-precision-cap). Prove the precision cap is sufficient on the good event used by the retry proof. |
| Trial → StageRun | [Compose cursor increments](Assembly.md#one-action-is-the-integration-boundary) for graph and numerical calls. Charge attempted work even if a frame is restored. |
| StageRun → public machines | [Return from evaluator code](MaxFlowPort.md#local-cost-calls-across-the-two-compilers), pay for building its packet, then prove program time, counted risk and applicable word size on the public encoding. |

## Allocation of work

Check claims first with `python3 -B AlgoFramework/BlockFlow/tools/release_plan.py`. Design names below omit the `C-BC` prefix. With three Sol contributors, start **Layout**, **Eval** and **RetryAdapter** alongside the manager’s **Spec**. Assign **Check** and **WidthPlan** as capacity allows. All six designs can start independently.

| Owner of the interface | Existing input to use | Deliver separately | First caller and test |
| --- | --- | --- | --- |
| Layout | [Resident state](ResidentPlan.md#1-resident-layout-and-contextual-compilation) and startup data | Immutable packet, mutable frame, scratch ownership and cursor relation | Context and Seed. Vary a runtime coefficient while retaining the same mutable state. |
| Eval | [Four call sites](NumericalPlan.md) | One local value/gradient request and accuracy law, with the exact case as a specialization | Precision, Native and Grad. Prove the same contract works for the initial offset, selected probe, final estimate and certificate. |
| RetryAdapter | [Owned retry plan](../../Engine/FlagRetryOwned.lean), [slice loader](../Ipm/Nonlinear/Tape/MachineSlice.lean) | Generic compiled retry over a supplied mobile attempt, with its cost. Keep the draw adapter in BlockFlow. | Trial. Fail once then succeed, skip later work and account for the whole reservation. |
| Check | [FinalCheck](../Ipm/Nonlinear/Words/Runtime/FinalCheck.lean), CombinedWords, Reset | Compiled checker over a supplied estimate array plus a guarded call theorem | Trial. Test both thresholds, no evaluator on a stopped state and a fresh reset. |
| WidthPlan | [Gate and selector lemmas](CircuitWidth.md) | Bound every encoded cell and total length including the explicit tape by a fixed polynomial in max(N,d) | Finite and Word only. Exercise repeated squaring, an unused high-degree gate and the polynomial-degree corollary. |

For example, one contributor proves `BlockReady` for the selected response, another the [two final-test implications](ResidentPlan.md#acceptance-under-a-precision-cap), another the table, reset, grid and fuel fields of [Installed](../Ipm/Nonlinear/Words/Runtime/Program.lean). Integrate them through [Service](../Ipm/Nonlinear/Words/Runtime/Backend.lean) for the same `Program.execute`. The compiler contributor proves execution and price for that program.

### Subsequent integration

| Integration test | Coordinator | Compiler | Numerical analysis | Graph and storage |
| --- | --- | --- | --- | --- |
| Public client reads the exact target | Interfaces and Transport | IO, including tape length | Precision for all call sites | Layout and buffer ownership |
| Selected block reads actual cost data | Check a coupled case and singleton against the same trial contract | Context and RetryAdapter. Vary cost data at fixed graph and state. | Response and Cut using the projected search | Trim and Seed including approximate F(0) |
| One installed system with failed and successful retries | Trial. Prove decoded output, risk, cursor and time. | Native and Grad providers | Prove probe and residual error bounds for all executed calls | Sampler and Graph with sparse charges |
| One refinement then all stages | Refine and StageRun on every tape | Startup and compiled schedule | ExitRun and stage perturbation | Forest, validation and maximum live storage |
| Public program | Real, CircuitReal, Finite and Word | Witnesses, execution time and width | Finite gate bounds and precision | Input and output cost |
| All clients | Publish and compare actual claims with the paper | Power and Edge via Transport | High via clipped search | Preserve both exact max-flow theorems |

Before freezing the table representation, settle [initial offsets and rounded caches](ResidentPlan.md#two-precision-dependencies-that-must-be-closed-before-claiming-materializer-correctness). An approximate F(0) may lie across a grid threshold. A rounded cache can differ from the exact one. State the error and agreement each caller actually needs.

## Review and restart

Run from the repository root on a trusted checkout.

```sh
python3 -B AlgoFramework/BlockFlow/tools/review.py
```

The [branch review](../tools/review.py) checks the design graph and guide links, builds tracked Lean modules changed since `fe22bdd1` except tool scripts, completed BCF proof modules and both max-flow targets. It checks frozen signatures and transitive axioms. Build untracked Lean files explicitly. A tracked unfinished proof may fail the branch audit even if its design is registered. Use [individual proof checks](../CONTRIBUTING.md#verify-a-proof) while developing.

For a focused check of public clients, compiler examples and the resident loop, run

```sh
lake build Formalgo.Algorithms.BlockConvexFlow.Checks BlockFlow.Block.Checks \
  MachineTests.PublicMaxFlow MachineTests.NativeRealRegisterProgram \
  MachineTests.BlockCircuit MachineTests.RationalCircuit MachineTests.BlockStageLoop \
  BlockFlow.Ipm.Nonlinear.Words.Runtime.TransactionExamples \
  BlockFlow.Ipm.Nonlinear.Words.Runtime.ResidentBoundedAnswer \
  BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.TightSolve
python3 -B AlgoFramework/BlockFlow/tools/bf.py check BCF346
```

Record each new proof ID, parent design, importing theorem, checked commit and remaining premise in [checked components](#checked-components). Follow [acceptance and reporting](../COORDINATION.md#accept-and-report) when the caller changes.
