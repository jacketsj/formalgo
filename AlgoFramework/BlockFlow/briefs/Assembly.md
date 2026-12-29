# How the machine theorem is assembled

> **Superseded as the plan by [WORD_RAM_PLAN.md](../WORD_RAM_PLAN.md) (D73).** Kept as a source reference. Real-RAM parts are retired. Where this file conflicts with the main plan, the main plan wins.

This is the proof order for [Delivery](Delivery.md). The bullets describe obligations to formalize. The [compiler map](MaxFlowPort.md) names the original max-flow definitions. Start with [the public target](PublicResults.md) and work backwards. Use the existing compiler at each supported boundary, as documented in [MACHINE_TOOLING](../../MACHINE_TOOLING.md). The general command `compile_method` supports specific registered interfaces. An arbitrary Lean continuation manipulating arrays still needs a concrete layout, executable operations and a cost proof.

## 1. First prove a consumer for each interface

Prove the following implications as lemmas, with the premises in the left column. Treat each name below as a proposed statement of work. Reuse the existing theorem when its hypotheses already match. Put the machine-specific evidence in a build module, leaving the mathematical state and reduction proofs unchanged.

| Inputs to the lemma | Output consumed by the next layer | Existing model |
| --- | --- | --- |
| Fixed program, encoding agreement, deterministic run relation and actual time bound | `Solves` and `HaltsWithin` for the public relation on a trial, with uniform constants | [Setup.compiled](../MaxFlow/Public/Pipeline.lean), [Trials](../MaxFlow/Public/Trials.lean) |
| Rejection event of that run, fair-tape law and decoding of every success | Counting probability bound and a public `SolvableWithin` statement. Project the explicit TD witness to its existential corollary. | [tape_probability](../MaxFlow/Public/Count.lean), [Statement](../../../Formalgo/Algorithms/MaxFlow/Statement.lean) |
| One action on represented states with bounded work, bit use, safe acceptance and conditional progress | [StageLoop.Contract](../../../Formalgo/Algorithms/BlockConvexFlow/StageLoop.lean) yields a certificate on every success, work and cursor bounds and a count of rejecting tapes. | [Max-flow meterLoop](../Impl/Finite/OuterMeterLoop.lean), [invariant bounds](../Impl/Finite/OuterMeterInvariant.lean), [checked client](../../../Formalgo/Algorithms/BlockConvexFlow/Checks.lean) |
| Validated graph provider, sparse builder, installed trial, decoded accepted iterate and rounded readout | A refinement from the current stored state satisfying the next progress, residual and cost bounds on the good event | [covers_refine](../Ipm/Nonlinear/Tape/Installed/Packed/Refinement.lean), [nonlinear obligations](NumericalPlan.md) |
| Reset, selection, physical response, sparse writes, actual residual check, fixed retry count and fresh digits | Decoded trial result satisfying `Installed.sound` and `Installed.almost`, with measured work and bounded tape advance | [Program](../Ipm/Nonlinear/Words/Runtime/Program.lean), [resident proof](ResidentPlan.md) |
| Actual local data and a value/gradient implementation obeying the common precision contract | `IsApproxBlockResponse`, coordinate cap and physical local fee. Feed them to `stored_callApprox` and the selected update. | [Stored](../Ipm/Nonlinear/Cache/Live/Stored.lean), [tight search](../Rbcd/Ellipsoid/Solver/Regrid/TightSolve.lean) |

The first two rows can be proved before the implementation. In particular the machine must run on serialized public data. The proof cannot use a hidden precomputed work tape as its input. Combine the last four rows by the following invariant.

**Binding risk to execution.** Fix a machine and encoded trial x with b bits. The output relation should have two constructors or equivalent cases. Success implies certification of the original instance. Rejection implies membership of this very input tape in an exceptional set. Prove the run and time claims for that relation before hiding the witness. When the exception is failure of the installed replay, [StoredTape.counted_of_replay](../../../Formalgo/Algorithms/BlockConvexFlow/TapeCount.lean) consumes the implication on length-b tapes. It does not require identical successful answers. For a different reservation or law, derive its own exceptional-event bound and apply `tapeFraction_le`. A general statement permitting unconditional rejection plus a low-risk unrelated reference computation would be vacuous.

## 2. One state relation, two kinds of evidence

Fix the initial source state S **before** drawing the tape. S contains the original input, phase and remaining counts, trial context and represented mutable data. Later states may depend on consumed bits. Represent a physical frame by S together with scratch ownership, the immutable tape and its absolute cursor. Keep the unseen digits outside S. Otherwise `Contract.counted` for one fixed S cannot count the actual executions. Use `IpmState`, `ActiveInv`, `TrimmedInv`, `RefineOK`, `Runtime.Service` and `Program` as decoded evidence. The real-valued answer in `Checks.stageLoopClient` describes a decoder target. The finite frame must store signs, integer limbs and scales.

**Every execution.** Each region returns a well-formed frame or explicit rejection. Bound physical time, live numerical sizes, addresses and the number of bits consumed. Prove preservation of data outside its owned region, including the unconsumed tape. Cap fallible work before entering it. A bad approximation can pass a cheap structural check. It must still halt and any emitted answer must pass the true certificate. Use a sound terminal test independently of the progress proof.

**Progress under the random law.** Condition on the actual prefix. Show that marking a good graph draw and obtaining a passing numerical answer gives the next invariant with the stipulated conditional probability. Replay consumes only the exposed suffix. Use [the retry bound](../Ipm/Nonlinear/Words/Runtime/Backend.lean), then the existing mixture, bounded bind and stage induction. Transfer the result to the counting law on the public tape. Keep unused suffixes independent. Prove a union bound for any new failure branch or show it cannot fire on the good event.

**What to generalize.** Use [Runtime.Service](../Ipm/Nonlinear/Words/Runtime/Backend.lean) for the local response. Keep the packed [Controller](../Ipm/Nonlinear/Tape/Installed/Packed/Controller.lean) and [transfer](../Ipm/Nonlinear/Tape/Installed/Packed/Public.lean) for executions that already meet their coverage premise. A rounded stage may return a different legal point. Use the following metered loop directly for that case. Only one outer induction is needed per execution.

### One action is the integration boundary

Use the [finite step](../Impl/Finite/OuterController.lean) as a template. Its singleton trim, threshold setup and integral output are specific to max flow. Its [loop](../Impl/Finite/OuterMeterLoop.lean) is generic. The new [Lean contract](../../../Formalgo/Algorithms/BlockConvexFlow/StageLoop.lean) expects a binary method on a represented state, returning the next state or an optional answer with work counters. Instantiate its fields separately.

| Field | Owner and specific obligation |
| --- | --- |
| `budget` | Refine bounds the hierarchy and numerical reservations on every bounded state. Stage boundaries consume no bits. Include guarded failures. |
| `cost` | Layout and the step compiler prove every continuing state remains structurally bounded. Sum structural, rational and integer work. Check the guard before expensive work. |
| `safe` | ExitRun proves an accepted answer certifies the original edges and prices, even if the numerical invariant was lost. Explicit rejection is legal here. |
| `positive`, `progress` | StageRun uses [Schedule.rank_pos, rank_refine and rank_change](../Ipm/Driver/Schedule.lean). Refine proves the conditional law on the actual decoded state. Use [RefineOK](../Ipm/Driver/Facts.lean) for a successful update. At the end of a stage, establish certification or the next live phase, with no further phase required at the cap. |

Initialize both invariants and bound rank by fuel. Apply `allTapes` with the actual Boolean input and `counted` with the chosen reservation. Prove fuel times local risk fits the promised risk and absorb the fuel factor in work and tape using the schedule bounds. If uniform per-action bounds lose the target complexity, retain the existing finer visit analysis for that resource.

| Boundary | Required equality or bound |
| --- | --- |
| Entry | Generalize [Matches](../Impl/Finite/StageWords/Controller/Step.lean) over the block frame. At absolute i use `Contract.atCursor`, or `onWindow` with i + fuel × bits + rest ≤ length. The latter leaves at least rest digits. Both are exercised by the [two-action client](../../MachineTests/BlockStageLoop.lean). |
| Hierarchy | [invoke_correct](../Ipm/Nonlinear/Native/Hierarchy/Prepare/Invoke.lean) returns a **count** j ≤ reservation. Start numerical replay at i+j. Establish `InRange` for the supplied point before invoking this lemma. On paths outside that premise prove bounded rejection or bound the raw execution separately. |
| Numerical retries | [rawTrialM_run](../Ipm/Nonlinear/Tape/Installed/Packed/Raw.lean) advances by the entire requested allocation even on early success. A failed funding guard advances by zero. Use `run_bind` and `run_map` to carry the resulting absolute index to the next action. |
| Physical guard | [GuardedCountdown.next](../../Engine/GuardedCountdown.lean) tries the step, measures the resulting frame and can restore the old frame including its cursor. Prove [Fits](../Impl/Finite/StageWords/Controller/StageLoop.lean) on reachable bounded frames before using `output_eq`. If rollback is reachable, model it as rejection, bound its probability and still charge the attempted step. Never reuse attempted digits after rollback. |

Reuse [ReachableCap](../Impl/Finite/StageWords/Controller/ReachableCap.lean) and [StageWork](../Impl/Finite/StageWords/Controller/StageWork.lean). Charge `ClonePlan` and `RawMetricPlan` over everything in the guarded frame, including any tape. Use [actionLimit_logSquare](../Ipm/Driver/PathWork.lean) for the outer loop. Keep full-frame operations outside the resident per-draw loop.

**Remaining machine proof.** Match a compiled action to this step on a represented frame and one arbitrary current tape offset, with its actual time and memory footprint. A continuation must reproduce the updated frame and cursor. A terminal step must reproduce the decoded output and cursor. Follow [runStages_source](../Impl/Finite/StageWords/Controller/Loop.lean) and [StageLoop](../Impl/Finite/StageWords/Controller/StageLoop.lean) for countdown, timeout, cap and early return. Use the shared [guarded countdown compiler](../../MachineKit/GuardedCountdownRegion.lean) where the layout permits. Bound compiled instruction counts against the counters and loop overhead. The contract alone proves no RAM time.

## 3. Prove the cost composition at the same time

Use an explicit sum with the actual visits of the physical computation. Each term below represents measured executions or a proved upper bound on those executions. Include failure paths.

```text
run = input + initialization + tape setup
    + sum over stages (stage change + certificate attempts)
    + sum over refinements (trim + hierarchy + validate + tables + readout)
    + sum over attempts (reset + digits + loop + terminal test)
    + restore + output

loop ≤ remaining × (selectorFee + price allowance + 10)
       + block fuel × block allowance + 1
```

The loop inequality is [meter_funded](../Ipm/Nonlinear/Words/Runtime/ResidentLoopSource.lean). Instantiate `Funded` including the answer clip and any context movements. If the contextual frame changes this formula, prove the extra terms explicitly. The unmodified bounded-answer wrapper charges 3 × answer length + 5. Pay the global scans only at setup, reset, final checking or readout. Charge each local gate and incidence actually visited. Keep the following inequalities separate until their assumptions match.

| Term | Source estimates to reuse | Needed for the machine |
| --- | --- | --- |
| Cheap draw, price correction and heap writes | [trial_steps_bound and trial_blocks_bound](../Ipm/Nonlinear/Sparse/Bounds/Trial.lean) | At most polylogarithmic overhead per cheap operation with no scan of all edges or circuits. Bound received rows from validation. |
| Selected block | [responseCount_le](../Ipm/Nonlinear/Work/Price.lean) | O(k² log R) cuts at Õ(k² + T) per cut including temporary arithmetic. Use the actual cap on block visits. Multiplying by all draws risks losing the target dependence on k. |
| Setup, retries and stage changes | [totalTrials_le](../Ipm/Nonlinear/Sparse/Bounds/Total.lean), [stage fee](../Ipm/Nonlinear/Stage/PublicFee.lean) | Dominate physical table creation, all gates, fresh resets, cursor movement, residuals, allocated memory and stage transitions by the corresponding size bounds. |
| Bits | [installedBudget_nearlinear](../Ipm/Nonlinear/Tape/Installed/TotalBound.lean) | Include length headers and every reserved bit. Recompute when changing the schedule. Check [width](CircuitWidth.md) before allocating. |
| Compiler cost | [VerifiedRegionWork](../../MachineKit/VerifiedRegionWork.lean), [max-flow total_sized](../MaxFlow/Public/Work.lean) | Derive time for the measured inputs at every composition. Pay translation, packet import, temporary storage, VM initialization and readout where used. |

Sum with constants independent of the instance. Derive the [stated allowance](../../../Formalgo/Algorithms/BlockConvexFlow/Statement.lean) with a new constant and logarithmic exponent only after bounding the actual service and physical costs. Retain charges for unabsorbed input data, empty blocks and vertices. Show how they reduce to the paper bound under its input model.

## 4. Publish two realizations of the common proof

**Real target.** Preserve real arrays in native memory. Use `build_native_real` and `build_native_controller` on supported expressions, folds and loops. Use `NativeRealIndexedStorage.Segment.Rep`, `PreservesOutside` and the register program run lemmas for the rest. For natural structural code use [RealExpanded.invoke_certificate](../../MachineKit/RealExpanded/Invoke.lean) with disjoint blank channels. The cost includes reservation and packet conversion. Pay it at refinement scale or on a genuinely local packet. Keep the real evaluator calls in native code. Verify the final input reader and writer and obtain `RealRAM.withDivision.semantics.SolvableWithin` from the resulting execution and halting lemmas.

**Finite target.** Use the [domain certificate path](MaxFlowPort.md#publishing-the-compiled-program) from the composed region. Prove the envelope on all paths and the typed memory agreement. If wide arithmetic is required, follow [WideReplay](../MaxFlow/Bridge/WideReplay.lean) and [run_bound](../MaxFlow/Bridge/WideTime.lean). Compute sufficient width and fuel by verified input measurements. Adapt [the decoder](../MaxFlow/Public/Read.lean) to signed flows and prices. Bound encoded length, maximum cell and all allocated addresses. Obtain the same program's word-size inequality from the TD selector. Apply [the two width lemmas](CircuitWidth.md) to a single metric bound and a single program.

## 5. Integration tests before publication

* Run the compiler on a varying runtime cost packet at fixed graph and mutable state. Test idle, price and block branches and prove the local code only runs when selected. Check the same tape and decoded result after a rejected attempt followed by a successful retry.
* Use a directed example with a nonzero lower bound, nonzero demand, two loads in a coupled cost and separate components. Validate the produced certificate against the original edge order. Include a failing certificate that legitimately advances the objective scale.
* Check exact threshold, near-domain, extremely large gate, rounded-zero incidence, cancellation, empty graph, empty block, exhaustion and malformed raw input cases. Test repeated operands and unused gates against the finite input condition.
* For each entry in [PublicResults](PublicResults.md), import the theorem into a machine client and unpack the statement, time, rejection probability and any width bound. Audit dependencies and axioms. Build the existing max-flow client after all framework generalizations.
