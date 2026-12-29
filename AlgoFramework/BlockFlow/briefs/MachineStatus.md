# Checked machine interfaces

## Public max-flow theorem

Import [`Formalgo.Algorithms.MaxFlow.Statement`](../../../Formalgo/Algorithms/MaxFlow/Statement.lean).
Its [public specification](../../../Formalgo/Algorithms/MaxFlow/Spec.lean)
uses Formalgo and Mathlib alone. The implementation lives in the optional
BlockFlow target. The default Formalgo import stays independent of it.

* `maximumFlowInNearLinearTime a` gives `tdWordRAM.SolvableWithin`
  for the operation list `[.less, .add, .sub, .mul, .div]`. One program
  is chosen per risk exponent, before any graph or tape is received.
* `maximumFlowWithLogarithmicWords a` exposes the program and its
  word bound together. With `v = G.bits`, the machine uses at most
  `B * v` bits per word and `(m+1) * C * v^d` steps on every tape.
  The formula for `v` is given below.
* The tape has exactly `(m+1) * A * v^b` independent bits. The
  [counting lemma](../MaxFlow/Public/Count.lean) equates the uniform
  fraction of exceptional strings with the independent tape law.
  A trial can reject only on this set, of mass at most `1/(m+1)^a`.
  Every accepted output is correct even on an exceptional string.

Each `NearLinear` budget packages just two natural numbers, the
constant and exponent. Its definition above the theorem shows exactly
how to evaluate it. The [client test](../../MachineTests/PublicMaxFlow.lean)
unpacks both budgets to recover the four explicit constants. To check
the answer semantics, read `maximumFlow`, `Network.optimal`,
`Network.isMaximum` and `Network.isMinimum` in the public specification.

### What the caller supplies

The input code writes the vertex count, source, sink, ordered list of
directed triples (tail, head, capacity) and list of bits. The two lists
are length-prefixed. Parallel edges, loops, zero capacities and isolated
vertices are permitted. Each successful output contains a flag of one,
the value, one integral flow per edge and the source-side vertex list.
A zero flag signals rejection. No data fields beyond the flag should
be interpreted on rejection.

### How the public program is compiled

1. [Measure](../MaxFlow/Public/Measure.lean) scans the input. The
   [schedule](../MaxFlow/Public/Schedule.lean) computes dimensions
   from the three logarithms and fixed program constants.
2. [Write](../MaxFlow/Public/Write.lean) initializes the fixed table,
   registers, tape and workspace. It writes the large reserve one bit
   at a time. [Allocation](../MaxFlow/Public/Allocation.lean) proves
   that the chosen dimensions suffice for the entire public tape.
3. [Execute](../MaxFlow/Public/Execute.lean) replays the installed
   solver. [Read](../MaxFlow/Public/Read.lean) parses the returned
   binary cells. [Clip](../MaxFlow/Public/Clip.lean) proves that capping
   the decoded values preserves the verdict and every accepted answer.
   [Cut](../MaxFlow/Public/Cut.lean) emits the sparse source-side list.
4. [Pipeline](../MaxFlow/Public/Pipeline.lean) composes a single
   compiled program. [Work](../MaxFlow/Public/Work.lean) prices all
   stages including loading, [Width](../MaxFlow/Public/Width.lean)
   bounds the selector on the public encoding and
   [Trials](../MaxFlow/Public/Trials.lean) proves the public specification.

Run the public [client checks](../../MachineTests/PublicMaxFlow.lean)
from the repository root.

```sh
lake build Formalgo.Algorithms.MaxFlow.Statement MachineTests.PublicMaxFlow
```

## Intermediate theorem on a prepared binary bank

The following interface is also available for clients that already
have the interpreter state. The public program above builds that
state and parses its output within its own execution bound.

[`BlockFlow.MaxFlow.log_word_ram_flow`](../Algo/LogWordFlow.lean)
proves [`Installed.LogWordFlow`](../MaxFlow/Bridge/WideSemantics.lean).
One finite control and one fixed program table work for all risk
exponents and graphs. For each natural exponent `a`, the theorem
chooses constants `D, j, C, d, B` before receiving the graph.

For a graph with `m` edges, vertex range `n` and maximum capacity
`U`, let `b = 4 + 3 * Nat.clog 2 (3*m+4) + Nat.clog 2 (U+3)` and
`v = max (n.log2+1) b + 1`. The [compact-label lemma](../MaxFlow/Bridge/WordEnvelope.lean)
gives `v = b+1` when `n ≤ 3*m+4`. The extra term accounts for the
original vertex labels even when many vertices are isolated.

* On every tape of the prescribed length, the machine halts within
  `(m+1) * C * v^d` steps using words of at most `B*v` bits. The same
  time bound covers the tape length and the entire encoded input.
* [`observe`](../MaxFlow/Bridge/WideSemantics.lean) reads the halted
  machine's output. Every accepted result gives an integral maximum
  flow and a minimum cut on the original graph, both with the
  reported value. With independent fair bits, the probability of
  no answer is at most `1/(m+1)^a`.

### Input convention and proof structure

The [initial state](../MaxFlow/Bridge/WideInput.lean) includes the
fixed instruction table, public counters, and a bank of low-bit-first
binary blocks of length `L = D*v^j`. The public clock is `T = (m+1)*L`.
The bank holds zeroed registers, the original graph, configuration
`(a+2, 240, 2^reserve P a)`, the tape and zero padding. The
[reserve](../MaxFlow/Bridge/WordBudget.lean) occupies binary cells.
Sizing and constructing this prescribed representation precede the
run. The machine pays for loading it, including the table and padding.
This existence theorem leaves the constants abstract and supplies
no standalone executable.

1. [Guarded replay](../Algo/GuardedTapeFlow.lean) supplies the source
   guarantee. The [refinement controller](../Impl/Finite/StageWords/Controller/RefineRegion.lean)
   and [graph provider](../Impl/Hierarchy/GraphRateBounded.lean)
   have independent implementation and work proofs.
2. [`word_ram_flow`](../Algo/WordRAMFlow.lean) links the search,
   hierarchy, numerical stages and verifier. This intermediate machine
   uses polylogarithmic words and receives the reserve in one word.
3. [Extraction](../../MachineKit/Wide/Extraction.lean) bounds the
   natural program's run. The [bank](../../Engine/Wide/Bank.lean),
   [arithmetic](../../Engine/Wide/Arithmetic.lean) and
   [interpreter](../../Engine/Wide/Interpreter.lean) implement that
   run with binary cells. [Replay](../MaxFlow/Bridge/WideReplay.lean)
   recovers the result from the physical output.
4. [Input size](../MaxFlow/Bridge/WideInputSize.lean) and
   [time](../MaxFlow/Bridge/WideTime.lean) give the final bounds.
   The machine tests check both compiled programs and report the
   axioms of the end-to-end theorems.

Run these checks from the repository root.

```sh
lake build MachineTests.LogWordFlow MachineTests.WordRAMFlow \
  MachineTests.WideInterpreter MachineTests.WideBank \
  MachineTests.WideArithmetic Engine.Wide.BitsRegression
```

## Source correctness and work

[`Input.guarded_tape_flow`](../Algo/GuardedTapeFlow.lean) starts
with graph words and a finite list of fair bits. It supplies the
hierarchy and numerical solver internally. For each error exponent
a, the proof chooses constants C and d before receiving the graph.
The same bound `C*(m+1)*inputBits^d` covers both the bit budget and
the sum of the structural, rational and integer search charges on
every tape. A uniform tape of that length yields no answer with
probability at most `1/(m+1)^a`. Every accepted result is an exact
integral maximum flow with a matching cut on the original graph,
even if the tape runs out.

The [replay theorem](../Algo/FiniteTapeFlow.lean) also works for
alternative providers and any proved tape length. The resource
theorem uses `guardedProvider` throughout, including in the success
law. [`Input.guarded_public_flow`](../Algo/GuardedPublicFlow.lean)
adds the compiled front and return programs. It pays a further
`K*(labelBits+1)*(m+1)` for both program allowances, transfers and
the return gate. The gate preserves the decoded answer on every
tape. The search and replay together cost at most twice the
tape bound in the source accounting.

[`Input.full_scalar_flow`](../Algo/FullMeasuredScalarFlow.lean)
constructs the hierarchy and settings internally.
[`Input.full_tape_flow`](../Algo/FullMeasuredTapeFlow.lean) uses an
explicit fair bit tape. Fix an error exponent a and a scalar price
of at least one. The proof chooses k, C and d before the graph.
A common bound `C*(m+1)*inputBits^d` covers the tape length, scalar
request bill and recorded structural work. The two cost bounds hold
for arbitrary scalar replies and tapes, including aborts. Every
returned flow is exact. With exact scalar evaluation, the probability
of no answer is at most `1/(m+1)^a`.

The structural meter includes hierarchy construction, settings,
ticket generation, packed data construction, guards, point updates,
stage and search loops and tape replay. The numerical array operations
inside a solve have a separate finite kernel bound below.

## Flow entry points

Names in this table are relative to `BlockFlow.MaxFlow`. The word
theorems exhibit a finite control program, output correctness and a
halting bound on the transdichotomous word RAM. Check the hypotheses
of each theorem for the word-size bound.

| Theorem | Input and verified result |
| --- | --- |
| [`Front.word_front`](../MaxFlow/Front/Result.lean) | Graph to compact graph, inverse labels, capacity statistics and driver limits |
| [`Seed.word_seed`](../MaxFlow/Seed/Result.lean) | Compact graph and threshold to exact reduced rows, doubled initial flows and objective |
| [`Return.word_return`](../MaxFlow/Return/Cost.lean) | Graph and proposed flow to verdict, lifted flow, residual cut marks and inverse labels |
| [`Pack.word_normalization`](../MaxFlow/Pack/Cost.lean) | Standalone packing and normalization |
| [`Check.word_flow_verifier`](../MaxFlow/Check/FlowMachine.lean) | Produce the residual cut and verify the proposed flow and value |
| [`Check.word_verifier`](../MaxFlow/Check/Result.lean) | Verify a supplied joint flow and cut certificate |

[`stages_realized`](../MaxFlow/Bridge/Machines.lean) connects the first
three programs to their exact outputs. For m input edges, b = `inputBits`
and l = `Pack.labelBits`, the driver has these separate bills up to
fixed program constants.

* The front end takes at most a constant times `(l+1)*(32*m+129)`.
* [`Input.seed_bills`](../MaxFlow/Bridge/Bills.lean) bounds the sum of
  seed halting times by a constant times `(b+1)*(38*m+66)`. Its
  separate structural setup bill is at most
  `(b+1)*(370*(m+1)+200*b)`. These two bounds refer to the same tree.
* [`Return.gated_word`](../MaxFlow/Bridge/Gate.lean) bounds the single
  final machine call by a constant times
  `(n.log2+1)*(10*m+28)+56*m+99`. The gate compares natural numbers
  before the call. The gate itself has a structural traversal bound.

## Numerical word programs

See [CompilerPilot](CompilerPilot.md) for exact representations and
local hypotheses. These selected names are relative to `Engine`.

| Theorem | Scope |
| --- | --- |
| `FixedGridTrim.LowerComplete.compiled` | Packed variable-size groups, multiplier search and application on a finite grid |
| `FixedGrid.Dyadic.forwardCompiled`, `inverseCompiled` | Forward and inverse dyadic evaluations |
| `FixedGrid.BlockSolve.compiled` | Local scalar block solve |
| `FixedGrid.BlockTransition.compiled` | Sparse block, price and cache transition on its supplied input |
| `NaturalMassTree.selectCompiled`, `batchCompiled` | Exact selection and batched maintenance of a weighted binary tree |
| `NaturalMassTree.loadCompiled`, `NaturalMassTree.Forest.selectAtCompiled` | Load one heap and sample at an offset in a shared array |
| `FixedGrid.Storage.sampleCompiled` | Sample from a top heap and packed column heaps |
| `FixedGrid.Storage.Launch.compiled` | Build row offsets, column totals, zero state, caches and the top tree given loaded column heaps |
| `NaturalMassTree.BatchLoad.compiled` | Construct all heap segments from a weight table |
| `FixedGrid.Storage.LoadColumns.compiled` | Derive dimensions and storage sizes from packed rows |
| `FixedGrid.Storage.Begin.compiled` | Initialize a trial from packed weights, keys, coefficient rows and public controls |
| `FixedGrid.Storage.flatTrialCompiled` | Run the complete stopped numerical loop from initialized arrays and decoded words |
| `FixedGrid.Storage.Attempt.flagCompiled` | Initialize from primitive arrays, execute the stopped numerical trial on a word tape and run the outward residual test |
| [`FixedGrid.Storage.Retry.retryCompiled`](../../MachineTests/FixedGridRetry.lean) | Slice one binary tape, initialize and run successive numerical attempts, return the first passing buffer and flag |
| [`Library.BinaryGcd.compiled`, `RationalWords.reduceCompiled`](../../MachineTests/RationalReduction.lean) | Binary GCD and canonical signed rational reduction |
| [`RationalWords.Service.compiled`](../../Engine/RationalServiceWord.lean) | Tagged rational arithmetic, absolute value and comparison on encoded operands |
| `FixedGrid.Storage.selectedCompiled` | Execute either selected action with sparse reads, numerical arithmetic and writes to shared state |
| `FixedGrid.Residual.checkCompiled` | Test stopping norm, denominator guards and all signed residuals on integer input |
| `FixedGrid.Residual.checkFlagCompiled` | Residual verdict encoded as one natural word |
| `BitWords.compiled` | Convert a bit array into consecutive bounded fixed-width words |

The [header regression](../../MachineTests/HeaderWord.lean) checks
`BlockFlow.Impl.Finite.Serialization.ControlsWords.compiled` and
`HeaderWords.compiled`. Given integer settings and a sparse payload,
the program computes the thresholds, dyadic caps, iteration counts and
tree dimensions. The [division tests](../../MachineTests/DivisionLoop.lean)
cover a retained stackless quotient and batched signed conversions.

The [combined certificate](../../MachineTests/PayloadHeader.lean)
`BlockFlow.Impl.Finite.Serialization.PayloadHeader.compiled` starts
one step earlier, with signed rational record fields and structural
tables. It computes prefix differences, offsets, signed barrier
coefficients and the header in one program. The
[public cost bound](../Impl/Finite/Serialization/PayloadHeaderPublic.lean)
uses the lengths of the supplied records and their widths.

[`RationalService.word_trace`](../Impl/Finite/RationalServiceTrace.lean)
uses a single compiled program for every call in an adaptive,
width-bounded rational trace. At most n requests of width w cost
at most `n * C * (24*w+77)` machine steps for those invocations,
including their seven-word inputs. The caller's control and transfer
of data between calls remain separate.

## From words to a valid refinement

[`AttemptSpec.word_retry`](../Impl/Finite/OwnedWord.lean) proves the
funded solver guarantee directly for outputs of the word RAM.
The same program works on every represented system. On tapes of
the prescribed length it returns the sliced solver's answer,
and every accepted buffer satisfies the residual test. Its time
bound charges four times the solver allowance, the primitive
header length, all input bits and four additional words, up to
a fixed machine constant. The probability that the machine fails
to produce a valid buffer is at most `(1/4)^r`.

[`AttemptSpec.pathwise` and `kernel_failure`](../Impl/Finite/KernelSolver.lean)
concern the same fixed execution kernel. It takes one binary tape with
disjoint equal-length slices. It decodes two words per iteration, constructs
the sparse storage, runs the stopped trial, applies the integer check and
returns the first accepted buffer. Every well-sized tape meets the
[retry work bound](../../Engine/FixedGridRetryBudget.lean). A funded
instance fails with probability at most `(1/4)^r` for r attempts.

[`linear_kernel`](../Impl/Finite/LinearKernel.lean) translates successful
buffers into a valid IPM refinement. [`reduced_kernel` and
`reduced_bitCount`](../Impl/Finite/ReducedKernel.lean) instantiate this
contract at an active reduced instance with a valid sparse cut reply.
The bit count agrees with the rational shape settings.

[`Serialization.kernel_spec`](../Impl/Finite/Serialization/Kernel.lean)
takes a represented trimmed point and a valid sparse cut family.
Given rational arrays representing the actual build, the serialized
call returns a represented next point on success. The failure bound
is `(1/4)^r` for r attempts. Its charge starts at the prepared settings
and payload and includes the retry controller and the sparse update.
[`builtKernel_spec`](../Impl/Finite/Serialization/BuiltKernel.lean)
discharges the array premise using the [measured rational
builder](../Impl/BuildRat/Measured.lean). Its companion
`builtKernel_prices` bounds every successful price update, even on a
short tape. The [compiled refinement](../Impl/Finite/StageWords/Controller/RefineRegion.lean)
combines the serializer, retry and point update.

[`reducedTrimmed_allowance`](../Impl/Finite/ReducedWork.lean)
bounds a finite call after a represented trim. Given an active state,
a valid trimmed state at five times the accuracy target, the scale
bound and a valid sparse cut reply, the retry allowance is at most
`solverCoeff a * (n+m) * (scaleBits R)^27`. The proof includes
initialization, paired draws, sparse iterations, residual scans and
retries. The two sampler heights and arithmetic bit bounds are derived
from public inputs. This measures source execution for one solve.

## Checked search components

[`Input.bounded_public_flow`](../Algo/BoundedPublicFlow.lean) adds
two scans of the point vectors to the public theorem. The
[header and retry dispatch proofs](../Impl/Finite/OuterFamilyMachine.lean)
give the exact machine outputs and time allowances when their
respective guards pass, including paths that later fail.

| Word theorem or audit | Scope of one program |
| --- | --- |
| [`word_optimizer`](../Impl/Fair/BoxWordMachine.lean) | Select all edge intervals from a shared potential table, including ties |
| [`word_sums`](../Impl/Fair/RowWordMachine.lean) | Sum indexed rows over a shared rational array with exact sparse charges |
| [`word_potential`](../Impl/Fair/PotentialMachine.lean) | Compute signed coefficients and gather vertex potentials in one program |
| [`word_remainder`](../Impl/Fair/BalanceMachine.lean) | Retain the chosen flow while computing directed vertex errors |
| [`word_sweep`](../Impl/Fair/SweepMachine.lean) | Sort rational keys stably and preserve the first negative group prefix |
| [`word_response`](../Impl/Fair/ResponseMachine.lean) | Convert signed weights to potentials, choose edge flows, compute errors and select a cut or action |
| [`word_update`](../Impl/Fair/UpdateMachine.lean) | Gather errors by row and update both signs using the shared rate and inverse scales |
| [`WeightLoop.compiled`](../Impl/Fair/WeightWord.lean) | Repeat the complete signed response and update until the first cut or exhaustion of the round counter |
| [`RoutingWords.prefixCompiled`](../Impl/Fair/RoutingPrefix.lean) | Form the rate, box half-widths and inverse scales from the extended sparse layouts |
| [`ProgressWords.compiled`](../Impl/Fair/ProgressWord.lean) | Insert the progress row, relocate ordinary boundary indices and transpose memberships from the current cut |
| [`select_word_service`](../Impl/CMGSelector/SelectWordService.lean) | Return the source selector's two ordered cuts, including its zero-energy case |
| [`GridWords.compiled`](../MaxFlow/GridWords/Attempt.lean) | Discover a forest, repair a grid candidate and run the integer feasibility and objective tests |
| [`GridWords.Integral.compiled`](../MaxFlow/GridWords/Integral.lean) | Recover integral coordinates through the binary Euler loop |
| [`word_solve`](../Impl/Fair/WeightSolveMachine.lean) | Initialize the weights, run the repeated solver and return the cut or divide the accumulated flow |
| [`DynamicRoute.word_route`](../Impl/Fair/DynamicMachine.lean) | Build the progress row and transpose from a cut mask and the original rows, then solve the directed request |
| [`RoutingWords.word_route`](../Impl/Fair/RoutingMachine.lean) | Compute the rate, widths and inverse scales, then run the complete signed solver on the extended family |
| [`CutNumeratorBatch`](../../MachineTests/CutNumeratorBatch.lean) | Compute the original cut numerators from split-vertex contributions |
| [`update_word_service`](../Impl/Projection/ReplayUpdatePhysical.lean) | Compute all deltas from old coordinates, accumulate endpoint changes, divide and round |
| [`ResidualBatchesWord`](../../MachineTests/ResidualBatchesWord.lean) | Load and capacity residual programs with shared row storage |
| [`CoefficientBatchWord`](../../MachineTests/CoefficientBatchWord.lean) | Reuse a fixed register bank across rows of the sparse numerical builder |

For a word cap of `2^W`, the response theorem charges at most
`C*(W+1)*(m+n+L+memberships+1)` steps, including two explicitly
copied columns. Here L counts signed row pairs. The theorem requires
the grid, coefficient, membership and input bounds in its statement.
The [machine tests](../../MachineTests/FairResponse.lean) include
reversing an interval by changing the weights alone. The update
program consumes the returned errors using forward membership rows.
The [repeat controller](../../MachineTests/FairWeightLoop.lean)
takes live state including weights and accumulated flow. One test
checks that a cut after the first round leaves nine rounds unused.
The [routing initializer](../../MachineTests/FairRoutingPrefix.lean)
constructs the solver layout from directed bounds and the original
capacities. It reads boundary edges once. The separate
[progress program](../../MachineTests/FairProgress.lean) creates
those sparse tables from a cut mask and preserves the fixed rows
for later calls. Its [charge formula](../Impl/Fair/ProgressTime.lean)
counts one radix record per extended vertex membership.

The [complete directed program](../../MachineTests/FairRouting.lean)
has a finite program counter type common to all sizes. Given the
three extended sparse views, the [source link](../Impl/Fair/RoutingSource.lean)
returns the same cut or flow as `routingM`. Its
[time bound](../Impl/Fair/RoutingTime.lean) is a constant times
`(W+1)*(setupSize + (k+1)*volume)` where k is the round limit.
Only setupSize includes the crossing-edge lists. The word size is
at most `width + scale*(W+7)` under the stated layout, precision
and membership bounds.

The [dynamic routing program](../../MachineTests/FairDynamicRoute.lean)
starts from the original sparse family and the current cut mask.
Its [resource proof](../Impl/Fair/DynamicTime.lean) adds the one-time
transpose charge to the directed call and retains the same word bound.
[IterationWords.compiled](../Impl/Fair/IterationWord.lean)
runs the outer residual loop with a fuel counter. It builds the
residual box, tests for termination, assembles the terminal demand
and applies either the cheaper of two cuts or the flow update.
[IterationWords.output_exact](../Impl/Fair/IterationExact.lean)
links the returned live fields to `iterateM` under the fixed-grid
and precision hypotheses. [IterationWords.word_iterate](../Impl/Fair/IterationMachine.lean)
combines those guarantees for one machine. It takes at most
`C * (j*(stepCap+3) + length + 2)` steps for j units of outer
fuel and uses at most `width + scale*(W+7)` bits per word.
[The step bound](../Impl/Fair/StepTime.lean) uses the two original
sparse payload sizes, dimensions, round count and precision cap.
It covers every cut reached by the loop. Its [regressions](../../MachineTests/FairIteration.lean)
cover zero fuel, saturation and two completed requests. A separate
[test](../../MachineTests/FairResidualPrep.lean) checks both edge
orientations, equality at the threshold and a loop.

The [full fair pair](../Impl/Fair/PairWords/Machine.lean)
now has a single TD word program. `PairWords.Packed.word_pair`
identifies the rational `pairMWith` outcome and the common
denominator. The same witness supplies time and word size.
Its inputs include the original sparse arrays, counts, denominator
and two power caps. The [grid constructor](../Impl/Fair/PairWords/CapsExact.lean)
computes the intermediate grids from those inputs. The
[schedule proof](../Impl/Fair/PairWords/Schedule.lean) states the
physical precision allowance. It includes the register interpreter
and a full growth step at initialization.

The [postorder correction](../Impl/Fair/CorrectionWords/FullMachine.lean)
executes the recursive source using a forward accumulator, with a
[proof of exact reassociation](../Impl/Fair/CorrectionWords/Accumulator.lean).
[Finalization](../Impl/Fair/FinalizeWords/Exact.lean) uses the
full terminal value, handles coincident terminals and rescales
only a successful correction. The [retained variant](../Impl/Fair/PairWords/RetainedCost.lean)
keeps the graph and sparse tables for later calls. Its explicit
copy charge is linear in the stored arrays. The [pair tests](../../MachineTests/FairPair.lean)
check both layouts and the returned common denominator.

The [numerical builder](../../MachineTests/BuilderFrameWord.lean)
has a compiled word program and a separate
[exact payload theorem](../Impl/BuildWords/BuilderExact.lean).
The latter uses a represented frame and explicit width, capacity
and indexing assumptions. The [guarded family bound](../Impl/Finite/OuterBuilderMachineCost.lean)
charges the physical builder against the original source volume
and the supplied bit caps.

A [caller can keep its own arrays](../../MachineTests/RetainRouting.lean)
while routing. [Mobile.first](../../MachineKit/MobileFirst.lean)
reuses a compiled program under a product layout. The proof accounts
for the saved fields, handle translation and restored caller arrays.
[Mobile.nextGrowth](../../MachineKit/MobileGrowth.lean) propagates a
polynomial bound on the next program's charge through this call.

The [grid attempt proof](../MaxFlow/GridWords/AttemptCorrect.lean)
and [integral recovery proof](../MaxFlow/GridWords/IntegralCorrect.lean)
connect the physical arrays to their source computations. Check the
grid representation and cap hypotheses in those results.

## Hierarchy family machines

[SuffixWords.compiled](../Impl/Hierarchy/SuffixMachine.lean)
takes the frame count, vertex count, label cap and flattened
label history. [Exact replay](../Impl/Hierarchy/SuffixExact.lean)
identifies its result with every row of the source family in
order, preserving repeated cuts. The [cost](../Impl/Hierarchy/SuffixCost.lean)
includes copying the accumulating table at each backward step.

[MemberWords.compiled](../Impl/Hierarchy/MemberMachine.lean)
also computes the inverse memberships and top labels. Its
[source theorem](../Impl/Hierarchy/MemberSource.lean) identifies
the arrays at the next level's input. The [time proof](../Impl/Hierarchy/MemberCost.lean)
uses one membership per vertex per frame. The
[family](../../MachineTests/HierarchySuffix.lean) and
[membership](../../MachineTests/HierarchyMembers.lean) regressions
check empty graphs, noncontiguous labels, and repeated cuts.
These machines consume committed frames. Generating the frames
requires the graph level controller and the random tape.

## Component interfaces

The [complete attempt](../../MachineTests/FixedGridFlagAttempt.lean)
and the [full retry](../../MachineTests/FixedGridRetry.lean) both
have word certificates. The
[generic invariant compiler](../../MachineKit/QuoteInvariantLoop.lean)
allows explicit bounds on loop-carried values. The
[live-state bounds](../../Engine/FixedGridTrialBounds.lean) apply to
arbitrary raw tapes, including malformed input.

[`fullMeasuredBuilderM_work`](../Impl/Hierarchy/FullMeasure.lean)
bounds structural record visits for the eager hierarchy, including
inner fair and game calls. Its public service also has a separate
[structural bound](../Impl/Services/EagerHierarchy.lean). The [complete rational fair call](../Impl/Fair/TraceProvider.lean)
has an all-path operand and output width proof. The finite
outer controller and graph service execute together in
[`finiteFlowM`](../Algo/FiniteFlow.lean). The
[sparse balance scan](../../MachineTests/RationalSparseFold.lean)
has a separate word program. For the linked program and its
resource bounds, see [the machine theorem](../Algo/LogWordFlow.lean).
