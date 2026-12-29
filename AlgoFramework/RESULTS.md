# Complete algorithm and tooling suite

[Current independent Sol proofs by problem](Applications/paper/Repeatable.md) ·
[Design and substitution laws](Engine/ABSTRACTIONS.md) ·
[Composition guide](Engine/COMPOSE.md) ·
[Ellipsoid solver with an interchangeable cut service](Applications/OracleDescent.lean)

Run `python3 -m Bench.verify` from `AlgoFramework/`. This is the combined
check, including the original trials, follow-ups, standalone audits, generated
replays, numerical tests and archived first submissions. It uses a fresh local
Lean build. All files here are experimental and separate from the human-reviewed
Formalgo library.

A first submission is a timed observation about a particular task and set of
available lemmas. A checked theorem is a claim about all inputs covered by its
statement. A replay checks a particular execution. These have separate records.

[Paper to Lean](Applications/PAPER.md) · [Abstraction layers](Engine/LAYERS.md) · [Local tactics](Engine/QUICK.md) · [Authoring trials](Applications/AUTHORING.md) · [Traversal author guide](Applications/TRAVERSALS.md) · [All timed attempts](FIRST_ATTEMPTS.md) · [Build the graph theorems](Applications/GraphBuild.lean)

## What a caller actually has to prove

The baseline at `cd90a0b` already supported adaptive method reductions,
pipelined objects, loop simulations and amortized cost proofs separately.
The hard case was crossing those boundaries. A new client needed to recover
the relation on possible answers, transport the representation proof, and
reconstruct its accounting. The [composition laws](Engine/COMPOSE.md)
let the client work with just the answers and charges it consumes.

| Change in a larger proof | Obligation left with the author | Evidence |
|---|---|---|
| Replace private state under an adaptive caller | A refinement for a single operation, including the new state | [AdaptiveComposition](Applications/AdaptiveComposition.lean) transfers the pipeline theorem in one line and separately proves a result exists. |
| Implement an oracle by a whole solver | A semantic theorem and a bound for that solver | [NestedCalls](Applications/NestedCalls.lean) reuses the expression proof and retains both input-dependent prices. |
| Put an inner solver in each iteration | Numerical estimate, admissible update, local cost inequality and exit contract | [NestedEstimates](Applications/NestedEstimates.lean) combines these premises in three lines. This conditional theorem concerns completed runs. |
| Randomize a formerly unspecified reply | A distribution on admissible replies, or a conditional failure bound | [Probability](Engine/Probability.lean) proves support projection and an adaptive sum bound. |
| Replace a globally ordered queue by a queue justified by the producer | A local order law for the released batch | [UnitPaths](Applications/UnitPaths.lean) proves the same distances for FIFO and heap with independent stores. |

### Author observations

These two observations came from live development. They are separate from
the 87 archived first submissions and do not change their success rate.

* Sol took about 90 seconds on `UnitPaths`. Its first check exposed two
  mismatches between adjacency membership and the Boolean edge predicate,
  and a mismatch between a successor inequality and Lean's implicit
  arguments for monotonicity. Unfolding the routing projections and
  supplying the arguments explicitly sufficed. The final file has 66 lines
  including definitions, theorem statements and comments. The cost proof
  invokes one theorem. Its counters measure pushes, successful pops and
  elements moved in list reversals.
* Terra's assisted draft of `AdaptiveComposition` took about two minutes.
  The author initially misread the timing instruction as a deadline, then
  omitted the imports of the concrete applications. The deeper issue was
  recovering a reply guarantee from the interaction state. Laws for
  `interact`, `observe` and `handle` let the proof use the public operation
  relation directly. The final revision makes the adaptive input genuinely
  variable, generalizes the private state, and adds the existence proof.

The older [FIFO scan](Applications/FifoScan.lean) and [representation
proof](Applications/BreadthProof.lean) have 428 and 256 lines. They cover a
different algorithm implementation and its sparse machine representation.
Those results remain in the suite. The shorter client can queue duplicates
and expands a key only on its first pop. Its operation counts do not imply
a new Word RAM theorem. The different claims prevent a direct comparison
of authoring time based on file length.

## What changing one component costs

These are checked substitutions, independent of the timed trials below.
The [author guide](Engine/ABSTRACTIONS.md) gives the source interfaces.
The [build guide](MACHINE_TOOLING.md#compiling-open-methods) lists the
executable languages the current adapters can target.

| Change | Proof kept | New input | Checked result |
|---|---|---|---|
| Arithmetic domain | [Two adaptive products](Applications/PortableMethod.lean) | [Instantiate the scalar type](Applications/PortableMethodBuild.lean) | The same polynomial with a bound of 10 machine steps on each of IntegerRAM and RealRAM |
| Choice of legal moves | [Open recurrence](Applications/OpenArithmetic.lean) | [Remainder or subtraction](Applications/OpenArithmeticBuild.lean) | Both WordRAM theorems and a batch build. The shared bound is conservative. |
| Progress estimate | The same recurrence's `sound` proof | A two-step halving inequality for remainder | `C * (2 * s.2.size + 1)` machine bound |
| Cached state and number of queries | [Composed history proof](Applications/History.lean) | [A stateless provider, a stateful provider, or a linked subroutine](Applications/HistoryBuild.lean) | Identical `Object.Linear` conclusions for the three builds |
| Placement of state | [A local answer relation](Applications/MethodStorage.lean) | Global or per-key storage | Two machine theorems with layout-specific validity conditions. A separate exchange transaction also compiles. |

[Envelope](Applications/Envelope.lean) demonstrates the separation of
a numerical estimate, a deadline and a range constraint.
[RandomDynamics](Engine/RandomDynamics.lean) connects pathwise correctness
to an error bound for supplied independent draws and to a deterministic
greedy policy. [ModelBoundary](Bench/ModelBoundary.lean) rejects a dependency
on any Formalgo module in the pure client examples it imports.
The protocol adapter is registered in [a separate module](Engine/ProtocolCompiler.lean).
The proof dispatcher has no built-in case for that interface.

## What the trials show

Across the archive, 42 of 87 first submissions passed. The four newest
[composition trials](Applications/PAPER.md#composition-trials) produced
two clean first submissions. A compiler correction now accepts a third
unchanged. A Lean namespace repair suffices for the fourth. The two
[record layouts](Applications/Records.lean) give the same logical time
guarantee. [Regional](Applications/Regional.lean) derives the full operation
bounds for randomized and deterministic runs from one prepared table.

The preceding 14
trials exercised abstraction layers and translations of written arguments.
Six first invocations exited successfully, including a complete directed
shortest-path proof and two larger constrained optimization clients. See
[the translation report](Applications/PAPER.md) for the specific failures,
repairs, and changing interfaces.

[The staged client](Applications/CompositeTables.lean) uses optimal
processing schedules to make deadline decisions. The final probability
and greedy arguments take any certified decision table. The
[execution test](Bench/LayerReplay.lean) connects the stages. The
[import guard](Bench/Interfaces.lean) checks that the mathematical
sources stay independent of scheduler, storage, driver and machine code.

On a
[matched task](Applications/AUTHORING.md#a-matched-proof-task), both Sol
and Terra used one proof line with the new tools. Their direct solutions
took 11 and 12 lines respectively. All four first checks passed.

In four earlier exploratory rounds, eight of twelve fresh Sol and Terra
drafts passed on the first check. The median time from dispatch through Lean was 17.5 seconds. The
[authoring report](Applications/AUTHORING.md) explains each failure and
separates later repairs from first passes. These were small, different tasks.

For a new proof try [the quick start](Engine/QUICK.md). The [ledger](Applications/Ledger.lean)
uses a single proof tactic for the two filtered statistics. The [window](Applications/Window.lean)
uses a pure transition and one compiler command with automatic tuple layout.
The [cache](Applications/Recent.lean) uses one abstraction function to
compare two implementations.

Substitution is easiest to see in [directed Dijkstra](Applications/Lazy.lean).
The same theorem accepts a list, a sorted queue and a leftist heap.
The heap specialization's entire proof of distances and queue-call counts is

```lean
Lazy.runWith_spec (Leftist.queue Prod.snd) rep source
```

The invariant and stale-entry proof live in the generic algorithm. The
[heap implementation](Engine/Leftist.lean) proves its own ordering and rank
properties. The original [comparison analysis](Applications/HeapPaths.lean) tracked the
calls separately. The [measured implementation](Applications/WorklistPaths.lean)
now produces the distances and the comparison count in the same execution.
The only local accounting argument shows that settling a vertex pays for
the entries it enqueues. The generic [worklist](Engine/Worklist.lean) and
[leftist-heap theorem](Engine/HeapWork.lean) supply the aggregate bound.

The first proof of a representation can be long. In particular, [queue simulation](Applications/BreadthProof.lean)
still proves preservation of labels, the cursor and suspended lists.
[Shared links](Engine/Links.lean) now handle how a linked list changes when
appending a node, and [Visit](Engine/Visit.lean) handles iteration.

## Results by problem

* [Independent walk model](Applications/PathsSource.lean) and [interchangeable implementations](Applications/DirectedPaths.lean) give a separate shorter proof of directed Dijkstra. [Itinerary](Applications/Itinerary.lean) composes four history constraints. These results supplement the earlier algorithm trials.
* [Dynamic vertex balances](Applications/Flux.lean) and [sparse matrix products](Applications/SparseColumns.lean) use the same incremental view layer. [Ellipsoid descent](Applications/Descent.lean) supplies automatic iteration bounds for the earlier geometric oracle.
* [Random and deterministic procedures](Applications/Adaptive.lean) share one marginal event argument. [Pipeline](Applications/Pipeline.lean) and [CompositeTables](Applications/CompositeTables.lean) show how an optimizer can become an interchangeable stage of a larger proof.

| Problem | Retained mathematical results | Implementation evidence and limits |
|---|---|---|
| BFS | [Layer invariant](Trials/BFS.lean) and [completeness](Bench/Breadth.lean) for directed graphs | [Two-frontier agreement at every depth](Applications/Breadth.lean), [FIFO distances and termination](Applications/FifoScan.lean), [linked implementation proof](Applications/BreadthProof.lean) and [linear Word RAM theorem](Applications/GraphBuild.lean) for every directed adjacency list in the [sparse encoding](Applications/GraphInput.lean). 29 original queue replays and 29 linked scans. |
| DFS and Trémaux | [Original traversal](Trials/DFS.lean), [cursor traversal with probe bound](Bench/Depth.lean), [simulation](Workshop/Cursor.lean). Closure, parent paths and no cross edges on the reached component for symmetric adjacency. | [Implementation proof](Applications/DepthProof.lean) and [linear Word RAM theorem](Applications/GraphBuild.lean) for the same symmetric problem. Returns parent addresses in vertex order. 29 original parent-array replays and 29 linked scans. |
| Dijkstra | [Original](Trials/Dijkstra.lean), [later loop](DijkstraKit.lean), [pair scans](Bench/Paths.lean), [frontier](Workshop/Frontier.lean), [greedy](Workshop/Greedy.lean), [final timed proof](Workshop/Directed.lean). Directed graphs include unreachable vertices and weights of zero. | 29 heap replays. [Lazy directed Dijkstra](Applications/Lazy.lean) proves distances for any valid [priority queue](Engine/Priority.lean). The [leftist heap](Applications/HeapPaths.lean) has a comparison bound. The [single execution](Applications/WorklistPaths.lean) sharpens it to m(1+3⌊log₂(m+1)⌋) key comparisons. The [sorted queue](Applications/Sorted.lean) reuses the proof. Directed heap lowering remains open. The [Word RAM and Real RAM lookup](MachineTests/Reuse.lean) with O(E + V log V) time is for a separately verified connected undirected problem. |
| Treap | [Split](Trials/Treap.lean), [merge, insertion and deletion](Bench/Trees.lean), key membership, BST and heap properties, height-based comparison bounds. | 18 mutable replays with supplied priorities. [Uniformly permuted priorities](Applications/Priorities.lean) give at most 2Hₙ expected comparisons for each fixed query key in the tree built by insertion. A bound on expected maximum height and a mutable implementation proof remain open. |
| Consistent labeling | [Threshold rounding and probability](Trials/Labels.lean), [metric adapters](Bench/Metric.lean), [independent draws](Bench/Rounding.lean) | LP data and hypotheses are inputs to the proofs. |
| Sparse covers | [Grid cover](Bench/Cover.lean), [exponential moment](Workshop/Moment.lean) and [simultaneous hitting and load bounds](Workshop/Simultaneous.lean) | [Numerical checks](Bench/clustering.py) on four finite metrics. [Explicit rounding](Applications/Rounding.lean) gives overlap at most 2⌈KL⌉+L with L=⌊log₂ n⌋+2 from fractional grid data, discharging the failure bound. [The executable cover](Applications/CoverBuild.lean) uses [closed-form conditional estimates](Applications/Estimator.lean) to choose the draws deterministically. The fractional data are still inputs. |
| Padded decompositions | [Partition with padding probability](Bench/Padding.lean) and metric expansion lemmas | [Executable partition labels](Applications/Partition.lean) satisfy padding probability at least q/4 under the grid law. The numerical client checks finite samples. The general sampler is uncompiled. |
| Packing LP | [Axis approximation](Trials/Packing.lean), [multiplicative weights convergence and rational solver](Bench/Weights.lean), [cached implementation](Bench/Cached.lean) | [Automatic parameter choice](Applications/Packing.lean) gives 1/(1+ε) of every feasible comparator or a zero-column unboundedness certificate. Assumes rational entries in [0,1], unit right-hand sides and a unit objective. Arithmetic size and end-to-end running time remain open. |
| Ellipsoid LP | [One dimension](Trials/Ellipsoid.lean), [central cut containment](Bench/Cuts.lean), [determinant and iteration bounds](Bench/Volume.lean) | [Numerical solver](Bench/ellipsoid.py) tests dimensions 1, 2, 4 and 8, failure modes and certificates. [Exact-real feasibility](Applications/Feasibility.lean) handles finite lists of inequalities in dimension at least two with an inner and outer ball guarantee. A finite precision solver proof is open. |
| Queue | [Unbounded two-list FIFO with amortized charge](Trials/Queue.lean) and [bounded circular FIFO](Applications/Fifo.lean) | The circular implementation has an all-stream linear Word RAM bound and stores up to n−3 items. The unbounded theorem is retained independently. |
| Stack and indexed updates | [Bounded LIFO](Applications/Stack.lean), [indirect access](Applications/Indirect.lean), [mathematical map](Applications/Functional.lean), [aliased writes](Applications/Relocate.lean), [exchange](Applications/Exchange.lean) | All-stream Word RAM theorems linear in capacity plus request count. See [transactions](Applications/README.md). |
| Persistent store and histories | [Versioning and rollback](Trials/Store.lean), [history sum](Workshop/Store.lean), [structured records](Workshop/Records.lean) and [inferred summaries](Workshop/Implicit.lean) | The independent-key summaries compile to linear time. The rollback proof counts log scans. |
| Random index | [Exact failure, uniformity and bit budget](Trials/RandomIndex.lean), [sampling](CompilerLab/Sample.lean), [retry](CompilerLab/Retry.lean) and [finite laws](Engine/Independent.lean) | The random index is a bounded-retry choice among three outcomes. |
| Binary counter and codec | [Amortized bit changes](Trials/Counter.lean), [run-length round trip and charge](Trials/Codec.lean) | The two abstract charges remain. [Fixed-width increment](Applications/Ripple.lean) proves the arithmetic including overflow and derives a linear Word RAM bound for the request stream. |
| Traversals and linked lists | [Successor](Applications/Successor.lean), [Drain](Applications/Drain.lean), [Release](Applications/Release.lean), [Ancestors](Applications/Ancestors.lean) and [full reversal](Applications/Reverse.lean) | [Checked choice of time bound](Applications/Inference.lean) according to whether the traversal pays for its visits. General reversal has a linear machine theorem with a separate list contract. |
| GCD, comparison, permutation | [Early Euclid](Trials/Euclid.lean), [direct machine proof](Bench/Arithmetic.lean), [recurrence](Bench/Recurrence.lean), [batching](Workshop/Geometric.lean), [maximum](Bench/Compare.lean), [minimum](Workshop/Order.lean), [permutation](Bench/Backend.lean) | Machine theorems include scalar and batched recurrences. |
| Near-linear flow scope | [Potential](FlowCostAudit.lean), [FTRL](FlowFTRLAudit.lean), [refresh](FlowRefreshAudit.lean), [wake](FlowWakeAudit.lean), [target](FlowTargetAudit.lean) | These are [component and conditional results](NEAR_LINEAR_FLOW_SCOPE.md). [Sparse incidence](Applications/Incidence.lean) now proves product and incremental cache agreement over any additive commutative group. The full max-flow result remains open. |
| Backends and substitution | [Layer 1](Layer1Audit.lean), [portability](PortabilityAudit.lean), [composition](Trials/Integration.lean), [staging](Staging), [compiler](CompilerLab), [machine clients](MachineTests) and [new backend tests](Applications/Boundary.lean) | Includes rejected derivations, ambiguous rules, provider reuse, and distinct scalar targets. |

## Preservation checks

The suite discovers the top-level Lean files and nine source directories.
It compares them with the [module inventory](Bench/suite-modules.txt).
The [declaration inventory](Bench/suite-theorems.txt) stores the module, name
and Lean expression hash of each retained public theorem type. The verifier
checks the transitive axioms of public and private proofs. The type hashes
detect many changes of statement, but do not fingerprint bodies of definitions
mentioned by a theorem and are not cryptographic guarantees. Lean toolchain
changes can also change the hashes. The generated replay suite additionally
checks [input and expected output pairs](Bench/replay-cases.json), including
repeated cases. The [graph adapter](Bench/GraphReplay.lean) passes the same BFS and DFS workloads through a second representation. [Separation](Bench/Separation.lean) guards source imports. Numerical tests run with Python assertions enabled.

* `python3 -m Bench.history` displays every [timed first submission](FIRST_ATTEMPTS.md) separately. The archive hashes cover failed submissions too.
* `python3 -m unittest Bench.test_coverage` exercises omission and substitution failures on copies.
* `python3 -m Bench.compare` checks the shared exercise and compares author effort in the matched trial.
* `python3 -m Applications.composition` checks the four composition drafts and rejects opaque aggregate work bounds for the regional example.
* `python3 -m Applications.authoring` rechecks the twelve authoring clients and two expected failures.
* `python3 -m Applications.diagnose` checks three unchanged drafts, isolates compilation of three earlier implementations, tests the guide and rejects a required linear bound for a read-only cycle.
* `python3 Workshop/diagnose.py` replays the thirteen mid-stage drafts and selected edits. See [root causes](Workshop/README.md).
* `python3 -m Bench.verify --pin-additions` adds newly checked modules and statements after checking the existing inventory. It cannot silently replace old claims.
* `./machine FILE.lean` is a targeted check. The default with no file runs the machine client directory only.

The [original study](TRIAL_RESULTS.md), [algorithm study](BENCHMARKS.md),
[tooling trials](Workshop/README.md), and [transaction trials](Applications/README.md)
remain separate because they provide different lemmas and ask different questions.
