# Algorithm proof interfaces

For a first algorithm, use the [complete walkthrough](../START.md).
The [guide index](../README.md#look-up-a-proof-step) groups the proof rules by task.

Start with `import AlgoFramework` for the [mathematical core](../README.md).
Use additional modules for more specialized theorems. For indexed
algorithms see [finite histories](ANALYSIS.md) and [estimates on
finite families](ESTIMATES.md).

For a new proof, [choose the mathematical boundary first](ABSTRACTIONS.md).
Start with the weakest promise the argument uses. The promise can be a
single mathematical fact, a query interface, or a state transition.
Use a provider when the proof should survive changing an implementation.

For a loop or a mutable object with replaceable operations, read the
[open compiler guide](../MACHINE_TOOLING.md#compiling-open-methods).
The [protocol implementation](ProtocolCompiler.lean) is a complete example
of a new adapter registered outside the compiler.

For an implementation assembled from components, start with the
[composition guide](COMPOSE.md). [Regional](../Applications/Regional.lean)
derives operation bounds through several layers. [Records](../Applications/Records.lean)
changes implementations under a single mathematical history specification
and obtains both machine theorems.

[Complete results](../RESULTS.md) · [Data-dependent transactions](../Applications/README.md)

For a written proof start with [the translation examples](../Applications/PAPER.md)
and [the interface guide](LAYERS.md). Identify which claim is stable across
different implementations. The client of that claim should not need to
know how it was established.

| Mathematical argument | Reusable contract | Implementation choice |
|---|---|---|
| Least cost derivation from seeds and local rules | [Routing.Realizes.of_induction](Realization.lean) | [Heap and volume](Materialize.lean) or [FIFO and transfers](ReleaseOrder.lean) |
| Best witness, including infeasibility | [Optimum](Optimum.lean) and [Answer](Answer.lean) | Any provider, including [finite routing](Deploy.lean) |
| Induction on derived facts | [Realizes](Realization.lean) | [Scheduler](Schedule.lean) and [dictionary](Dictionary.lean) |
| Predicate on an entire history | [Constraint](Constraint.lean) | [Product construction](Monitor.lean) and [grouping](Grouping.lean) |
| Sum changes only near an edit | [Aggregate](Incremental.lean) | [Sparse updates](Delta.lean) to separate record and view stores |
| Multiplicative descent | [LogDescent](Progress.lean) | [Step driver](IterationDriver.lean) or [decision oracle](Decision.lean) |
| Expected contraction | [Decay](Decay.lean) and [counting](Counting.lean) | [Independent draws](Stochastic.lean) or [greedy selection](GreedyPolicy.lean) |
| Deadline or threshold test | [Tests](Tests.lean) | [Cached](Lookup.lean) or on demand |

For local proof tactics and fixed state programs see the [proof author quick start](QUICK.md) and
[checked examples](../Applications/AUTHORING.md). The single-file import
is `Engine.Author`. For reusable source files import `Engine.Steps` or
`Engine.Stream` and load the backend only in the build file. The source
defines the desired output. A compiler can infer a bound directly for its
supported fragment. Other backends take an explicit source budget.

## Choosing a worklist interface

If the result is a best derivation at every key, start with `Routing`.
State the seeds, available rules, and effect of firing a rule. Prove the
score is monotone and never decreases along a derivation, then identify
the generated facts with the independent mathematical relation by induction.
A label can include a witness as well as its score.

* `import Engine.Materialize` gives `h.heap store`. It returns both the
  optimality statement and the bounds for the measured run.
* `import Engine.ReleaseOrder` gives `h.fifo` for batches with a common
  monotone advancement of score. `r.fifo_work store` bounds pushes, pops
  and transfers. Both choices handle duplicates without a client invariant.
* If the author needs to choose a different eligibility rule, go down one
  layer to `Scheduler.Selects` and `Worklist.completeWhen`. The order of
  ties and intermediate states can matter to such a proof.
* Only the implementation of a new queue needs `Priority.Queue` and the
  representation-specific `Meter` interface.

## For algorithm authors

Write the mathematical file first. Keep implementation choices and compiler
imports in a separate file when the same source may be used on several targets.
For a new result, check what the imported backend actually proves. The fixed-state compiler produces Formalgo machine theorems. The
routing backend proves bounds on queue operations and comparisons. The
incremental implementation counts cache increments. The distinction matters
when choosing a backend for a stated complexity goal.

### Data-dependent access

Use [View.Request](AccessView.lean) when a transaction on a mathematical
map reads a key and uses the result to choose later reads or writes.
Import `Engine.AccessMap` in the build file. For a representation
invariant against a separate state machine, use [simulate](AccessModel.lean).
See [examples, scope and tests](../Applications/README.md).

### Traversals and data structures

Use [Traversal](Traversal.lean) to follow an input-dependent chain. Use
[Image](Image.lean) for a single computation over a loaded table and a list
of output keys. [Visit](Visit.lean) offers local proof rules. The
[author guide](../Applications/TRAVERSALS.md) explains automatic bounds,
the treatment of cycles and the source and build split.

[Priority.Queue](Priority.lean) describes a priority queue by the permutation
of its entries after each operation. [Leftist](Leftist.lean) and the
[sorted list](../Applications/Sorted.lean) instantiate the same interface.
Changing the queue preserves the Dijkstra correctness proof. [Worklist](Worklist.lean) takes a state transition that emits a list of
new items. Give a potential on the state. At each pop, the length of the
new list plus the remaining potential must be at most the old potential.
Then [HeapWork](HeapWork.lean) bounds key comparisons using only the seed
length and initial potential. [The Dijkstra client](../Applications/WorklistPaths.lean)
uses the total number of adjacency entries of unsettled vertices. Stale
items generate nothing. The successful-pop counter excludes a direct
initialization of the source, and the proof reconciles that convention
with the original algorithm.

### Finite random choices

[Independent](Independent.lean) gives finite rational laws and independent
draws. [Conditional](Conditional.lean) fixes one draw at a time by computing
the conditional expectation over all suffixes. If enumerating those suffixes
is too expensive, use [Estimator](Estimator.lean). Supply an estimate on a
prefix and the number of draws left. Prove its expected next value never
increases. The selector scans the supplied list of outcomes once per round.
The instrumented version has the same projection and counts exactly
`T * (as.length + 1)` score calls for enumeration `a :: as`.
The cost of evaluating one score is separate. [A cover client](../Applications/Estimator.lean)
uses product identities to avoid enumerating future lists.
[CoverBuild](../Applications/CoverBuild.lean) produces the actual clusters.

### Independent records

[Table](Table.lean) lets each key hold an arbitrary mathematical object.
Requests outside the table return zero and leave the state unchanged.
For example, keep the entire history and report a sum.

```lean
import Engine.Table
def scores := Engine.Table.spec ([] : List (ℕ × ℕ))
  (fun i x xs => (i,x) :: xs)
  (fun xs => (xs.map (fun p => (p.1 + p.2) * p.2)).sum)
```

Import that file and `Engine.Automatic` in the build file. The entire request
is `derive_machine fast for scores`. The compiler replaces the lists with
one running value per key. It proves linear time in capacity plus requests,
including initialization. See [Records](../Workshop/Records.lean) and
[Implicit](../Workshop/Implicit.lean) for checked clients.

The same registration works for a zero-seeded right fold and for numeric
cells with identity readout. A custom summary needs two local equalities
via `Table.refines`. Show that the initial readout is zero and that the
update commutes with readout. [Store](../Workshop/Store.lean) is an example.
The current compiler accepts replacement, retention, a sum containing the
previous value once, and conditional updates guarded by a strict comparison
of the previous value with an expression in the key and payload. Expressions
can use addition and multiplication. It proves reassociation and commutation
of the sum. A repeated product of the old value is outside this fragment.

### Deterministic recurrences

Use `Iteration S O` from [Iteration](Iteration.lean). Define the recurrence
with `abbrev` for inference. The test is nonzero to continue. Prove
`a.Solves spec budget` where the budget counts transitions. Select the
simplest proof for the recurrence.

* `solve_iteration [spec]` unrolls a small constant number of steps.
* `a.byRank` uses a decreasing natural rank.
* [Blocks](Blocks.lean) supplies `a.byBlocks` and `a.byHalving`. Prove
  preservation per step and descent once per complete block. The latter
  infers a logarithmic transition count from geometric decay.

The build file needs the source import and these commands.

```lean
import Engine.Automatic
-- Import the source module containing correct as well.
derive_machine fast from correct
derive_machine many from correct.batch
```

The list theorem matches every output to the corresponding input in order,
including the empty list. Time is bounded by a constant times one plus the
sum of one plus the transition budget for each item. See
[Order](../Workshop/Order.lean) and [Geometric](../Workshop/Geometric.lean).
The current backend handles pairs of naturals returning a natural. Supported
expressions include projections, zero, one, division, remainder, and strict
comparison returning one or zero.

### Proof tools with no automatic lowering yet

[Selection](Selection.lean) exposes `greedy_post` over any linearly ordered
key. Prove initialization, descent and preservation for an arbitrary minimum,
and the postcondition on an exhausted state. [Simulation](Simulation.lean)
transfers a model result across a loop whose steps can leave the projection
unchanged. [Independent](Independent.lean) supplies normalized finite
rational distributions, fixed-length samples, products, and union bounds.
See [Greedy](../Workshop/Greedy.lean), [Cursor](../Workshop/Cursor.lean)
and [Simultaneous](../Workshop/Simultaneous.lean).

## For backend authors

Register a scalar operation through `Scalar` with code and an evaluation
proof. Extend `Small` with a growth rule when a new transition bound needs
one. The [batch compiler](Batch.lean) reuses the single-item loop and proves
the stream and counter invariants. Its [polynomial bound](BatchBounds.lean)
establishes admissibility. The published running time retains the sum of
individual budgets. The [rejection test](../Workshop/Reject.lean) checks
that a missing implementation is identified at the affected projection.

## Other source proof forms

A theorem registered with `@[machine_lift]` must infer its implicit parameters
and instances from one explicit proof. Its conclusion must be a complete
Formalgo `SolvableWithin` claim, optionally under one existential natural
constant. [Compile](Compile.lean) and [Publish](Publish.lean) are working
examples. Multiple successful matches are reported as ambiguous. The
command checks the kernel proof and rejects additional axioms.

Use `@[machine_rule]` for an ordinary implication between specifications
or an existing implementation. That mechanism works backwards from the
requested contract. A lift instead starts with a specific proof and compiles
it. See the [implementation selection example](../MachineTests/Rules.lean).

## Trying a new imperative implementation

The [experimental frontend](lower.py) accepts Python function definitions
with exactly the parameters `read, write, alloc`. Use integer literals,
assignments, array subscripts, addition, guarded subtraction, multiplication,
floor division with positive denominator, comparisons, `if` and `while`.
All reads and allocations must be direct assignments. Expressions have no
side effects. Avoid Python features outside the subset. Input words must be
natural numbers and values in the replay must fit its explicit cap.

From setup, `python3 -m Bench.generate` prints the Lean declarations for the
sample workloads. The [check suite](../Bench/verify.py) invokes Lean on
this output. The generated file checks the emitted program. Changes to the
untrusted frontend could alter it. Inspect the program or prove a general
simulation before relying on it for arbitrary inputs.

A successful [replay](Run.lean) supplies an `Exec` proof for those inputs.
A uniform proof of `Source.Solves` from [Publish](Publish.lean) allows
`derive_machine` to infer the target from the program. The bound must include
actual charged steps, with a common polynomial cap over values and steps.
The evaluator's recursion depth is separate from charged work. See
[Backend](../Bench/Backend.lean) for a small all-input example.
