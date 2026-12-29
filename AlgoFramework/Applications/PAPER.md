# Translating an algorithm proof

Start with [the abstraction guide](../Engine/ABSTRACTIONS.md) for choosing
what a client must observe. See [composition trials](#composition-trials)
for the source-to-build split and measured author effort.

The proof should specify the objects being optimized, the local mathematical
claim and what a consumer can infer from the result. Pick a data structure
or scheduler at the point where an executable implementation is needed.
See the [interface guide](../Engine/LAYERS.md) for names and signatures.

## Small scale

[Adaptive elimination](paper/Adaptive.md) permits correlations between the
survivors of a single round. The next state can depend on the entire current
set. The paper proof says that each survivor witnesses a low-probability
event. Linearity gives expected contraction of the number remaining.

Here is the [complete local proof](Adaptive.lean) after the assumptions.
The first goal says that a failed stop test implies a nonempty set. The
other two goals are the survival implication and the bound on event mass.

```lean
  apply Decay.by_events id event factor
  · intro s hs
    simp only [process, decide_eq_false_iff_not] at hs
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero hs)
  · exact survives
  · exact mass
```

The resulting certificate has two consumers. The independent sampling
theorem is `h.random n s`. The deterministic guarantee is
`h.greedy cover enough`. The latter requires an enumeration of the
available choices and a proof that the geometric bound is below one.
It can be expensive to enumerate all actions. Both guarantees concern
the same update. The probability theorem assumes independent draws from
a fixed finite rational law. It supplies no source of random bits.

## Large scale

The [composite argument](paper/Composite.md) uses a resource-constrained
optimizer as one stage of a randomized or deterministic coverage procedure.
The two parts communicate through `Answer` and `Tests`. The following are
actual terms from [the final translation](CompositeTables.lean).

| Step in the argument | Interface used by the author | Work done below that interface |
|---|---|---|
| Derive earliest finish times | [System.realizes](PipelineSource.lean) | The author proves the local score laws and correspondence with derivations. The framework handles duplicate events, minimum selection and exhaustion. |
| Require a certification and bound resource | [s.realizes.filter](Pipeline.lean) | A product of finite summaries retains alternatives that have different histories. The overflow state is distinct from a fully spent budget. |
| Choose among a customer's allowed types | `.group members` | Minimize over the union and preserve the absence guarantee. |
| Test each deadline and save its result | `(Tests.thresholds provide deadline).cache rows cols` | Use the optimum to decide existence. Materialize one row per configuration and store the Boolean results. |
| Transfer the mathematical miss bound | `(tests.miss_eq law c).trans_le (miss c)` | Rewrite the weighted sum without exposing the representation of the table. |
| Sample configurations or select them greedily | `⟨decay.random n s, decay.greedy rows.covers⟩` | Reuse the same local expectation argument. |

The last step's entire proof body is

```lean
  have bound : ∀ c, Obligations.missMass law tests.check c ≤ q := fun c =>
    (tests.miss_eq law c).trans_le (miss c)
  have decay := Obligations.decay tests.check law factor bound
  exact ⟨decay.random n s, decay.greedy rows.covers⟩
```

Here [Obligations](Obligations.lean) is the separately proved
[repeated-trials argument](paper/Local.md). Neither it nor the consumer
requires a heap or any ordering on customer keys. The materialization
step introduces the finite lists and storage. The client may supply any
optimizer that proves the same `Answer` contract. In the concrete
[combined test](../Bench/LayerReplay.lean), the greedy run leaves two,
then one, then zero customers outstanding. Its general bound uses the
mathematical deadline predicate.

## Separate implementations

* [Directed shortest paths](PathsSource.lean) need one induction over
  independently defined walks, two arithmetic facts, and the two rules
  constructing a walk. [The build](DirectedPaths.lean) obtains both a
  heap comparison bound and equality of the outputs for an ordered tree
  with a heap versus functions with a list. It accepts parallel edges,
  zero weights, and unreachable vertices. [HistoryPaths](HistoryPaths.lean)
  requires both checkpoints. Its shortest valid example costs three and
  revisits a vertex. The unconstrained cost is one. [Itinerary](Itinerary.lean)
  adds a toll limit, a hop limit, and grouped destinations. No new
  shortest-path induction is needed.
* [Dynamic balances](Flux.lean) and [sparse products](SparseColumns.lean)
  implement additive views. They state the meaning of one record. The
  framework processes replacement and deletion, subtracting the old
  contributions and adding the new. It proves cache agreement after any
  sequence of edits, for any pair of record and aggregate dictionaries.
  A changed matrix column costs exactly the old plus new list lengths in
  aggregate increments, plus a row-table lookup and update. The cost of
  arithmetic and individual dictionary operations is separate.
* [Ellipsoid feasibility](Descent.lean) provides a local determinant
  contraction and an invariant from the existing geometric lemmas. A
  single [decision interface](../Engine/Decision.lean) handles either an
  accepting center or a certified cut. The generic driver supplies early
  stopping and the logarithmic budget. The argument applies to an arbitrary
  qualifying oracle, then specializes to finite lists of inequalities.
  The real-valued budget is noncomputable. The client uses exact geometry.

## First submissions

The [archive](../FIRST_ATTEMPTS.md) includes unsuccessful drafts. Times
below are seconds from dispatch through the first Lean check. Each fresh
agent received the relevant guide, the problem or written proof, and the
specified prior layers. The paper inputs are written examples produced for
this experiment. These tests measure the work of using an available layer,
excluding development of the layer itself. They do not measure translation
of an entire research paper.

| Task | Agent | Seconds | First result and diagnosis |
|---|---|---:|---|
| DirectedPaths | Terra | 27 | Passed. Exact all-vertex guarantee, comparison bound and representation swap. |
| Derivation | Sol | 35 | Failed. An induction case used a reserved Lean keyword. Renamed the constructor. |
| Descent | Sol | 49 | Failed. A negation rewrite had the wrong orientation. The final client also uses the fused oracle and reuses two geometry lemmas. |
| HistoryPaths | Terra | 34 | Failed. Product keys had no default comparator. Storage now composes dictionaries recursively. The repaired execution checks use ordinary guards. |
| Itinerary | Terra | 25 | Passed. Combined both visit requirements and two resource budgets before grouping. |
| Pipeline | Sol | 34 | Passed. The test needs a slower intermediate state to respect a resource budget. |
| Flux | Terra | 30 | Passed. One local identity covers arbitrary edits and loops. |
| SparseColumns | Sol | 42 | Failed. Proofs passed but the pretty-printer flattened a tuple in an expected message. Now checks values directly. The additive transformation layer also removes a distribution proof. |
| Obligations | Sol | 35 | Failed. Incorrect finite-set API, indicator sign and a simplification loop. Counting and event bounds now supply the sum calculation. |
| Marginals | Terra | 24 | Failed. Lean omitted section assumptions used only in the proof. Explicit inclusion fixed scoping. |
| Composite | Sol | 36 | Failed. The cache type varied by row. The repair stored each row's lookup function. The Tests layer now hides that choice. |
| CompositeTables | Sol | 32 | Passed with warnings. Scoped storage assumptions to the builder. |
| PaperCounts | Sol | 34 | Failed. A membership hypothesis needed normalization and an attempted reverse unfolding was invalid. Both were repaired. |
| Adaptive | Terra | 26 | Passed with warnings. Dropped an unused equality instance and simplification argument. |

Six of fourteen first invocations exited successfully, four without warnings.
All final clients are checked with warnings as errors. The last two successful
translations used interfaces introduced after earlier attempts. The tasks
differ, so the pass rates do not establish a general speedup. The
[matched comparison](AUTHORING.md#a-matched-proof-task) controls for the
statement on one smaller exercise.

Run `./machine Bench/LayerReplay.lean Bench/Interfaces.lean` for the combined
client and import boundary checks. Run `python3 -m Bench.verify` for the
entire preserved suite. The [guide](../Engine/LAYERS.md) distinguishes
proved backend operations from end-to-end machine bounds.

## Composition trials

The [design guide](../Engine/ABSTRACTIONS.md) explains which assumptions
belong in a mathematical interface. The [composition guide](../Engine/COMPOSE.md)
gives the concrete commands. These four trials concerned author effort on
specific interfaces. They were conducted before the open oracle layer was
introduced. They do not measure the latter.

| Draft | Author | Draft and Lean seconds | First result |
|---|---|---:|---|
| [Portfolio](Portfolio.lean) | Terra | 28 + 3 | Passed |
| [Records](Records.lean) | Terra | 35 + 2 | Passed |
| [Signals](Signals.lean) | Sol | 20 + 2 | Compiler comparison normalization failed |
| [Regional](Regional.lean) | Sol | 39 + 4 | Definitions in the wrong namespace for dot notation |

Times start at the dispatch timestamp and include coordination overhead.
The [first-submission record](../FIRST_ATTEMPTS.md) retains the original
outcomes. Run `python3 -m Applications.composition` to replay three
unchanged drafts and the Regional draft with just the namespace fixed.

In Signals the compiler treated `Nat.mod` and `%` as different arithmetic
atoms while validating nested comparisons. Normalizing named operations
fixed the compiler and the unedited draft. Regional defined methods
of `Problem` in its enclosing namespace. Lean looked under `Problem`
for each use of field notation, causing many errors from a single source.
The [current file](Regional.lean) also includes the intermediate
expected-cardinality and greedy-cardinality claims.

The [regional argument](paper/Regional.md) optimizes over three simultaneous
history constraints. For each station the number of rule slots in the
bound is the number of edges times 2(H+2)(T+2), plus one initial seed.
The generated bounds charge the setup once per station, including the
work of grouping destinations and populating the table. With n stations
and m regions, an additional r draws cost at most 2mr cached dictionary
reads. Greedy costs at most 2mr(2n+1) reads for r rounds because each
comparison scores two successors and the chosen successor is evaluated
again. The replay checks that the theorem statements expand back to
the input parameters. These are charged operation bounds. The resource
product can be large when the limits H and T are large.

[Records](Records.lean) keeps either one or two previous inputs, then
takes a running maximum. The independent-key compiler reserves a different
number of cells for each representation. [The checked corollaries](../Bench/Composition.lean)
show that both implementations satisfy the same source-level linear claim.
The [stage bounds](../Engine/StageBound.lean) relate the physical machine
theorem to logical input sizes.

## Using an oracle without committing to an implementation

The [ellipsoid solver](OracleDescent.lean) is a translation of the existing
cut argument to a stateful oracle. The [open loop](../Engine/OracleLoop.lean)
retains the geometric proof and permits the cut choice to depend on the
oracle's private history. The caller relies on the validity of each cut
and the price of a request. See [the abstraction guide](../Engine/ABSTRACTIONS.md)
for the substitution and amortization rules.
