# How much can an agent prove on its first submission?

[Complete results across all rounds](RESULTS.md) · [All timed submissions](FIRST_ATTEMPTS.md)

**Follow-up**. [The next round](BENCHMARKS.md) revisits every problem in
the list. Its directory contains separate clients, compiler tests and a
first-submission archive. The measurements below describe the original round.

17 December 2026 · [Compiler design](COMPILER_DESIGN.md) · [Protocol](Trials/README.md)

**Sol passed 4 of 9 first submissions. Terra passed 0 of 2.** Of the seven
Sol submissions covering the named graph, data structure and LP topics,
two passed immediately. The versioned store and codec also passed.
Six failures needed local Lean proof repairs, and one needed an executable
enumeration. The one-shot goal remains open. All eleven clients now check
within the scopes below.

## Protocol and timings

I froze the generic [CompilerLab modules](Trials/library.sha256) before the
first round. Each trial had a fresh agent context, one problem, access to the
generic interfaces, and one submission with no Lean feedback on the candidate
beforehand. Agents could consult generic APIs. The client files contain their
own definitions and proofs. There are no client-specific modules in the library.

The two models were GPT-6.2 Sol and GPT-6.1 Terra. Each row is a single
observation. Timings are wall-clock seconds from the assigned launch timestamp
to the runner's timestamp, then through verification. They include scheduling,
file reads and startup, with multiple agents running concurrently. Times use
whole-second UTC clocks. The trial sizes and models differ. This is a diagnostic
exercise, not a comparison of model performance.

| Client | Agent | To submission | Lean | Lines | Errors | First check |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| BFS | Sol | 99 s | 2 s | 133 | 4 | Failed |
| Queue | Terra | 19 s | 1 s | 53 | 5 | Failed |
| DFS | Sol | 121 s | 1 s | 173 | 2 | Failed |
| Treap | Sol | 66 s | 1 s | 118 | 0 | Passed |
| Dijkstra | Sol | 83 s | 2 s | 160 | 0 | Passed |
| Packing | Sol | 106 s | 6 s | 179 | 5 | Failed |
| Ellipsoid | Sol | 68 s | 1 s | 145 | 3 | Failed |
| Labels | Sol | 91 s | 4 s | 100 | 1 | Failed |
| RandomIndex | Terra | 22 s | 2 s | 28 | 1 | Failed |
| Store | Sol | 34 s | 1 s | 85 | 0 | Passed |
| Codec | Sol | 32 s | 1 s | 86 | 0 | Passed |

The median time from assigned start through the first Lean check was **69 seconds**.
The exception count comes from the first Lean diagnostics. Fixing an earlier
error can reveal later ones. Archived drafts, outputs and timestamps are in
[Trials/logs](Trials/logs). The live files below include my repairs.
An accepted proof of a restricted claim counts only as an accepted submission.

## Exact scope after repair

| Client | Checked claim | Remaining boundary |
| --- | --- | --- |
| [BFS](Trials/BFS.lean) | Synchronous layers on a finite directed graph. Every returned distance is globally shortest. An absent entry rules out walks up to the supplied depth. | Scans predecessors. The work model permits quadratic work per layer. No proof of the depth required for complete exploration. |
| [DFS](Trials/DFS.lean) | Actual stack traversal on finite symmetric adjacency lists. The root is reached, the reached set is closed under adjacency, every reached non-root has a parent extending its path, and edge endpoints have suffix-comparable paths. This is the no-cross-edge property. | One adjacency search is one charged operation, regardless of its length. |
| [Dijkstra](Trials/Dijkstra.lean) | Shortest distances and unreachable vertices for finite directed graphs with natural weights including zero. | Minimum crossing-edge selection uses classical choice. This is a mathematical client of that operation, with a count of tests and settlements. A priority queue implementation is still needed for an efficient executable. |
| [Treap](Trials/Treap.lean) | Split at any key preserves strict key order and priority order, partitions exact key-priority membership, and costs at most the tree height in key comparisons. | Supplied priorities. Merge, randomized balance and expected logarithmic height remain open. |
| [Queue](Trials/Queue.lean) | All sequences on a two-list FIFO starting empty agree with a list model. The total charge including reversal is at most twice the operation count. | Amortized list operation model. |
| [Packing](Trials/Packing.lean) | A feasible axis solution for nonnegative rational packing LPs with explicit coordinate bounds. For n columns its score times n bounds every feasible score. At most n(m+1) row and column visits for m rows. | A weak approximation. No multiplicative weights convergence, bit complexity, or near-linear solve guarantee. |
| [Ellipsoid](Trials/Ellipsoid.lean) | Rational one-dimensional central cuts with a checked scan for violated constraints. A containing interval and a positive-width promise for nonempty instances permit a finite feasibility decision after sufficiently many halvings. | The volume and containment argument in multiple dimensions, singleton feasible sets and precision management remain open. |
| [Labeling](Trials/Labels.lean) | Given fractional data, threshold rounding with L labels gives at most L·K labels per point and covers every required set. Under the stated normalization and positive common mass, a uniform seed label with fallback achieves at least 1/L consistency probability per set. | This is a direct mathematical proof using Mathlib alone. It does not exercise the framework. No LP solver, metric adapter, logarithmic approximation, or efficient finite sampler is proved here. |
| [Random index](Trials/RandomIndex.lean) | Uniform choice among three outcomes with at most 2n flips, failure probability 4⁻ⁿ, and probability (1−4⁻ⁿ)/3 for each output. | Explicit rejection at the retry limit. The uniformity proof was added after the original submission. |
| [Versioned store](Trials/Store.lean) | A persistent log with LIFO snapshots and rollback agrees with a functional model on every command sequence. Read comparisons are bounded by the sum of active log lengths at reads. | No memory bound or accelerated lookup. |
| [Run-length codec](Trials/Codec.lean) | The encoder coalesces adjacent equal symbols. Decoding an encoded list recovers it with combined charge at most three times its length. | Visits and emissions are priced. No physical tape or canonicality theorem. |

The labeling problem uses the consistent-labeling formulation of
[Krauthgamer and Roughgarden, *Metric Clustering via Consistent Labeling*](https://timroughgarden.org/papers/decompose.pdf).
The checked factors above are weaker than the paper's results. I grouped sparse
covers and padding into one submission. The LP trials are useful evidence about
proof ergonomics at this level and do not settle the proposed fast algorithms.

## What failed and what changed

- BFS needed natural-number reflexivity names available under its imports and
  normalization of a finite index. DFS needed explicit predicate arguments,
  projection reduction, the right direction of symmetry and a stable name for
  an old-state hypothesis. These were the largest proof-edit differences among
  the graph clients.
- The queue proof needed arithmetic normalization and explicit removal of final
  potential. I also proved the model's uniform total charge. A later generic
  rule, `Refines.fixed_price`, handles this last step for any representation.
- Packing used `Finset.univ.toList` in executable code. Replacing this single
  definition with `List.finRange` resolved five diagnostics. The proof was
  already sufficient.
- Ellipsoid needed a direct work inequality and reduction of a match on the
  final state. Labeling needed the same normalization of division on both
  sides of an inequality. The random-index proof had treated a distributive
  law as definitional equality.

## Follow-up on a separate generic interface

I kept the first round fixed. The new [Staging modules](Trials/staging.sha256)
add verified substitution and composition, a backend boundary, and generic
rules for fixed prices and logical projections. The follow-up tasks differ from
the first round, so the scores cannot measure a before-and-after effect.

| Client | Agent | To submission | Lean | Lines | Errors | First check |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| Integration | Sol | 39 s | 2 s | 46 | 0 | Passed |
| Euclid | Terra | 23 s | 5 s | 27 | 1 | Failed |
| Counter | Sol | 27 s | 1 s | 82 | 1 | Failed |

- [Integration](Trials/Integration.lean) succeeded in one submission. It derives
  a word RAM bound from a loop, **two assumed valid passes**, representation
  and I/O conditions, scope and polynomial bounds. Packaging those common
  backend obligations led to [Backend.link](Staging/Backend.lean).
- [Euclid](Trials/Euclid.lean) now proves GCD correctness and at most 2b+1
  charged steps/tests. The draft rewrote a recursive theorem indefinitely.
  One directed rewrite closed the mathematical step.
- [Binary counter](Trials/Counter.lean) now proves the count and a bound of
  two bit changes per increment amortized from empty. A direct reflexivity
  proof replaced a failed decision procedure on an open expression.

**Decision.** Keep local contracts and pass composition. Expose the smallest
applicable rule to the client. Let a checker report unimplemented operations,
abstract prices, missing range facts and unresolved accuracy assumptions
separately. Measure the next design on fresh tasks with agreed theorem statements.
Require both first-check success and the promised scope. A one-line application
of a theorem that assumes the hard step is evidence for composition only.

## Reproduction

From `AlgoFramework/`, run `python3 verify_lab.py`. This checks every final
module from a fresh temporary build directory and audits its public theorem
dependencies. The clean run checked **35 modules and 106 public theorems** with
standard axioms only. Compiler diagnostics for the original submissions remain
in the archive. Use `python3 Trials/report.py` and
`python3 Trials/report.py --followup` to regenerate the tables.
