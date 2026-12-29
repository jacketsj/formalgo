# Where the proofs failed

[Complete results](../RESULTS.md) · [New transaction compiler and trials](../Applications/README.md)

The [author guide](../Engine/README.md) describes the current interfaces.
These experiments and proofs are outside the human-reviewed Formalgo tree.
The [previous results](../BENCHMARKS.md) give the exact mathematical scope
of each larger problem.

At the end of this round the clean build audited 693 public and 281 private theorem
declarations across Bench, Workshop, Engine, MachineKit and MachineTests,
including Lean-generated declarations. Only standard axioms were found.
All 105 generated cases and the numerical checks passed.

## Evidence from the original 13 first attempts

[diagnose.py](diagnose.py) submitted the archived text to Lean again.
All 13 pass or fail outcomes reproduced. [diagnostics.json](diagnostics.json)
records primary locations and shortened messages. The original full outputs
are in [Bench/logs](../Bench/logs). The following edits are retrospective
tests on copies of the drafts. Passing means exit code zero, allowing lint
warnings. No theorem statement was weakened to make a replay pass.

| Draft | Cause of failure | Intervention or remaining issue |
|---|---|---|
| Breadth | Simplification of a cardinality bound stopped at `d + 1 ≤ n` with goal `d < n`. | Reducing the cardinalities and using arithmetic cleared the sole error. |
| Compare | The constant budget still appeared as a function application in an arithmetic goal. The two axiom errors were consequences of the failed proof. | Replacing the budget tactic with simplification cleared all three errors. Fixed-length recurrences now support `solve_iteration`. |
| Paths | Invalid anonymous-function syntax in a conjunction. A projection of a zero-fuel search and a rank projection also obscured the expressions used by arithmetic. | An explicit lambda and two changes of goal or hypothesis reduced the error count from three to zero. The new selection theorem handles induction and exhaustion. |
| Depth | Missing finite cardinality import, unapplied subset lemma and an explicit disjunction left after rewriting. | The import removed two errors. Applying the lemma and supplying the left disjunct cleared the remaining two. This draft ended at a traversal invariant. The later Trémaux result required more proof. |
| Trees | Three invalid uses of transitivity under minimal imports. Case splitting lost equations needed by the decreasing arguments for recursive merge. | Named natural-number lemmas and retaining both case equations cleared five errors. The subsequent expected-height analysis remains open. |
| Arithmetic | The direct proof mixed the recurrence with register equations, stream sizes and word bounds. Its final conversion also demanded a false identity in general, equating overheads of 8C and 7C. | The repaired proof uses an upper bound. A new trial used `byHalving` to prove a two-step contraction and let the compiler handle the rest. |
| Cover | A proof of linearity tried to infer total mass one for unconstrained weights. A rewrite changed the base of a power in the induction hypothesis. There were further positivity, syntax and inequality errors. | Finite laws now carry normalization and nonnegativity. Product and union lemmas support the moment and simultaneous-event trials. |
| Rounding | The one-step recurrence and empty list needed explicit simplification of the event definitions. Casts of successor and positivity arguments did not match denominator hypotheses. | The repaired client normalizes the casts and probabilities. The new probability API covers independent products but still leaves application-specific inequalities. |
| Cuts | Inner-product notation used the wrong scope. | Changing only the scope replaced three parse errors with seven deeper failures, including noncomputable definitions, casts and failed rewrites. A parse fix alone was insufficient. |
| Volume | Casting natural subtraction needed a side condition. A determinant lemma name was unavailable, and logarithmic inequalities had mismatched normal forms. | The final proof uses an explicit axis map, determinant facts and algebraic normalization. This was a mathematical development, beyond a syntax repair. |
| Metric, Padding, Weights | These three archived drafts checked on first submission. | Some claims were subsequently strengthened. In particular Weights initially proved convergence assuming choices, before the executable solver and its guarantee. |

## What counts as a machine result

One implementation boundary is working for independent requests. In
[Records](Records.lean) the source keeps an entire history at each key.
The command selects a proved fold law, emits one cell per key and derives
a time bound proportional to capacity plus request count plus one.
[Store](Store.lean) is byte-for-byte the previously rejected update in the
new trial. The compiler now constructs a proof for sums with the old
cell at any position, including conditional branches. Its fast path leaves
the algorithm's natural addition order intact in the source theorem.

A second boundary works for independent invocations of a recurrence.
[Geometric](Geometric.lean) proves the GCD recurrence once. Its two
commands generate the scalar theorem and a single traversal of a list.
If b is the transition bound, the list theorem allows a constant times
`1 + ∑ (b(x) + 1)`. This includes I/O and loop control. The quadratic
polynomial in [BatchBounds](../Engine/BatchBounds.lean) is used internally
for machine admissibility. It does not replace that time allowance.

The directed search, cursor traversal and randomized event proofs establish
mathematical results. They have no automatic translation to a mutable heap,
queue, graph layout or sampler. The existing connected undirected
[shortest-path lookup](../MachineTests/Reuse.lean) has distinct input
assumptions. The directed proof cannot inherit that theorem by name.
The [later transaction compiler](../Applications/README.md) handles data-dependent
indices within a bounded sequence of operations. General loop and sampling
lowering remain open. Numerical LP tests also leave
rounding error, precision and termination promises unresolved.

## Timed trials after the first diagnosis

Ten fresh sessions used Sol or Terra and had one submission before seeing
Lean output. Seven initial submissions compiled, five without lint warnings.
First submission means the exit code of the archived draft. The final
checked sources include repairs and later simplifications. Times are
whole seconds from recording the dispatch start to submission, then from
submission to Lean completion. The first interval includes orchestration,
and some trials ran concurrently.

| Trial | Model | Draft + check | First check | What was tested |
|---|---|---:|---|---|
| [Moment](Moment.lean) | Sol | 26 + 3 | Pass, 4 warnings | Boolean hit moment and exponential tail for independent draws. |
| [Cursor](Cursor.lean) | Terra | 18 + 2 | Pass | Full projected DFS result from local cursor progress and model advance. |
| [Geometric](Geometric.lean) | Sol | 31 + 2 | Pass | Fresh GCD proof with single and batch compilation. |
| [Store](Store.lean) | Terra | 22 + 2 | Fail | The old compiler recognized `old + x*x` only. The same original `x*x + old` source checks after the compiler fix. |
| [Order](Order.lean) | Terra | 28 + 1 | Pass | Single and batched minimum via guarded swap. |
| [Frontier](logs/Frontier/first.lean.txt) | Sol | 41 + 1 | Fail | A pattern used the keyword `prefix`. [Renaming it](logs/Frontier/repaired.lean.txt) cleared both parse errors and an unsolved goal. |
| [Greedy](logs/Greedy/first.lean.txt) | Terra | 21 + 1 | Fail | The local result definition was unfolded on only one side of `simpa`. An explicit [rewrite](logs/Greedy/repaired.lean.txt) worked. |
| [Records](Records.lean) | Terra | 19 + 2 | Pass | Named sum over structured histories with no source implementation. |
| [Simultaneous](Simultaneous.lean) | Sol | 34 + 3 | Pass, 1 warning | Simultaneous positive coverage and bounded load from a summed failure inequality, reusing Moment. |
| [Directed](Directed.lean) | Sol | 19 + 1 | Pass | Fresh Dijkstra loop with the revised postcondition rule. |

The earlier 3 of 13 and these 7 of 10 measure different tasks. In particular,
Cursor uses an existing step invariant and Directed uses existing candidate,
crossing-edge and settlement results. The three search trials were allowed
the same mathematical lemmas, although Frontier reproved several of them.
They prove the number of **successful selections**. This does not measure
the cost of enumerating candidates or maintaining a priority queue.
The two randomized trials establish a part of the cover argument, assuming
a finite law. No inference about one-shot success for an entire LP solver
follows from these numbers.

The evolution of the interfaces is visible in the saved source hashes.
`first.sha256` identifies the individual early interfaces tested by Moment,
Cursor and Frontier. `second.sha256` records the compiler used for Geometric,
Store and Order. `third.sha256` covers Greedy, Records and Simultaneous.
`final.sha256` records the last Directed trial. Replaced files are in
[snapshot](snapshot). The manifests identify library sources, not entire
environments. The two DFS lemmas used by Cursor were made public in
[Bench.Depth](../Bench/Depth.lean). Their proofs are unchanged.

## Reproduction from `AlgoFramework/`

* `python3 Workshop/report.py` checks the source manifests and prints the archived timings.
* `python3 Workshop/diagnose.py` builds the archived imports in a temporary directory and replays the old drafts and selected interventions.
* `./machine Workshop/Directed.lean Workshop/Records.lean` checks two individual examples.
* `python3 -m Bench.verify` rebuilds all current modules with warnings treated as errors, audits theorem dependencies, runs the 105 generated cases and checks the numerical examples.

The [first-attempt archives](logs) preserve the initial Lean output. Later
replays are separate from the timings. The tests do not certify the Python
frontend or provide running-time results for uncompiled programs.
