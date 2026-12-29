# Independent algorithm proofs

Each attempt here starts with a clean author context, a mathematical
target and the named general reference material. The author has no
access to standard algorithms, optional library implementations,
previous drafts or interactive feedback. [Bench.one](../../Bench/one.py)
first checks that the source uses the basic mathematical environment.
A separate importer then derives the requested running time and
correctness statements for each of the word, integer and real models.
A failed source or deployment is a failed submission. Review of the
mathematical statement is also necessary. A previous proof that still
compiles is compatibility evidence only.

## Breadth of the current trials

The target list comes from the [earlier full suite](FreshSuite.md).
The table counts every isolated basic attempt in this series, including
failures before guide or interface changes. The last column gives the
two latest successful drafts where available, in seconds from dispatch
to submission plus seconds for checking. When present, an extra middle
number is transfer time from a read-only author. All use GPT-6.2 Sol, medium.
The [complete archive](../../FIRST_ATTEMPTS.md) also includes older
trials under different conditions.

| Mathematical target | First submissions passing / tried | Most recent successful drafts |
| --- | ---: | --- |
| [BFS with exact distances and FIFO work](Graphs-C.md) | 2/6 | 70 + 13, 56 + 13 |
| [DFS with parent paths and no cross edges](Graphs-G.md) | 2/5 | 46 + 23, 60 + 22 |
| [Dijkstra with heap and comparison bounds](Choice-A.md) | 2/2 | 56 + 119, 45 + 119 |
| [Split, merge, insert and delete for supplied-priority trees](Priorities.md) | 0/6 | |
| [Fractional labels, thresholding and bounded load](Labels.md) | 2/2 | 80 + 77 + 5, 83 + 67 + 5 |
| [Sparse metric cover from fractional data](Coverage.md) | 2/3 | 85 + 84 + 4, 79 + 74 + 5 |
| [Random partitions and padding](PaddingTrials.md) | 1/3, one interrupted | 138 + 67 + 21 |
| [Approximation for a packing LP](PackingTrials.md) | 1/5, one interrupted | 92 + 58 + 40 |
| Multidimensional ellipsoid solver | — | |
| [Amortized two-list FIFO](Services.md) | 2/6 | 37 + 8, 38 + 8 |
| [Bounded stack with refinement](Services.md) | 2/5 | 44 + 7, 53 + 16 |
| [Versioned dictionary with rollback](Versions.md) | 2/4, one interrupted | 132 + 129 + 29, 97 + 35 + 30 |
| [Uniform three-way index with finite retries](Probability.md) | 2/4 | 46 + 2, 47 + 3 |
| [Binary increment, carry and amortized bit changes](Streams.md) | 2/8, one interrupted | 73 + 3, 63 + 2 |
| [Run-length codec and round trip](Sequences.md) | 2/4 | 56 + 5, 68 + 5 |
| [In-place reversal preserving a disjoint list](Traversals.md) | 2/3 | 58 + 59 + 2, 51 + 52 + 2 |
| [Euclidean algorithm with a logarithmic bound](Arithmetic.md) | 2/4, one interrupted | 71 + 6, 96 + 45 + 5 |
| [Threshold refresh under interleaving](Refresh.md) | 2/6 | 38 + 35 + 3, 52 + 38 + 3 |
| [Adaptive substitution with a price guarantee](Substitution.md) | 2/2 | 75 + 64 + 2, 55 + 61 + 2 |
| [Metric k-center](Centers.md) | 2/4, one interrupted | 72 + 205 + 8, 87 + 37 + 8 |

See [translation trials](Translations.md) for the trials with a
supplied primary or textbook passage, a complete mathematical argument
and the additional flow tasks. Treap 06 appears in both tables and
is just one attempt.

A dash means the target has no submission in this protocol. Two
successes are useful replication, with too little evidence for a
high-confidence estimate of the next author's success probability.
For current compatibility run `python3 -B -m Bench.retained`
in `AlgoFramework`. That command preserves all scores and never writes
a repaired source into the archive.
