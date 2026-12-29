# Algorithm trials and compiler results

[Complete results across all rounds](RESULTS.md) · [All timed submissions](FIRST_ATTEMPTS.md)

The [next tooling pass](Workshop/README.md) reproduces the first-draft failures, records ten fresh trials, and adds compilers for per-key histories and batches of recurrences.

This is the follow-up to the [initial trials](TRIAL_RESULTS.md) and the
[store compiler](MACHINE_TOOLING.md). All new code is separate from the reviewed library,
LLM-generated, and has not received human review.

The original clean run built all 18 Bench clients, audited 487 public theorem
declarations across Bench, Engine, MachineKit and MachineTests (including
compiler-generated declarations), and found only standard axioms. All 105
compiled replay checks passed. The numerical tests covered four finite
metrics and bounded LPs in dimensions 1, 2, 4 and 8.

## Results at a glance

| Problem | Universal Lean result | Implementation evidence and limits |
| --- | --- | --- |
| BFS | [Completeness](Bench/Breadth.lean) proves that after n layers each answer is shortest or genuinely unreachable. The proof injects shortest prefixes into vertices. | The proved layer solver scans predecessors. The [queue version](Bench/graphs.py) scans CSR adjacency lists and has compiled replay tests. Its linear-time implementation still needs an equivalence proof. |
| DFS and Trémaux trees | [Cursor DFS](Bench/Depth.lean) proves exact equality with the earlier traversal, including its chosen discovery paths. For symmetric adjacency lists the reached component is closed, every non-root has a parent, and adjacent reached vertices have comparable paths. | At most 2V + 2L + 1 abstract probes, pops and tests, with L counting adjacency entries including duplicates. The compiled parent-array client is tested. The Lean cost treats table operations abstractly. |
| Dijkstra | [Executable directed solver](Bench/Paths.lean) handles zero weights and unreachable vertices. It checks at most (V−1)V² ordered pairs. [Existing solver lookup](MachineTests/Reuse.lean) yields actual O(E + V log V) Word RAM and Real RAM theorems for connected undirected simple graphs with valid sources. | [Directed heap version](Bench/graphs.py) has tested lazy deletion and strict relaxations. Its heap implementation and the verified pair-scan algorithm have separate evidence. |
| Treap | [Split](Trials/Treap.lean), [merge, fresh insertion and deletion](Bench/Trees.lean) preserve membership, BST order and min-heap order. Comparison bounds are h, h₁+h₂, 4h+2, 2h. | [Mutable program](Bench/treap_program.py) checks operation results and the final tree against independent oracles. Priorities come from the input. Expected height under random priorities and machine-time bounds are open. |
| Sparse covers | [Finite rounding](Bench/Cover.lean) proves simultaneous radius, ball coverage and overlap at most B under an explicit inequality on the rounds and LP load. | [Numerical LP and rounding](Bench/clustering.py) validates the reconstructed grid, checks that inequality exactly, and returns a checked cover or explicit failure after bounded retries. |
| Padded decompositions | [Partition theorem](Bench/Padding.lean) gives radius Δ and, for each point, probability at least q/4 of padding its r/2-ball under n independent draws. | Same LP client, with a search over input distances for a feasible closed-ball radius. The proof assumes feasible grid weights. It does not certify optimality of the numerical LP or a source of independent bits. |
| Packing LPs | [Multiplicative weights](Bench/Weights.lean) proves feasibility and a quantitative objective guarantee for an executable rational solver with unit right-hand sides, unit objective weights and coefficients in [0,1]. | [Vector implementation](Bench/Cached.lean) stores weights, loads and counts and proves its output equals the mathematical solver's. Exact rational arithmetic can grow in bit length. No near-linear machine bound. |
| Ellipsoid LP method | [Central cuts](Bench/Cuts.lean) in real inner-product spaces retain feasible points. [Volume](Bench/Volume.lean) proves the determinant formula, contraction, and a cut-count bound from a geometric inner-ball promise. | [Numerical implementation](Bench/ellipsoid.py) checks witnesses and separating certificates with exact fractions and can return unknown. Floating updates and objective bisection are separate from the Lean proof. |
| Other domains | [GCD](Bench/Compiled.lean), [maximum](Bench/Compare.lean) and [record permutation](Bench/Backend.lean) have unconditional TD Word RAM theorems. | [Queue](Trials/Queue.lean), [persistent store](Trials/Store.lean), [binary counter](Trials/Counter.lean), [codec](Trials/Codec.lean) and [random index](Trials/RandomIndex.lean) retain their earlier abstract cost or probability results. |

## Where implementation work disappeared

The [mathematical client](Bench/Recurrence.lean) imports just the source
contract. It specifies a recurrence, proves preservation of the GCD and proves
that two transitions more than halve the second argument when both steps
are needed. The client has 51 lines. The [direct proof](Bench/Arithmetic.lean)
has 172 lines including locals, I/O, bounds and lowering. The complete
compilation request in the second file is

```lean
derive_machine fast from correct
```

The conclusion holds on every pair of natural numbers. The time allowance
is C times (2 · size(b) + 1), where size is the binary digit count of the
second input. The selected operations come from the generated instructions.
[Compare](Bench/Compare.lean) uses the same backend for a single conditional swap.

The [iteration contract](Engine/Iteration.lean) works over an arbitrary state
and output type. The [register backend](Engine/Compile.lean) currently handles
pairs of naturals returning a natural. [Scalar instances](Engine/Scalars.lean)
cover projections, zero, one, division, remainder and strict comparison.
Instances prove that intermediate values fit. [Growth rules](Engine/Bounds.lean)
handle constants, coordinates, size, addition, multiplication by a constant
and maximum. [Execution](Engine/Execute.lean) charges four steps per transition
and four for I/O and the final test. A new backend can register a theorem with
`@[machine_lift]`. It must take the source proof as its only explicit input
and produce a complete machine claim. Dependencies and the theorem type are
checked before the command reports success.

## What the graph and tree programs establish

[Lowering](Engine/lower.py) consumes a small language with Python syntax.
The author writes reads, writes, array accesses, branches and loops. The
compiler allocates slots and temporaries, including reloading array reads
in loop conditions. The semantics are natural-number AlgoIR arithmetic.
A successful replay consumes the entire input. Underflow, out-of-range
loads, invalid stores, exceeding the cap and exhausted fuel reject the run.
The lowerer itself is unverified. Its Python execution is only a test oracle.

[Replay](Engine/Run.lean) returns a state, step count and an erased proof
of Formalgo's original `Exec` relation. The generated Lean file checks
well-formedness, runs 105 comparisons against reference outputs and uses
`decide +kernel` to certify one concrete execution per program. The graph
clients also compare with [the proved algorithms](Bench/References.lean)
on shared inputs. These tests can expose incorrect lowering and algorithm
errors. They establish no uniform complexity result by themselves.

| Program | Cases | 8 | 16 | 32 | 64 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Queue BFS | 29 | 404 | 788 | 1410 | 2782 |
| Cursor DFS | 29 | 726 | 1430 | 2838 | 5654 |
| Heap Dijkstra | 29 | 793 | 1584 | 2769 | 6166 |
| Mutable treap | 18 | 555 | 955 | 2287 | 5458 |

Numbers are AlgoIR source steps on the first four seeded inputs, including
allocation. Graph sizes count vertices with 2V generated edges, adding the
reverse entries for DFS. Treap sizes count requests, including final snapshot
cost in the totals. They are single workloads, with no averaging.

[The lifting theorem](Engine/Lift.lean) connects an all-input execution
guarantee to `SolvableWithin`. The general route needs a bound and correctness
for the emitted program on every encoded input. The recurrence compiler
discharges the corresponding implementation obligations once for a family.
For the graph and tree clients the unresolved work is the representation
relation linking each fast state to the abstract traversal or tree, preservation
of that relation under each method, and a sufficient bound for every input.
In particular the tests supply well-formed CSR. An all-input proof also
needs an appropriate input type and encoding or validation of malformed data.

## Approximation and numerical details

The metric clients use the LP and coordinated rounding approach in
[Krauthgamer and Roughgarden, Metric Clustering via Consistent Labeling, §§2–4](https://timroughgarden.org/papers/decompose.pdf).
The [rounding proof](Bench/Rounding.lean) analyzes the event that one draw
captures the point and every other draw misses its whole ball. A hit anywhere
in the ball forces the sampled threshold below the corresponding x weight
at its center, by LP consistency. This bounds the hit probability by 1/n.
[Expansion](Bench/Metric.lean) then yields a partition with singleton leftovers.
The q/4 bound is the proved finite-grid guarantee for this implementation.

For sparse covers, Lean uses the moment of 2 raised to the number of hits
at a point. A sufficient condition is

```text
n · ((1 − 1/n)^T + (1 + K/n)^T / 2^(B+1)) < 1.
```

The executable selects T = ceil(n log(4n)), B = ceil(3TK/n) and checks
the condition using exact rationals. The relative guarantee is against the
supplied feasible load K. LP recovery can fail and reports that explicitly.

For m rows, positive η, T rounds and any distribution on columns whose
row loads are at most ρ, the rational packing solution has mass at least

```text
T / ((1 + η)ρT + (log m + 1)(1 + η)/η).
```

For the ellipsoid method, each central cut in dimension d ≥ 2 reduces
log volume by at least 1/(2(d+1)). A final ellipsoid still containing a ball
of radius r after starting at radius R implies at most
2d(d+1) log(R/r) cuts. The numerical solver requires a supplied outer bound.
It treats the input floats as exact binary rationals for certificate checks.
Exhausting the iteration budget alone cannot certify infeasibility.

## Reproduce

Run from this directory with the built Formalgo checkout and Python with
NumPy and SciPy. The main verification command uses a fresh local build
directory. It imports all benchmark groups and standalone audits and checks
the transitive dependencies of public and private theorem declarations.

```bash
python3 -m Bench.verify
python3 Bench/report.py
./machine Bench/Compiled.lean
python3 -m Bench.generate > /tmp/Emitted.lean
./machine /tmp/Emitted.lean
```

[Archived drafts](Bench/logs) include the original source, diagnostic log,
exit code and timestamps. Three of twelve GPT-6.2 Sol drafts passed the
first check. One GPT-6.1 Terra draft needed a proof repair. The first checks
are per subtask. They preceded some of the stronger follow-up theorems in
the final files. The overall result is **3/13**, with all final clients
checked after repairs. The first-pass successes were Metric, Weights and
Padding. Padding and Cover recorded the start and submission in the same
second, so their drafting times are unavailable. Compilation times are
separate. Authored and untimed follow-ups are excluded. This exercise used
different agents and tasks from the earlier four targeted checks. Treat the
scores as diagnostics for proof design.
