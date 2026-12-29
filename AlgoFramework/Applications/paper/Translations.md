# Translation trials

A fresh Sol author reads the linked source passage and the complete
mathematical argument in the handout. The handout resolves conventions,
edge cases and details that were implicit in the source. It contains
no Lean. In particular the author need not discover an algorithm, a
potential or a proof of termination. Record the first response before any feedback. The series runner
allows two further drafts with Lean diagnostics. The author may read only
the named references. Basic trials import
only a mathematical root, excluding standard algorithms and the optional
implementation library. An advanced composition trial may additionally
use named, independently proved subroutines. The tested algorithm
itself is always withheld. The [boundary
audit](../../Bench/AuthorBoundary.lean) lists the reviewed modules.

Each attempt starts from scratch. Require the entire stated claim and
the three model results. Report first-draft success separately from
success after feedback. All authors use GPT-6.2 Sol, medium.
Author time includes reading and drafting, plus the time from each
diagnostic to its revision. Check time includes Lean, the separate
derivation of all three targets and any wait for a checker.
No revision counts toward a first-draft success. The [original
suite](Repeatable.md) remains visible and includes the older prompts
with a mix of problem statements and sketches.

## Running a fresh trial

From the Lean project root, build the interfaces before timing.

```sh
lake build +Bench.AuthorBoundary +MachineKit.FunctionPlans +MachineKit.ProcessPlans
lake build +Engine.WithAveraging +Engine.WithEstimates +Engine.WithIncidence +Engine.BasicGeometry
lake build +Engine.WithStochasticEstimates
lake env python3 -B -m AlgoFramework.Bench.series OrderedUpdates
```

Give a new author the printed workspace and access to the specified paper
passage. Have them start with `python3 -B submit.py --read`, then
submit a complete Lean file via `python3 -B submit.py` on standard input. The
runner places top-level declarations in a private namespace and checks
the mathematics with only the reviewed local modules on the import path.
The reviewer receives the time, source, and diagnostics on stdout. Review
the exact statement, its hypotheses and the price before counting a pass.
Use the same workspace for revisions.
Omit the case names to freeze one copy of the interfaces for the whole
workload. Each workspace has a separate clock. A fresh invocation starts empty. It never appends an attempt to this repo.

## Workload

| Source and complete mathematical target | General references | Attempts |
|---|---|---|
| [Weighted matching, one-pass approximation and retained stack bound](translations/WeightedMatching.md) | [Folds](../../Engine/WRITING.md), [finite analysis](../../Engine/ANALYSIS.md) | — |
| [BFS, directed distances and absence](translations/Breadth.md) | [Local proofs](../../Engine/LOCAL.md) | — |
| [DFS, actual parent links and the Trémaux condition](translations/Depth.md) | [Local proofs](../../Engine/LOCAL.md), [links](../../Engine/LINKS.md) | — |
| [Dijkstra, time and key comparisons](translations/Shortest.md) | [Local proofs](../../Engine/LOCAL.md), [minimum selection](../../Engine/CHOICE.md) | — |
| [Farthest-first k-center](translations/MetricCenters.md) | [Finite analysis](../../Engine/ANALYSIS.md) | [05](../logs/BasicCenters05/first.lean.txt) |
| [Supplied-priority treap, split, ordered join, insertion, replacement and deletion](translations/OrderedUpdates.md) | [Procedures](../../Engine/DEVICE.md), [tree contracts](../../Engine/TREES.md) | [06](../logs/BasicTreap06/first.lean.txt) |
| [Near-linear (1+ε) packing LP solver from sparse input](translations/Packing.md) | [Finite analysis](../../Engine/ANALYSIS.md), [estimates](../../Engine/ESTIMATES.md) | — |
| [Capacity scaling by successive bits](translations/Scaling.md) | [Network conventions](translations/Network.md) | — |
| [Dinic's blocking-flow algorithm](translations/Blocking.md) | [Network conventions](translations/Network.md) | — |
| [Generic push–relabel with current arcs](translations/Preflow.md) | [Network conventions](translations/Network.md) | — |
| [Sparse cover from metric distances](translations/SparseCover.md) | [Affine systems](../../Engine/AFFINE.md), [probability](../../Engine/TAILS.md) | — |
| [Padded decomposition from metric distances](translations/Padding.md) | [Affine systems](../../Engine/AFFINE.md), [probability](../../Engine/TAILS.md) | — |
| [Multidimensional ellipsoid LP](translations/Ellipsoid.md) | [Indexed analysis](../../Engine/ANALYSIS.md), [estimates](../../Engine/ESTIMATES.md) | — |
| [Young, sequential width-independent mixed positive LP](translations/Young.md) | [Potentials](../../Engine/POTENTIALS.md), [composition](../../Engine/COMPOSE.md), [estimates](../../Engine/ESTIMATES.md) | — |

The three flow tasks also receive [incidence identities](../../Engine/INCIDENCE.md).
They require a feasible flow, a matching cut and the claimed running time.
Both metric tasks include forming and solving the constraints. For the
mixed LP, the input is the sparse instance. The output guarantee and
total work must hold together. The attempts column refers only to the
historical archive. Disposable submissions do not appear here.

## Earlier component exercises

[Width-dependent packing](translations/WidthDependentPacking.md),
[periodic sampling](translations/Periodic.md),
[fractional-cover rounding](translations/FractionalCover.md),
[thresholding](translations/Labels.md),
[cover rounding](translations/SparseCoverRounding.md) and
[partition rounding](translations/PaddingRounding.md) remain available
to reproduce earlier work. They are excluded from the whole-result
workload and cannot supply a score for a full solver.

## Historical first responses

These attempts predate disposable workspaces. Transfer measured delivery
from the former read-only author to the checker.

| Target | Author | Transfer | Check | Outcome |
|---|---:|---:|---:|---|
| [Treap 06](../logs/BasicTreap06/first.lean.txt) | 141 s | 75 s | 1 s | [Failed](../logs/BasicTreap06/output) at split, decrease and cost arithmetic. |
| [Periodic 01](../logs/BasicPeriodic01/first.lean.txt) | 120 s | 68 s | 1 s | [Failed](../logs/BasicPeriodic01/output) at the stopping condition and one adjacent pair. |
| [Metric centers 05](../logs/BasicCenters05/first.lean.txt) | 87 s | 37 s | 8 s | [Passed](../logs/BasicCenters05/output) with exact counts, both nearest-distance claims and the factor-two bound. |

All three authors read the linked paper passages. In the periodic trial,
simplification turned a negative test into a strict inequality, losing
the expression needed to select the correct branch. The adjacent-pair
proof simplified every assumption, including the one needed for
the same test. Keeping the tests intact sufficed in a separate
three-target diagnostic. The next abstraction separates a guarded
update from its scan so neither proof needs that branch manipulation.
