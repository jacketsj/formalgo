# Metric k-center

A fresh author has [the guide to finite histories](../../Engine/ANALYSIS.md)
and the mathematical argument below. No previous solution or optional
library is available. Only `Engine.BasicAnalysis` may be imported.

For n and k positive, read n−1, k−1 and a flat row-major table of
natural distances. Assume symmetry, the triangle inequality and zero
diagonal. Return counts c of total k and a distance v at every point.
Each v(x) must be realized by a positive-count point and bound the
distance to every such point from below. For every radius r admitting
a cover by k centers prove v(x) ≤ 2r everywhere. Allow repetitions
and k > n. Bound the work on all inputs by O((n+1)(n+k+1)).

Start with zero counts and each row's maximum. Select a point with
largest current distance, increment its count and take coordinatewise
minima with distances to the selected point. After k rounds the
histogram and running-minimum laws give exactness. Among the first
k+1 mathematical choices two are in one competitor ball. At the later
choice the maximum is at most 2r by the triangle inequality. Distances
can only decrease. The algorithm needs just k rounds.

| Draft | Author | Transfer | Check | Result |
|---|---:|---:|---:|---|
| [01](../logs/BasicCenters01/first.lean.txt) | 84 s | 40 s | 1 s | [Failed](../logs/BasicCenters01/output) to infer which scalar trajectory is observed at a fixed coordinate. |
| [02](../logs/BasicCenters02/first.lean.txt) | 74 s | 33 s | 1 s | [Failed](../logs/BasicCenters02/output) at the trailing deployment command. |
| [03](../logs/interrupted/BasicCenters03-start) | — | — | — | Automatic approval review rejected the author's submission. Excluded from scoring. |
| [04](../logs/BasicCenters04/first.lean.txt) | 72 s | 205 s | 8 s | [Passed](../logs/BasicCenters04/output) on all three targets. |
| [05](../logs/BasicCenters05/first.lean.txt) | 87 s | 37 s | 8 s | [Passed](../logs/BasicCenters05/output) with the [lecture and full proof](translations/MetricCenters.md). |

The first author gave the correct recurrence. Elaborating an application
of `min_attained` required Lean to recover `fun t => v t x` from
`v (t+1) x`. This higher-order inference failed. In a separate
diagnostic the recurrence was stated once as a `History.Running`
with named observations. Its projections give all three required
bounds. That version checked on all targets in eight seconds. The
first submission still counts as a failure.

The second author used `History.Running` successfully and copied the
trailing deployment command from the guide. The checker had required
a comment marker to move the request into the compiler environment.
It now sends trailing `build_all` lines to the same second phase without
changing the author's command. The unedited file passes on replay and
is included in the compatibility checks. The original score stands.

The third answer came back in chat. Its theorem and all three model
statements checked separately in memory. The isolated submission was
interrupted before it could be archived.

The fourth author had the mathematical sketch above. The long transfer
includes resuming a previous session after the author had returned.
The author's file includes the full claim with no restriction on k.
