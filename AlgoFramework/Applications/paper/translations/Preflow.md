# Generic push–relabel

Read [Goldberg, Tardos and Tarjan, Network Flow Algorithms, sections
2.2–2.3](https://www.cs.cornell.edu/people/eva/Network.Flow.Algorithms.pdf#page=9)
through Lemma 2.3.2. Use the [network convention](Network.md).
Prove the common certificate and O(n²(m+1)) total work on all three
targets. Any active-vertex order is allowed.

## Updates

Saturate each original edge out of s and give every other edge zero
flow. Store excess as net inflow. Set h(s)=n and all other heights to
zero. Keep a stack of the active vertices, the nonterminals with
strictly positive excess. No repeats are needed. A popped vertex u
remains in hand until discharged or relabeled. A neighbor is added
only when a push takes it from zero to positive excess and it is a
nonterminal. Put u back after a relabel if its excess is positive.

For each vertex keep a cursor in its incidence list. Push on a positive
residual arc u→v if h(u)=h(v)+1, sending the smaller of its capacity and
u's excess. Advance past exhausted or inadmissible arcs. If u is still
active and its list ends, set its height to one more than the minimum
height of a residual neighbor, and rewind the cursor. Retain the cursor
between discharges. At an empty stack with nobody in hand, finish by a
residual search from s.

## Invariants and termination

The preflow respects edge bounds and every vertex except s has
nonnegative excess. Pushing preserves this by the local balance law.
Every active u can reach s in the residual graph. Otherwise its reachable
set omits s, has positive total excess, and every edge entering it has
zero flow (a positive flow would be reversible). This is impossible by
summing net inflows. Thus a relabel has at least one candidate.

Maintain h(a) ≤ h(b)+1 for each residual arc a→b. This holds initially
because no residual arc leaves s. A push can create only a reverse arc
satisfying the inequality. A relabel with no admissible arc strictly
increases h(u) and preserves validity in both directions. A skipped
positive arc has h(u) ≤ h(v) and remains inadmissible while u's height
is unchanged. If a skipped zero-capacity arc becomes positive it is
through a push from v, which requires h(v)=h(u)+1. This explains why
the cursor test suffices and why no skipped arc is needed before reset.

A simple path from active u to s bounds h(u) by 2n−1. This bound also
holds immediately after a relabel because u stays active. Heights only
increase. At termination there is no active vertex, so the flow is
feasible. An s-to-t path would need at least n arcs by the label
inequalities, contradicting the existence of a simple such path.
Apply the common certificate proof.

## Work

Each vertex relabels at most 2n times. Each list is scanned at most
once between relabels and once more to compute the new minimum. The
total number of inspected and skipped entries, excluding pushes, is
O(nm+n). Consecutive saturating pushes on a fixed oriented edge require
an intervening reverse push. The two height equalities force the
original tail's height to increase by at least two before the second
saturation. Thus O(nm) pushes saturate, including ties.

Consider the sum of heights over active vertices, including the vertex
in hand. Its initial value is zero and it remains nonnegative. Total
increase caused by relabeling is at most 2n² by telescoping each height.
Each saturating push adds at most 2n. Each other push deactivates its
tail and can activate only its head, one level below. This lowers the
sum by at least one. Thus there are O(n²(m+1)) pushes of all kinds.
Stack changes cost constant work per push or relabel. Adding initialization
and the final search proves termination and the claimed time.

## A second legal schedule using complete passes

For a short translation prefer this scheduling proof of the same generic
push–relabel result. It uses the paper's pushes, exact minimum relabels,
initial conditions, two outputs and time bound. The scheduling argument
below is an alternative to maintaining current arcs. Use either schedule.
The general lemmas you can use are listed at the end of INCIDENCE.md.

Represent the incidence table by rows and a flat enumeration A of those
same entries. The raw input promise can give both views, with A equal to
rows.flatten, length 2m, and every direction present. No dynamic information
is supplied. In particular, no order depending on a computed state is input.
Use the flat view for passes, even if there are many isolated vertices.
Use the rows for the final search.

Keep just the bounded edge vector with its signed balances and the height
vector. A pass visits each direction a once, in order. If its tail is active
and one higher than its head, send the largest amount allowed by balance and
slack. A zero amount does nothing. At the end of the pass choose a vertex
u of highest active height. Use priority h(v)+1 if active and 0 otherwise.
Take a maximum among the tails in A and the seed s. Every active vertex
has an outgoing direction by the supply argument, so this is a global
maximum. If the winning priority is zero, leave the state unchanged.
Otherwise replace h(u) by the minimum of h(head a)+1 over outgoing positive
directions from u. The minimum exists. An equal replacement is a no-op
and a strict increase is a legal relabel. Run 4n²+2n+1 passes, then perform
the final residual search. No queue, saved cursors or nested discharge
loop occurs in this schedule.

For the pass proof fix the old maximum priority H > 0. Maintain the common
invariants, unchanged heights and the bound priority ≤ H everywhere.
Each nonzero send can activate only a strictly lower vertex, with new
priority < H. Therefore anyone of priority H after a visit already had
priority H before it. The obligation installed for a visited direction
is that if its tail still has priority H and is one higher than its head,
its slack is zero. This follows by exhaustion. It persists because only
the reverse direction can gain slack, and that direction goes uphill.
Apply Sweep.complete. A pass starting at H=0 is stationary by fold induction.

After the sweep H' ≤ H. If H'=H>0, every eligible outgoing positive
direction of the winner has strict slack in the label inequality, so
the minimum replacement is strictly larger. Otherwise the maximum already
fell. In all cases the new labels are valid. The new height is below
2n by the same path-to-supply bound applied after the update. The sum M
of all heights is at most 2n². A replacement increasing the selected
height by d increases M by d, and increases H' by at most d. Thus across
one whole round M never decreases, H grows by at most the increase in M,
and unchanged M implies strict decrease of H when H>0. Apply
iterate_by_drift with primary M and secondary H.

Each pass costs O(|A|+1), including selecting the winner and computing
the minimum, even if n is much larger than m. Computing each initial
balance directly by summation costs O(n(m+1)) in total, which fits.
The final search and output cost O(n+m). Give a bound in raw input lengths
for build_all and derive the requested polynomial estimate on valid inputs.
