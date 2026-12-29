# Thresholding a fractional assignment

Read the minimum complete consistent labeling relaxation preceding
Figure 3 in Krauthgamer and Roughgarden, [Metric Clustering via
Consistent Labeling, section 4.1](https://theory.stanford.edu/~tim/papers/decompose.pdf#page=16).
Use the deterministic threshold rule below.

## Claim and procedure

Take n>0 labels and m objects. The input is a row-major table of
natural entries x(i,j) in units of 1/D for D>0. Positive entries
are allowed by an arbitrary support relation, and entries at any
object total at most KD. For each member S of an arbitrary family
of sets of objects there are n natural scores y(S,j) with sum at
least D. For all i in S assume y(S,j) ≤ x(i,j).

Construct the binary m by n table retaining the entry at i,j exactly
when n x(i,j) ≥ D. Prove shape and the exact entry rule. Prove that
all retained labels are allowed, every S has a single label retained
at all its objects, and each object retains at most nK labels. Provide
time O(nm+n+1) on all three targets. The sets and scores are needed
only for the theorem.

## Proof

An entry exceeding the threshold is positive since D is positive.
For S some score must satisfy n y(S,j) ≥ D by averaging. Domination
then implies this label is retained at every i in S. At a fixed
object charge D to each retained label. The total charge is at most
n times the sum of its entries, hence at most nKD. Cancel D. Filling
the table scans each row and column once per entry.
