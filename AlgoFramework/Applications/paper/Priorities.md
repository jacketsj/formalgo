# Supplied priorities and ordered sets

Sol, medium, with only [the recursive service guide](../../Engine/DEVICE.md)
and [abstract tree contracts](../../Engine/TREES.md). The author must
define the data structure including both order relations, partition and
ordered union, prove their exact membership and validity contracts with
height charges, and use them to implement insertion and deletion with a
complete stream theorem. Priorities are supplied. Random balance is a
separate question.

| Draft | Author to receipt | Transfer | Check | First result |
| --- | ---: | ---: | ---: | --- |
| [01](../logs/BasicTreap01/first.lean.txt) | 123 s | 253 s | 2 s | Failed mathematical checking. |
| [02](../logs/BasicTreap02/first.lean.txt) | 128 s | 70 s | 1 s | Simplification changed the hypotheses of two contracts and the cost proof retained pair projections. |
| [03](../logs/BasicTreap03/first.lean.txt) | 113 s | 14 s | 1 s | The recursive proofs passed. The composed operation failed on hypotheses inside filtered sets and a simplified reply equality. |
| [04](../logs/BasicTreap04/first.lean.txt) | 150 s | 92 s | 1 s | Failed on membership equivalences and simplification of the public charge equalities. |
| [05](../logs/BasicTreap05/first.lean.txt) | 135 s | 181 s | 1 s | The operation contracts and charges passed. Two set membership equivalences remained. |
| [06](../logs/BasicTreap06/first.lean.txt) | 141 s | 75 s | 1 s | [Source and proof supplied](translations/OrderedUpdates.md). Failed on the split, decrease under a branch and height arithmetic. |

The first author proved the ordered union contract. The partition proof
referred to its own unfinished declaration in a termination obligation,
then simplification decomposed a pair expected by the continuation. The
client proof rewrote cost and value at once, losing the expression used
by its separate work lemma. Normalization of set membership also changed
the order of a disjunction.

The second author wrote the two operations, their exact charge equalities,
and a service that removes or replaces keys. Simplifying the recursive
body unfolded the named specification as well, splitting a conjunction
and expanding a relation on two subtrees. The arithmetic proof compared
heights of pair projections with heights of the components. A separate
diagnostic passed the mathematical checks by keeping both predicates
named and simplifying the projections together. The original attempt
still counts as a failure.

Independently checking the corrected draft through the stream compiler
took 12 minutes and 12 seconds. The resulting theorems have the original
state-dependent stream charge on all three targets. The compiler now
transports this charge through the input representation and provisions
the stream from its operation contract. This is diagnostic evidence
only. The author interface also now supports curried contracts with
`Recursive.verify₂` and an explicit resume rule.

The third author successfully used curried recursion for both
operations. In the client, arithmetic did not see the inequalities
inside two nested membership proofs. Simplification replaced a unit
reply equality with `True` before `change`. The revised guides show
how to pass bounds on all elements across a composition directly and
how to prove a transition with no informative reply. The original
draft stays in the archive.

The fourth author also verified both recursive operations. Three
cost identities simplified to projections of opaque procedure
descriptions. Defining the descriptions with `abbrev` sufficed for
all three. For the two set identities, `omega` could not combine
an arbitrary membership predicate with disjunctions and inequalities.
Using `grind` after reducing membership sufficed. A separate diagnostic
also checked upper-bound composition via `Charged.Within` and proved
the size estimate by bounding the added elements of the abstract set.
These diagnostic changes are excluded from the trial score.

The fifth author combined filters, unions and added elements. The
arithmetic decision procedure was left with disjunctions mentioning
membership of the original set. Changing just those two invocations
to `grind` passed mathematical checking. A second diagnostic used
`Tree.Slice` to keep a shared source, a filter and a set of additions.
That left only equivalences of inequalities. Both closed by `omega`.
The transfer in this trial included interrupted handoffs before the
complete source reached the checker.

Both repaired diagnostic proofs were lowered with the same new
workspace-sharing rule. For the fourth draft the entire check took
95 seconds, down from 546 seconds with separate argument workspaces
and 328 seconds after fusing arguments and returns. The fifth draft
with slices took 91 seconds. The same stack can serve different
procedures in sequence or in a branch when its type and initialization
are identical and each procedure restores the initial state. This
reduces proof size without imposing a restriction on client calls.
Incompatible layouts still use separate workspaces.

The sixth author read the source paper and the complete update
argument. Keeping and dropping part of a selection have different
proof arguments. The author supplied a validity argument to both.
The paired partition rule now proves both selections together. A
decrease proof also needed simplification inside each branch, and
the client reasoned about the height of a projection instead of
its reduced value. Curried output contracts address the latter.

After those proofs were corrected separately, the backend encountered
the author's request type with an optional payload. The compiler now
handles case selection within calls using the same constructor laws
as pure expressions. The corrected diagnostic passed all targets in
96 seconds. This gives no first-submission credit.
