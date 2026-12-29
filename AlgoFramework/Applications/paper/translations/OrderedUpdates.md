# Ordered updates with supplied priorities

Read the top-down split and join on pages 3–4 of Blelloch and Reid-Miller,
[Fast Set Operations Using Treaps](https://www.cs.cmu.edu/~scandal/papers/treaps-spaa98.pdf#page=3).
This exercise changes the tie rule and priority convention, and uses
two disjoint outputs for each split. It asks for deterministic
height bounds under arbitrary priorities. No distributional assumption
or expected balance claim is involved.

## Claim

Store a set of (key, priority) pairs of naturals in a binary tree,
starting empty. Strictly smaller keys go left and strictly larger keys
go right. A node's priority is at most every priority below it. Implement
replace-or-insert and delete, including absent keys. After every request
the represented set is the old set without the requested key, with the
new pair added in the insertion case. No reply is needed. Prove the
service contract for every finite request stream. Charge one per request
plus the sum of the following height charges and give the time theorem
on each target. Let the height of the empty tree be zero.

## Split at k

Return the elements of key below k and the elements of key at least k.
Charge the input height h. Empty gives two empty trees. If the root a
has key below k, split its right child into B and C. The answer is
(node a left B, C). All of the left side has key below k by transitivity.
The retained right child B inherits both of its bounds from the original
right child by inclusion. No height increased. In the other branch split
the left child into B and C and return (B, node a C right). The right side
is wholly at least k and C inherits both left bounds. In each branch
induction on the strictly shorter child proves the exact two filters,
validity and both height bounds. This also bounds the recursive path.

## Ordered join

Suppose all keys in A are less than all keys in B. Return a valid
tree for the union. Charge h(A)+h(B), also a bound for output height.
If either is empty, return the other. If the root of A has lower or
equal priority, retain it and its left child, joining its right child
to B recursively. The retained root precedes all keys of B. Its priority
is at most B's root priority and hence at most every priority in B.
Consequently the new right side satisfies both requirements. Otherwise
retain B's root and right child, joining A to its left child. Every key
of A is smaller than B's root, and every priority in A is at least that
of B's root. Order between the recursive arguments follows by restriction.
The sum of heights decreases strictly. The inductive union is exact and
adding back the root gives the height bound in each case.

## Composition and work

Split at k to get L and M. Split M at k+1 to get E and R. Discard E.
Thus L consists of keys below k and R of keys at least k and at least
k+1. These predicates together select exactly the keys different from k.
Delete by joining L and R. Insert by joining L to the new singleton and
then joining that result to R. The two inequalities justify all three
ordered joins. The two filters followed by union and possibly singleton
addition prove the claimed set update. The invariant hence holds after
each request by induction from the empty set.

If the original tree has height h, the two split charges are at most
h each. The final deletion join costs at most 2h. The insertion joins
cost at most h+1 and 2h+1. Keep the actual sum of subroutine charges.
For a separate uniform bound use 5 times the current node count plus 2.
Strict ordering disallows duplicates and separates the two children.
Each request adds at most one element, so that bound grows by at most 5.
