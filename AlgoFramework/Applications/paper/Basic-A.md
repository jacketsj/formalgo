# Basic author round A

All three tasks use a fresh GPT-6.2 Sol author at medium effort and the
same mathematical environment. Each is an independent task. The initial
build uses framework commit `2dbe84c` with the author guide and checking
script committed alongside this brief. The clock starts before dispatch.

## Instructions supplied to each author

Read only `AlgoFramework/Engine/WRITING.md` and the assigned target. Write
one complete Lean source with only `import Engine.Basic` and no proof
holes, new axioms, unverified decisions or metaprograms. Supply the
definitions, independent mathematical specification, proofs, estimate
and one or more lines requesting the complete result. Use a single file
without a namespace. A line of the form
`-- build_all verified within work for solve from correct` requests
a deployment from a pointwise theorem. A proved kernel may instead use
`-- build_all verified within work from correct`. Separate results need
distinct names. End-to-end success includes an adequate mathematical claim,
the advertised time bound and all three checked deployments. Unimplemented
oracles and conditional correctness do not qualify. Make one submission
without pilot checks. Aim for a short proof in one or two minutes.
No access to other files, standard algorithms, optional libraries, prior
attempts, searches or interactive feedback.

This is a historical protocol. For a new trial use a [disposable
workspace](Translations.md#running-a-fresh-trial).

## BasicStack01

Give a bounded stack of natural numbers, initially empty, with any input
capacity including zero. A request pushes a given value or pops. Report
whether a push succeeded and return the popped value or absence for a pop.
Overflow and underflow must leave the state unchanged. Specify LIFO behavior
independently in terms of mathematical lists. Give a reusable refinement
proof for the operation, including the capacity invariant. Also prove
correct replies for every request stream and linear total work in capacity
plus request count.

## BasicQueue01

Give a FIFO queue implemented with two lists. It starts empty. Requests
enqueue a natural number or dequeue. Return the element removed or report
absence, including on an empty dequeue. Prove agreement with ordinary list
queue semantics on every command stream. Establish a linear total work
bound in the number of commands, including all list reversals and transfers.

## BasicCodec01

Give run-length encoding and decoding of lists of natural numbers.
Emit a value and positive count for each maximal equal run in original
order. Prove lossless decoding of every encoding, positivity and separation
of adjacent runs. Obtain linear work for encoding in the length of the
input and for decoding arbitrary pairs in pair count plus sum of counts.
