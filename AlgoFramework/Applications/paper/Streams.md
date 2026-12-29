# Stateful updates with partial traversals

Each dispatch used a fresh GPT-6.2 Sol author at medium effort, the
[isolated protocol](Basic-A.md#instructions-supplied-to-each-author),
and only the then-current [stream guide](../../Engine/STREAMS.md).

## Target

Implement a mutable fixed-width binary counter. Width is an arbitrary
natural number, including zero. Start with all bits zero and return an
overflow bit for every increment. Give a mathematical meaning to arbitrary
bit lists and prove the arithmetic of one increment including carry.
Specify integer increment with overflow and a remainder in range. Prove
the specification for every stream. Account for the bits changed and show
constant amortized changes and linear work in width plus number of
requests. Every natural request is an increment. Replies are 0 or 1.

## First submissions

| Author | Writing + checking (seconds) | Result |
| --- | --- | --- |
| [01](../logs/BasicCounter01/first.lean.txt) | 81 + 0 | Failed combining transition and payment in one nested conjunction. |
| [02](../logs/BasicCounter02/first.lean.txt) | 68 + 1 | Same conjunction failure and one commutative arithmetic goal. |
| [03](../logs/BasicCounter03/first.lean.txt) | 62 + 1 | Failed on `decide` with a free state variable in the payment law. |
| [04](../logs/BasicCounter04/first.lean.txt) | 63 + 1 | Left two equal sums in different orders. |
| [05](../logs/BasicCounter05/first.lean.txt) | 70 + 2 | Source passed. The request repeated the work estimate with the wrong name. |
| [06](../logs/BasicCounter06/first.lean.txt) | 73 + 3 | Passed all requirements. |
| [07](../logs/BasicCounter07/first.lean.txt) | 49 + 1 | A client used a different alias for the same operation in the range lemma. Lean did not unfold the second alias during simplification. |
| [08](../logs/interrupted/BasicCounter08-start) | Interrupted | Automatic approval review blocked writing the trial files. The returned draft passed read-only source and deployment checks. Excluded from timed counts. |
| [09](../logs/BasicCounter09/first.lean.txt) | 63 + 2 | Passed all requirements. |

The first pair used a general stream theorem. From 03 onward
`service.indexed` gave four independent obligations. From 05 onward the
interface included positional observations, changed positions and more
detail on arithmetic branches. From 07 onward the build used the estimate
in the final theorem. The last two dispatches also had advice on aliases.
All timed trials are retained, including the ones that failed.

In 06 and 09, the single-item operation and the equations linking it to
arithmetic are both the author's. Each proves equality between the change
count and the charged work, uses stored credit for a fee of two, and
derives the stream conclusion on all three models. Every submitted source
uses ordinary lists of booleans. No field layout or machine appears in
the mathematical source.
