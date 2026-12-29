# Run-length codec

All attempts keep the [same target](Basic-A.md#basiccodec01) and use the
[basic submission protocol](Basic-A.md#instructions-supplied-to-each-author).
Give the author only [Sequence transformations](../../Engine/SEQUENCES.md)
and the target. Request separate proofs for both functions, including the
meaning of the decoder for arbitrary pairs. Count every first submission.

| Author | Dispatch to draft | Checking | Outcome |
| --- | ---: | ---: | --- |
| [BasicCodec01](../logs/BasicCodec01/first.lean.txt) | 106 s | 1 s | Source failed. Rewriting the representation of a valid list lost the available invariant. Simplifying a reversed fold also broke the induction hypothesis. |
| [BasicCodec02](../logs/BasicCodec02/first.lean.txt) | 55 s | 1 s | Source failed. `decide` on an inequality about a projection still saw a free variable. |
| [BasicCodec03](../logs/BasicCodec03/first.lean.txt) | 56 s | 5 s | Both proofs and all six model conclusions passed. |
| [BasicCodec04](../logs/BasicCodec04/first.lean.txt) | 68 s | 5 s | Both proofs and all six model conclusions passed. |

The last three attempts use suffix folds, general local conditions on
sequences, and expansion by a finite block for each item. The reference
for the fourth also advises simplifying fields before deciding an
inequality. The guide contains no algorithm for the assigned problem.

The two passing submissions define a recursive mathematical meaning for
all lists of pairs, including zero counts. They prove that the decoder
has that meaning. The encoder results satisfy positive counts, distinct
adjacent payloads and reconstruction of the input. Together those imply
maximal equal runs in order. Both authors also explicitly derive the
round trip with their decoder. The estimated work is the input length
for encoding and the pair count plus total output length for decoding.
