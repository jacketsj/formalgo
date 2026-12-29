# Undirected graph author round G

Both fresh GPT-6.2 Sol authors at medium effort received the
[round D task and isolation rules](Graphs-D.md) and the same two
general guides, [local proofs](../../Engine/LOCAL.md) and
[link and order facts](../../Engine/LINKS.md). They had no previous
proofs or library implementations. The first used `774184a`, the
second `8a57edd`. The difference concerns destination reuse for
sequence transformations. The guides and mathematical interfaces
were unchanged.

| Submission | Dispatch to submission | Check | Source and all three targets |
| --- | ---: | ---: | --- |
| [BasicDFS04](../logs/BasicDFS04/first.lean.txt) | 46 s | 23 s | [pass](../logs/BasicDFS04/output) |
| [BasicDFS05](../logs/BasicDFS05/first.lean.txt) | 60 s | 22 s | [pass](../logs/BasicDFS05/output) |

Each author defined a stack of pairs, stored a link on the first
visit, and proved an invariant on the sequence of outstanding parent
candidates. Both placed the proof that an old neighbor is an ancestor
of the proposed parent in the insertion case. The second author
separately derived preservation from the index bounds. The closed
machine statements show work bounded by a constant times vertex
count plus adjacency count plus input and constant overhead.
