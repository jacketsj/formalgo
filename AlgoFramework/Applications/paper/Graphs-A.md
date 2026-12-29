# Directed graph author round A

BasicBFS01 used framework commit `58da45e` with GPT-6.2 Sol at medium
effort. The instructions and isolation rules are the ones in
[Basic-A](Basic-A.md). The only reading material is the author guide
`Engine/WRITING.md` and the target below.

## BasicBFS01

Implement breadth-first search by FIFO or layers on directed adjacency lists.
Input is rows : List (List Nat) and source : Nat as a pair, vertices 0 to
rows.length-1, self-loops and duplicates allowed. May assume valid source
and in-range neighbors in the correctness specification. Return all
distances in vertex order, with absence exactly for unreachable vertices.
Define walks independently, prove shortest hop counts and absence, and
obtain linear total time within (fun x => x.1.length + x.1.flatten.length),
including initialization, adjacency and queue work.
