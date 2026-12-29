# Directed graph author round C

[The target](Graphs-A.md) and [isolation rules](Basic-A.md) stayed fixed.
BasicBFS05 and BasicBFS06 received the [local proof guide](../../Engine/LOCAL.md)
at `77c0c5a`, the mathematical target, and the same allowance as in
[round B](Graphs-B.md) to state the walk and optimum specifications with
inductive relations. Both used GPT-6.2 Sol at medium effort, in separate
contexts. Neither could read a previous proof, optional library, standard
algorithm or compiler source. Both drafted the entire algorithm and proof.
The harness separately checked each requested deployment.

| Submission | Dispatch to submission | Check | Source and all three targets |
| --- | ---: | ---: | --- |
| [BasicBFS05](../logs/BasicBFS05/first.lean.txt) | 70 s | 13 s | [pass](../logs/BasicBFS05/output) |
| [BasicBFS06](../logs/BasicBFS06/first.lean.txt) | 56 s | 13 s | [pass](../logs/BasicBFS06/output) |

The two authors expressed the estimate differently. The first gave the linear
size directly. The second also proved the explicit inequality relating
the algorithm's estimate to the sum of the vertex and adjacency counts.
The comparison concerns this guide and these two trials only.
