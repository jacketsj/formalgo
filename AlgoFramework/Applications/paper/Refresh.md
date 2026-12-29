# Threshold refresh under arbitrary interleavings

A request gives an index, a new natural value and a positive threshold
(encoded by its predecessor). Only that coordinate's current value changes.
Replace its cached value exactly when its distance from the new value
reaches the threshold. Report the resulting cache, the movement of the
current value, and the threshold paid or zero. Start with all zeros.

Prove the exact transition and the strict bound on the updated error for
every request. Prove that total payment never exceeds cumulative movement,
and that the work is linear in the number of objects plus the number of
requests. This is the discrete accounting problem from the original
suite. It makes no assertion about continuous rounding or a flow algorithm.

Each Sol author received this mathematical task and the generic
[replica guide](../../Engine/REPLICAS.md). The only source import was
`Engine.Basic`. The guide changed as the local proof interface evolved.
Times in seconds include the separate transfer from a read-only author.

| Original | Submit | Transfer | Check | First outcome |
| --- | ---: | ---: | ---: | --- |
| [01](../logs/BasicRefresh01/first.lean.txt) | 65 | 56 | 5 | Correct mathematics. The chosen shared buffer lacked a growth proof. |
| [02](../logs/BasicRefresh02/first.lean.txt) | 53 | 55 | 1 | Correct mathematics. The author omitted the theorem name in the build request. |
| [03](../logs/BasicRefresh03/first.lean.txt) | 72 | 209 | 2 | Correct mathematics. Pair destructuring obscured the row lookup. |
| [04](../logs/BasicRefresh04/first.lean.txt) | 54 | 67 | 1 | Expanding a definition invalidated the simplification by the branch hypothesis. |
| [05](../logs/BasicRefresh05/first.lean.txt) | 38 | 35 | 3 | Passed including all three models. |
| [06](../logs/BasicRefresh06/first.lean.txt) | 52 | 38 | 3 | Passed including all three models. |

The first and third originals are now retained as compatibility checks.
The compiler can choose a separate result buffer and recognizes an
expanded option read by definitional equality. Those repairs have no
effect on the recorded first attempts.

The two successful authors used Mathlib's `Nat.dist` and combined
correctness and payment in one proof by cases. For any reserve function,
`Protocol.withAccount` strengthens the local contract with one inequality.
`Protocol.replicateAccount` lifts it over all indices and request sequences.
Only the choice of reserve and the proof of the inequality depend on
the application. In the fifth submission the whole proof, following
the statement and definitions, was

```lean
  refine Protocol.replicateAccount spec charge receive bal rfl rfl ?_
  intro i m
  have tri := Nat.dist.triangle_inequality i.1 m.1 m.2
  by_cases h : i.2 + 1 ≤ Nat.dist i.1 m.2
  · simp [handle, spec, charge, receive, bal, h] <;> omega
  · simp [handle, spec, charge, receive, bal, h] <;> omega
```
