# Local edits on a represented path

Input consists of an indexed successor table and a root. Zero is the
sentinel. The promise says that there is a finite simple path to the
sentinel. The answer is an updated table and root. It must represent
the reverse of every path described by the original input, preserve
each table entry outside that path and preserve every disjoint path
with its original root. The procedure visits each node once. The
public linear bound uses the original table length. This checks a
cursor algorithm using local writes. The machine theorems concern
time and answers, with no separate assertion about peak space.

The only reference was [traversals and local writes](../../Engine/TRAVERSALS.md).
Authors had read-only access. Each author issued a timestamp and source
digest before relaying the exact draft. The verifier checked that digest
before running Lean. The middle time below is the handoff interval.
The archive groups it with checking time.

| Draft | Dispatch + handoff + check (s) | Outcome |
| --- | --- | --- |
| [01](../logs/BasicReverse01/first.lean.txt) | 58 + 59 + 2 | Passed with a product state. |
| [02](../logs/BasicReverse02/first.lean.txt) | 41 + 65 + 1 | Failed on substitution in the exit case. |
| [03](../logs/BasicReverse03/first.lean.txt) | 51 + 52 + 2 | Passed with a record state. |

In 02 two equalities described the same trace. Lean's `subst` used the
one ending in an append with an empty suffix. One explicit rewrite
resolved the discrepancy in a separate diagnostic. The substantial
issue was having to prove agreement with the input trace at all.
From 03 onward the guide describes `Kernel.traceAll`. Its step rule
carries the connection to the entire trace automatically. Its exit
rule supplies that trace directly, so authors need no uniqueness or
substitution step.
