# Compiling traversals

Use [the source equations](../Engine/WalkFacts.lean) and
[loop proof rules](../Engine/Visit.lean) to reason about the implementation.
Import a backend in the build file. [GraphInput](GraphInput.lean) and
[GraphBuild](GraphBuild.lean) show this split. [The import check](../Bench/Separation.lean)
fails if those algorithm sources pull in the checked target declarations.

## Stateful requests

A [Traversal](../Engine/Traversal.lean) contains three ordinary transactions.
The first returns a cursor. The second follows or changes the data at that
cursor and returns its successor. A zero cursor stops the traversal. The last
transaction sees either zero or the cursor remaining after the capacity limit
and returns one response. Requests share the same array. Missing cells read
as zero and writes to them have no effect.

```lean
import Engine.TraverseCompiler
open Engine.Access

def clearLinks : Traversal where
  start := fun _ i x => if x = 0 then pure i else do
    write i x
    pure 0
  step := fun _ i _ => do
    let next ← read i
    write i 0
    pure next
  finish := fun _ i _ => pure i

derive_machine fast for clearLinks.linearSpec
```

The command tries a potential equal to the number of occupied cells. Each
continuing step must remove at least one. A terminal step can add a bounded
number. Initial and final transactions can also add entries. The compiler
uses the largest number of writes along a branch as a candidate bound and
proves the inequalities in Lean. It does not assume all keys are distinct.
[Inference](Inference.lean) checks the time expression for both outcomes.

* Use `p.spec` for automatic selection. When the linear proof fails, the
  result charges capacity, the number of requests, one, and all actual visits.
  A read-only cycle can consume the whole visit limit on every query.
* Use `p.linearSpec` to require the stronger bound. Failure to prove it
  stops the derivation.
* Supply an alternative invariant and potential with [byPotential](../Engine/Potential.lean)
  or a local decrease with [byProgress](../Engine/Decrease.lean).
  Given `h : p.Linear`, use `derive_machine fast for h.spec`.
* For a separate output contract, prove `MachineKit.Refines` from the chosen
  source spec, then use `derive_machine fast from correct`.

For functional correctness, `walk_preserves` takes one local invariant,
`walk_done` adds a decreasing rank, and `walk_simulates` compares with a
separate transition system. Use `walk_step [defs]` for state equations or
`visit_step [defs]` to also split branches and solve arithmetic. The
[ancestor client](Ancestors.lean) uses the original array lookup notation.

## One traversal over a sparse input

[Offline](../Engine/OfflineSource.lean) runs a traversal once on a loaded
image and then reads the requested output cells. [Image](../Engine/Image.lean)
is its target-independent specification. Use `Offline.verify` to prove a
property of the result on an arbitrary image. The [backend](../Engine/OfflineCompiler.lean)
provides the linear bound, even on malformed streams that try to trigger
several traversals. Cell zero is reserved for the phase flag. Every
nonzero initialization pair sets a cell. The pair (cursor, 0) starts the
traversal. Pairs (0, key) request outputs. Decoding drops the initialization
responses and the start response. The correctness relation constrains valid
encodings. The running-time theorem applies to every raw stream.

The [BFS and DFS implementations](Scan.lean) use a shared [table of linked
lists](../Engine/Linked.lean). A vertex has a list cursor, label and auxiliary
link. Each occurrence of a neighbor occupies two cells. The [layout proof](../Engine/Layout.lean)
handles parallel entries and empty lists. The [input constructor](GraphInput.lean)
represents every adjacency list. The machine input measure is at most
`7*n + 4*m + 6` for n vertices and m adjacency entries. This charges
initialization, traversal and output. It assumes the input already uses the
sparse representation. The reference encoder uses list indexing and search.
Its own evaluation time and conversion from other graph formats are outside
that bound.

The BFS output is zero for unreachable vertices and distance plus one otherwise.
DFS returns parent addresses with zero for unreached vertices and the root
as its own parent. The no-cross-edge conclusion assumes symmetric adjacency.
Both projections use vertex order. The machine proofs establish these properties
for all such inputs. [Extra regression cases](../Bench/GraphReplay.lean) run the
source protocol on the same 58 graphs as the original BFS and DFS replays.

## Timed first submissions

Each dispatch interval includes reading the prompt and available library.
Each check interval is wall time for Lean. The [archive](../FIRST_ATTEMPTS.md)
retains failed checks. Repairs and later extensions do not change their status.

| Task | Agent | Draft + Lean | First result and diagnosis |
|---|---|---:|---|
| [Successor](Successor.lean) | Terra | 19 + 2 s | Failed. State operations remained under the identity monad and an unqualified read was ambiguous. The repaired induction uses the loop equations. |
| [Drain](Drain.lean) | Sol | 28 + 1 s | Failed. Simplification removed a conditional before a second split and reduced a pure state too far. The manual proof is retained alongside automatic inference. |
| [Ripple](Ripple.lean) | Sol | 44 + 2 s | Failed. State and carry equations were not in the same form, and a conditional under a return was unsupported. The compiler now proves branch distribution. Automatic inference handles the final bit set on a terminating step. |
| [Release](Release.lean) | Terra | 22 + 2 s | Failed. Simplification left the zero branch as a monadic pair. A single call to the new visit tactic discharges the local step. |
| [Reverse](Reverse.lean) | Sol | 37 + 2 s | Passed for the frame property, example and compiled traversal. The general reversal proof and separate output theorem were added later. |
| [Ancestors](Ancestors.lean) | Terra | 22 + 1 s | Failed. Direct array indexing missed the write rule and equality of state results had no inferred decision procedure. Both were fixed in the framework. The unchanged draft now passes. |
| [Sorted](Sorted.lean) | Sol | 37 + 2 s | Passed. Supplied a sorted insertion queue and used the same directed Dijkstra theorem, including a duplicate zero-weight edge and an unreachable vertex in the executable check. |

Two of these seven first drafts passed. The last two rounds exercised
interfaces developed after seeing the earlier failures. The timings are
observations on different tasks. They do not estimate a general success rate.
The longer graph representation proofs, the heap analysis, and the LP
extensions were separate development work outside those timings.

Run `python3 -m Applications.diagnose` to repeat the narrower compiler
checks. This runs the unmodified first drafts of Ancestors, Reverse and
Sorted. It separately takes the implementation declarations from Ripple,
Drain and Release and asks the current compiler for a linear theorem.
It also compiles the example at the top of this guide and checks that
demanding linear time for the cyclic successor example fails for the
expected reason. None of these checks overwrite a first submission.
