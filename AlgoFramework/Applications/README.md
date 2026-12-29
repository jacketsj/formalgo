# Transactions with data-dependent indices

[Traversal and graph examples](TRAVERSALS.md) · [Complete suite](../RESULTS.md) · [First attempts](../FIRST_ATTEMPTS.md)

The mathematical store starts at zero. An input supplies capacity n and a
list of pairs (i,x). Each transaction produces one response. Reads outside
the range [0,n) return zero. Writes outside it have no effect. Operations
are sequential, so a subsequent read observes the last write to its key.

## Author interface

A mathematical map suffices for fixed sequences of reads, writes and branches.
The following client appears in [Functional](Functional.lean).

```lean
import Engine.AccessMap
open Engine.Access

def update : View.Request := fun n i x => do
  let j ← View.read n i
  View.write n j x
  View.read n i

derive_machine fast for View.spec update
```

This handles even the case where i and j are equal. The [functional view
theorem](../Engine/AccessView.lean) proves a representation invariant once
for the entire language. The example's `same` lemma checks by reflexivity
that its contract equals the explicit state machine from [Indirect](Indirect.lean).

A separate abstract specification can instead use `model start step`.
For example the [FIFO](Fifo.lean) model appends to a list and removes
its head. The implementation uses a circular buffer. Prove the invariant
initially, one matching response, and invariant preservation. The
[simulation theorem](../Engine/AccessModel.lean) gives the stream refinement.
Then `derive_machine fast from correct` supplies the all-input guarantee.
The algorithm proof neither states a running time nor chooses a word size.

The supported expressions include the three inputs, previously read values,
natural literals, truncated predecessor, bounded increment
`advance limit j`, quotient, remainder, equality and strict comparison.
The language permits data-dependent indices and branching within a finite
transaction. Use [Traversal](TRAVERSALS.md) for an input-dependent number of operations.
[Rejection checks](Boundary.lean) cover unsupported expressions and mismatched specifications.

## Implementation and bound

[Reflection](../Engine/AccessQuote.lean) proposes a finite tree and checks
that its interpretation agrees by conversion with the original Lean term.
[Lowering](../Engine/AccessEmit.lean) assigns a fresh local to each live
read, checks bounds, and proves the effect, response and step bound.
[Values](../Engine/AccessValue.lean) proves intermediate bounds including
division or remainder by zero. The [driver](../Engine/AccessDriver.lean)
accounts for allocation, the stream header, loop tests and I/O.

All five original timed transaction clients now have a TD Word RAM theorem under the standard
Formalgo input encoding, with time at most C times n plus request count
plus one, meaning `C * (n + requests.length + 1)`. The constant depends
on the fixed transaction. The word bound tracks the larger of the input
metric plus two and the largest literal. The ordinary command prints a
short confirmation. Use `#machine_check fast` to inspect the target.

The scoped `machine_frontend` attribute associates a source specification
with a proof-producing compiler. The dispatcher checks its return type
against the requested specification. A wrong-specification plugin is
rejected by [Boundary](Boundary.lean). The final claim goes through Lean
kernel checking and an axiom audit.

## Timed evidence and failure causes

Each row was a fresh agent's first draft. Durations include dispatch and
startup. Subsequent edits do not count toward initial success.

| Trial | Draft + Lean | Initial outcome and repair |
|---|---:|---|
| [Indirect](Indirect.lean), Terra | 36 + 2 s | Failed to simplify the replicated array and the effect of a possibly aliased write. The unqualified name `read` was ambiguous in a simp list. [Shared read and write lemmas](../Engine/AccessFacts.lean) and `access_step` now handle the state reductions. |
| [Stack](Stack.lean), Sol | 42 + 2 s | Failed on equality orientation in the array update, monad reductions and initialization. The proof now separates the state equation and covers empty arrays. Capacity is n−1 with truncated subtraction. A push at capacity does nothing. |
| [FIFO](Fifo.lean), Sol | 82 + 2 s | Failed on modular rewriting, reductions, and a compiler restriction to literals zero and one. Arbitrary literal support allowed the original `2 < n` guard. The model handles wraparound and overflow. It reserves two indices and one empty slot, giving capacity n−3 with truncated subtraction. |
| [Relocate](Relocate.lean), Terra | 18 + 1 s | The map compiler succeeded. Lean rejected the example's expected [1,0,7]. Two writes aliased, leaving [0,0,7]. The corrected example retains the original stream, and another stream checks additional cases. |
| [Exchange](Exchange.lean), Sol | 16 + 1 s | Passed on first submission including the machine theorem, capacity zero, aliased writes, distinct keys, missing indices and a fallback literal of 37. |

The first three used [the initial transaction compiler](compiler.sha256).
Relocate used [the map view](map.sha256). Exchange used [literal
support](literals.sha256). The [snapshots](snapshot) preserve earlier files.
The final build checks the repaired clients. No blanket one-shot success
claim follows from the last trial.

The FIFO and stack results are for bounded structures with explicit overflow
behavior. The existing [two-list queue](../Trials/Queue.lean) still covers
unbounded sequences in the amortized list model. Zero is both an admissible
stored value and the response for an empty pop. The compiled protocols do
not expose a separate success bit.
