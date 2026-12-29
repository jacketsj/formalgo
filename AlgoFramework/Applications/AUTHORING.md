# Measuring how much an author has to write

[Quick start](../Engine/QUICK.md) · [Every first check](../FIRST_ATTEMPTS.md) · [Earlier traversal trials](TRAVERSALS.md)

The target is a short mathematical program, a short proof of the idea behind
it, and a single command when a compiler applies. The author should have no
instructions, addresses, word sizes, or machine cost lemmas to write.

Here is the [three-element history](Window.lean) from a Sol first submission.
The key is the query and the payload is the new entry. A request tests the
previous window before shifting it.

```lean
import Engine.Author
open Engine

def update : Transition (ℕ × ℕ × ℕ) := fun key payload prev =>
  (if key = prev.1 ∨ key = prev.2.1 ∨ key = prev.2.2 then 1 else 0,
    (payload, prev.1, prev.2.1))

derive_machine efficient for stream update
```

The [layout](../Engine/Fields.lean) is inferred recursively from the
product type. The [source contract](../Engine/Stream.lean) initializes
all fields to zero. If the requested capacity is too small, every response
is zero. For a sufficiently large capacity, the contract is exactly the
response sequence of the author's function. The [compiler](../Engine/StreamCompiler.lean)
generates a linear bound in capacity plus request count, for this fixed
program. The agent also proved by reflexivity that three requests replace
the whole window. That property and the compilation guarantee are distinct.

## What changed for proof authors

* [prove_steps](../Engine/Steps.lean) tries complete proofs from local
  equations, loop invariants, an advancing boundary between unchanged
  and finished keys, prefix induction and structural induction. A failed
  strategy restores the proof state. Use [maintain](../Engine/Maintain.lean)
  with an explicit invariant when the induction needs a new idea.
* [establish and by_prefix](../Engine/Prove.lean) handle local reasoning and
  prefix induction separately. This lets the author prove the hard step directly.
  The fold, iteration and recursion tools work on ordinary Lean definitions.
* [Rule and Sweep](../Engine/Rules.lean) use pure maps. Programs can return a
  new map, read an intermediate map and update several keys, even when they
  alias. [RuleQuote](../Engine/RuleQuote.lean) computes reads before writes,
  shares repeated lookups and checks the generated code against the source.
  [RuleSound](../Engine/RuleSound.lean) handles the array simulation once.
* [Stream and sweep contracts](../Engine/RuleSpec.lean) let the author give
  an abstract state projection, a relation for reachable states, or a
  pointwise output property. Machine derivation uses the resulting refinement.
  [Intervals](Intervals.lean) now needs only the relation and the definitions
  to unfold, replacing the manual case analysis in its successful first draft.

## A matched proof task

Four fresh agents received the [same declaration and theorem](paired/task.txt).
Both conditions used the Lean environment of Engine.Rules. The direct
condition used ordinary Lean and mathlib tactics. The assisted condition
added Engine.Steps and a link to the quick start. The theorem states both
the balance and the total paid after a sequence of purchases that can
consume at most the remaining balance.

| Model | Direct proof lines | Assisted proof lines | Direct seconds | Assisted seconds |
|---|---:|---:|---:|---:|
| Terra | [12](DirectA.lean) | [1](AssistedA.lean) | 17 | 12 |
| Sol | [11](DirectB.lean) | [1](AssistedB.lean) | 19 | 13 |

Both assisted agents independently wrote `by_prefix prices with [charge]`.
The direct proofs each generalized the induction hypothesis to an arbitrary
amount already paid. Prefix induction can reuse the original statement.

All first submissions exited successfully. Times include dispatch through
the first Lean check, excluding repairs. Proof lines count nonblank lines
after the supplied statement in the warning-free files. Sol initially
included a second line of redundant fallback tactics in the assisted file
and four unused simplification arguments in the direct file. Both Terra
drafts passed without warnings. Run `python3 -m Bench.compare` to check
the shared declarations and see first and final line counts. There was
one attempt per model and condition. Timing noise and problem selection
limit what can be inferred from this comparison.

## Twelve exploratory trials

Fresh Sol and Terra agents received the problem, the quick start available in
that round, and the submission protocol. They had no previous client solutions
and were asked to use the first Lean run as their submission. Dispatch to
first check includes reading, writing and Lean time. The median was 17.5 s.
Eight of twelve first checks passed. Each row below preserves its original
outcome. The linked files are the current clients, some shortened after testing.

| Task | Agent | Draft + Lean | First check and lesson |
|---|---|---:|---|
| [Clamp](Clamp.lean) | Terra | 17 + 2 s | Failed. A conditional returned a map, hiding its size and lookup laws. Simplifying after splitting now closes the original step. |
| [RecordsPair](RecordsPair.lean) | Sol | 21 + 2 s | Failed. A write exposed a new bounds test after the first split. Repeating simplification solves it and makes the author's fallback redundant. |
| [Balance](Balance.lean) | Terra | 14 + 1 s | Passed. The load difference bound itself is inductive. |
| [Buckets](Buckets.lean) | Terra | 12 + 1 s | Passed. Prefix induction relates two reverse lists to two filters. |
| [Intervals](Intervals.lean) | Sol | 28 + 2 s | Passed with a manual relation proof. The current version uses relate_by. |
| [Quantize](Quantize.lean) | Terra | 19 + 2 s | Passed with an explicit invariant. The current tactic infers the processed region. |
| [Mirror](Mirror.lean) | Terra | 13 + 1 s | Passed. Each tree property took one call to prove_steps. |
| [Replace](Replace.lean) | Terra | 12 + 2 s | Failed. The mathematical proof passed but the compiler import was missing. The guide now starts with a single combined import. |
| [Recent](Recent.lean) | Sol | 19 + 2 s | Passed. One projection proved agreement of the cache and a pair model on every request stream. |
| [Spread](Spread.lean) | Terra | 14 + 2 s | Passed. The author supplied an ordering lemma and the pure transition. |
| [Window](Window.lean) | Sol | 13 + 2 s | Passed. The compiler inferred three fields and all their updates. |
| [Ledger](Ledger.lean) | Terra | 13 + 16 s | Failed at the default heartbeat limit. Reducing singleton filters and trying arithmetic before general search now solves the original proof at that limit. |

Run `python3 -m Applications.authoring` to check ten unchanged first drafts
plus Replace with the combined import and RecordsPair with the redundant
fallback removed. The command also tests rejection of a false claim and an
unsupported operation. Run `python3 -m Bench.verify` for the full suite,
including [additional authoring regressions](../Bench/Authoring.lean).

These are small authoring tasks with different difficulty and different
versions of the tools. They give no controlled speedup measurement or
one-shot result for a complete graph algorithm, LP solver or flow proof.
The proof tactic may need a supplied invariant. The current compiler handles
the bounded operations in the quick start. Independent branches can expand
the generated decision tree, and a large piecewise formula may be expensive
to compile. General recursive Lean programs are eligible for the proof tactics
without automatically acquiring a runtime theorem.
