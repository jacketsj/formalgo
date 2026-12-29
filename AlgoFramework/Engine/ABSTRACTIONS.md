# Choosing the boundary of an algorithm proof

## Start from the argument

Write down what a client can observe and which choices it can tolerate.
If the argument is already a theorem about functions, keep it that way.
An interface pays for itself when it lets you change a choice without
repeating another proof.

| Sentence in the argument | Lean interface | What the author proves |
|---|---|---|
| “Take any admissible answer.” | [`Method`](Method.lean) | The conclusion given the facts in the reply type |
| “Repeat any legal move.” | [`Dynamics`](Dynamics.lean) | Preservation and a local exit argument |
| “After k steps, …” | [`Tracks`](Trajectory.lean) | Initial case and one update, optionally using earlier facts |
| “This representation implements the same operation.” | [`Protocol`](Protocol.lean) | A relation on states before and after one request |
| “One logical update takes several internal steps.” | [`Simulates`](Dynamics.lean) | Each internal step corresponds to a legal path, possibly empty |
| “Charge this work to earlier operations.” | [`Amortizes`](Amortized.lean) | A local inequality with stored credit |
| “With high probability …” | [`Process.random`](RandomDynamics.lean) | A distribution and one expected progress inequality |

For [composition across these interfaces](COMPOSE.md), `h.results` exposes
a proved postcondition, `h.bind` supplies it to a continuation, and
`h.refine` transports the result through a replacement. A subroutine can
be an ordinary theorem, an adaptive method, or a mutable object. A whole
solver can appear in
another argument through the guarantee it establishes. Pick the smallest
row that expresses the current claim. There is no prescribed sequence
of rows to implement.

### Reuse independent arguments

For a loop specify `step s t` and `returns t o`. A proof of
`a.Correct goal` applies to every finite execution that returns.
`a.byInvariant` lets the invariant mention the original input.
`a.byPreservation` works backwards when the conclusion itself is
preserved. A partial specification can have dead ends. A concrete provider
must actually answer its requests before the compiler can prove termination.

For a longer argument, `a.Tracks init P` means that `P i n s` holds on
every prefix of length n starting at `init i` and ending at s. The type
of i may differ from the type of s. Use `a.track` for induction,
`h.derive` to use a previous fact in the step case, `h.and g` to combine
facts, and `h.map` to take a consequence. `Tracks.all` collects a family
of bounds. Use `h.finish` on a returning path. With `init := id`,
`h.correct` concludes correctness and `h.deadline` proves a time bound by
ruling out a further step at the deadline. `h.deadlineFrom` handles a
separate initializer. Supply a fee function to index facts by accumulated
charges instead of step count.

[Envelope](../Applications/Envelope.lean) shows how to keep numerical
assumptions local. `safe.affine` converts `v' ≤ q * v + err` and
`q * slack + err ≤ slack` into `v ≤ q ^ n * seed + slack`. This uses
neither division nor a particular scalar representation. The upper bound
is useful even when q is at least one. Convergence needs a separate proof
that the bound reaches the desired tolerance. `safe.compare` accepts an
arbitrary monotone recurrence, including set inclusion or pointwise bounds.
An implementation can add its own bound on intermediate values. The last
proof in the file combines it with a reused invariant.

`a.Duration cap` bounds every prefix. Derive it by a decreasing rank,
a bound on full blocks of steps, a deadline, or a cost simulation.
`a.Bounded fee cap` lets the unit of account vary with each transition.
A [cost simulation](Amortized.lean) matches a concrete step to a logical
path and requires

```text
concrete cost + final credit ≤ initial credit + factor * logical cost
```

The representation relation may include credit as a witness. Composing
two such arguments multiplies their factors and scales the inner credit.
The relation used to prove the answer can be entirely different.

### Keep scheduling out of the invariant

An unordered collection of outstanding obligations is often enough to
explain the answer. The order of that collection may be crucial to proving
that the next operation is legal. Keep these arguments separate.

* `Worklist.completeWhen` takes a semantic invariant stable under permutation,
  a predicate saying which next choices are safe, and a private invariant on
  the representation. The private proof establishes eligibility and restores
  the invariant after each batch. `Scheduler.Selects` packages this proof.
* `Scheduler.least` works for an unrestricted priority queue.
  `Scheduler.fifo_selects` works from a relation on pairs of pending items.
  `Scheduler.fifo_least` derives that relation for a common monotone,
  inflationary release function on any preordered priority type. Siblings
  enter in reverse list order because the existing batch operation folds
  from the right. The selection theorem makes no stability promise for ties.
* `Scheduler.counts` needs just a bound on the size of the issued batches
  paid by a potential. The [two-list representation](Fifo.lean) proves
  separately that reversals move at most as many elements as were inserted.
  A client need never supply the queue's credit argument.

[UnitPaths](../Applications/UnitPaths.lean) reuses the original walk relation.
Its consumer can choose two different stores and obtains the same distances
with FIFO and heap. The existing `Routing` optimizer still scores values in
natural numbers. That restriction belongs to this particular optimizer.
Neither the general composition laws nor the numerical arguments require it.

### Reuse a mathematical proof in a build

For a loop with replaceable operations, [`OpenIteration`](MethodIteration.lean)
gives the dynamics of a test, a method for the next state and a result
function. The [source](../Applications/OpenArithmetic.lean) proves
`sound` and `duration` independently. The [build](../Applications/OpenArithmeticBuild.lean)
contains these choices.

```lean
compile_method euclidean from correct using direct
compile_method repeated from correct using elementary
compile_method logarithmic from sound using quick
```

Here `correct` is `⟨sound,duration⟩`. The first two builds inherit one
conservative bound. The third reuses `sound` with a two-step halving
argument for a particular provider. Its bound is proportional to
`2 * s.2.size + 1`. A reduction `h.link f` can replace an operation
before any provider is chosen. For a deterministic recurrence,
`Iteration.solved` accepts separate correctness and duration proofs.

For mutable state, [History](../Applications/History.lean) uses one
relation to specify the value stored for the next request. A second
object specifies an answer on a whole prefix. The implementation of
the second object retains only its maximum. The composition proof is
`delay_ok.pipe peak_ok`. The [build](../Applications/HistoryBuild.lean)
chooses the provider and can replace each call with a sequence of calls.

```lean
compile_object plain from correct using exactValue
compile_object limited from correct using capped
compile_object linked from (correct.link twice) using capped
```

All three `.linear` corollaries have the same public protocol. Each
provider initializes on first use and retains its private state across
requests. By comparison, `OpenIteration.close` starts a provider for
each transition. Put persistent information in the loop state if the
next transition must depend on it.

For randomized execution, `a.sample pick` lets a draw determine all the
adaptive replies in one update. `sound.refine (a.sample_refines pick)`
proves every successful run correct. `Process.path` also transfers
pathwise cost bounds to the actual prefix used before stopping.
`Process.random` bounds the probability that the final observation fails
the postcondition under a finite rational law and independent draws.
`Process.greedy` uses the same certificate with a covering list of actions
and a sufficient horizon. It pays to inspect that list. These probability
claims assume the draws are supplied.

See the [compiler guide](../MACHINE_TOOLING.md#compiling-open-methods)
for the available targets and for adding one adapter in a separate module.
[ModelBoundary](../Bench/ModelBoundary.lean) rejects implementation and
machine imports in the mathematical examples above.

## Choose a reply contract

A useful place to cut a long proof is the first sentence that says
“given any answer satisfying …”. Write the promised conclusion there.
Keep the rest of the proof valid for every such answer. This permits a
later implementation to use a different representation, return a different
witness, or consult its cache before doing any work.

The central design choice is how much of a computation a client can observe.

| What the proof uses | What to expose |
|---|---|
| A property of a value, without further queries | A theorem about the value, or a subtype `{x // P x}` |
| Optimality of an answer at a key | `Candidate feasible dominates` for a single reply, or `Answer` for an existing table |
| A decision, possibly with slack | `Verdict yes no` |
| More questions chosen after seeing earlier answers | `Method Reply A` |
| A mutable mathematical object | Its abstract state and transition invariant |
| A private index or cache | A `Provider` that retains its own state |
| A deterministic input/output history | `Stage` with a local simulation for each implementation |

For a single theorem about an existing table, use the table directly.
Introducing an oracle is useful when the *way of answering* is a choice
or when questions depend on earlier answers. A proof that compares later
reads of the same mutable object needs a state invariant. A promise about
a single reply alone would let an implementation break ties differently
on every call.

## Write the mathematical method

Import [Engine.Method](Method.lean) or [Engine.Replies](Replies.lean).
`Q` is a type of questions. `R : Q → Type` gives the type of *valid*
replies to each question. A query may include proofs of preconditions.
A reply can include mathematical facts about its particular input. Lean
erases the proof fields. A method can use ordinary `do`, `if`, `match`
and `List.foldlM`.

Here is the simplest useful reduction. The caller asks if some feasible
candidate passes a test. The optimizer promises that its returned
candidate dominates every feasible alternative, or that none exists.
To handle approximation, use two predicates. A positive reply establishes
`accept`. A negative reply rules out every witness satisfying `require`.
The only mathematical obligation is

```lean
∀ q v w, F q v → F q w → D q v w → require q w → accept q v
```

For example, if `D q v w` means that the score of v is at most the
score of w plus ε, use threshold L for `require` and L + ε for
`accept`. The caller can use the same proof when a backend supplies an
exact minimum. For a decision with no slack choose identical predicates.
The type does not require an order, arithmetic, or a finite domain.
Only the implementation that branches on `accept` needs to decide it.

[Candidate.classify](Replies.lean) proves this implication suffices.
`Candidate.decideGap accept require transfer` is the resulting one-query
reduction. Neither definition assumes that two good candidates are equal.
If a later proof really uses uniqueness, prove it at that use.

For a longer method, `p.Ensures goal` means the result satisfies `goal`
for *every* admissible sequence of replies. The rules for `pure`, `ask`,
binding and mapping reduce this claim to the local mathematical statements.
`Method.foldlM` lifts one step of a representation invariant over a list.
Use the abstract state required by the argument, such as a prefix sum, a
set of surviving constraints, or the entire processed prefix.
`p.certify proof` makes the established fact part of the return type for
the next client.

## Substitute one piece at a time

A [reduction](Method.lean) from R to T is just `∀ q, Method T (R q)`.
It implements the promise at the boundary. If `h : p.Ensures goal`, then
`h.link reduction` proves the same goal after substitution. The proof
works even if the reduction makes a variable number of adaptive calls.
`link_link` proves that grouping several substitutions differently gives
the same program. `link_bind` allows replacement through sequencing.

The [implementation](Provider.lean) owns a private state, setup, and
a handler for one query. It can change the private state on every answer.
`d.correct h` gives the result of the mathematical argument for the actual
execution. No equality to a second, possibly very expensive reference run
is required. The construction still needs a real implementation to run.
An empty reply type cannot be implemented for every question.

[Assembly](Assembly.lean) supports three different operations.

* `d.install reduction` keeps one provider alive across the requests of
  the outer method. `execute_install` proves that installing before
  execution and substituting in the method agree on value and work.
* `d.pair e` supports independent services. Each starts once and retains
  its own state. Use `p.left` and `p.right` to route requests.
* `d.map translate` changes which facts about a reply are exposed. It
  preserves the underlying calls. Make additional priced operations
  explicit as calls when they matter to the analysis.

The adapters for [answers, indexes and cached decisions](ReplyProvider.lean)
live on the provider side. An author writing a client against `Search F D`
can use a prepared optimizer via `d.provider` or a different provider
of the same mathematical promises. The client never has to choose how
to store a prepared answer. A table already built by a plan can be used
with `Provider.shared table.decisions`.

## Account for work separately

There are two independent reasons why a single operation may be expensive.

* An algorithm may occasionally issue many requests. The
  [allowance](Allowance.lean) belongs to the algorithm. `p.Within fee n`
  means that all valid reply sequences incur at most n in request charges.
  `Within.link` needs a per-question bound on the replacement, without
  reopening the caller's proof. `Accounts` retains a relation between the
  result and the bill. `amortize` telescopes an algorithm potential over a
  fold, allowing expensive steps when the potential drops.
* A data structure may occasionally rebuild itself. The provider owns a
  different potential on its private state. Its local obligation is
  `work + credit after ≤ fee question + credit before`. The client only
  sees the fee. The proof of [Pricing.account](Provider.lean) telescopes
  over the actual adaptive conversation. Initial credit is paid once.

With a postcondition proof and a call bound, `rates.deliver proof cost`
returns a plan of certified outputs. Its budget is setup plus initial
reserve plus the client's allowance. For a provider without amortization,
`Provider.fixed` or `Provider.sharedPricing` constructs the pricing
proof. For independent services `rates.pair` adds their reserves.
A cheaper implementation can reuse the old allowance even when its
own per-operation costs differ.

As with a paper oracle bound, this counts the declared operations.
A pure callback may contain expensive computation. The bound covers that
computation only if it is charged by the chosen implementation. The
[stage compiler](COMPOSE.md#stateful-computations) has a different
obligation. It emits and verifies actual machine instructions for its
supported operations. General mathematical oracle replies do not supply
machine code or word-size bounds.

## A larger proof

In [the open decision loop](OracleLoop.lean) an oracle can either certify
success or supply a successor satisfying a transition relation. The client
uses the same logarithmic potential certificate as the original
[deterministic driver](Decision.lean). The proof no longer depends on
the identity of the successor for a given state. Each continuing step
strictly decreases the remaining logarithmic budget. That single fact
bounds the number of questions for every sequence of correct replies.
`deterministic` recovers the result of the old driver exactly.

[The ellipsoid application](../Applications/OracleDescent.lean) reuses the
[geometric certificate](../Applications/Descent.lean). The existing
inner-ball and outer-ball assumptions are unchanged. The oracle owns the
choice of cut. Only a local translation of a valid cut into a valid
successor depends on the chart representation. The solver body is

```lean
Decision.solve (certificate μ hdim hp hr innerBall) (initial_contains hR outer)
  (rates.map (advance (p + 1))) price
```

This gives a feasible center, the containing-region invariant and a bound
on charged service operations. The exact-real log ceiling is a mathematical
budget. To run with supplied natural fuel, use `search` and `search_correct`.
Numerical accuracy of a finite-precision cut and matrix update would need
their own local guarantees.

For a flow algorithm, a useful boundary is a feasible update with a stated
objective error and a bound on the effect on the potential. The caller
can then prove convergence for all such updates. A sparse implementation
can charge refreshes with its own potential. Integrality is needed at
the stage that uses discrete rounding or exact recovery. A local
expectation argument still needs a distribution on replies when it
relies on their probabilities. Universal correctness for all valid
replies alone supplies no distribution. See [the flow scope](../NEAR_LINEAR_FLOW_SCOPE.md).
