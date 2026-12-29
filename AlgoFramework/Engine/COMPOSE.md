# Composing proofs

## Start with what the caller can observe

Use `import AlgoFramework` and `open Engine`. An ordinary input is an
argument to a Lean function. A deterministic result can stay an ordinary
value. When a result admits choices, Mathlib's `SetM A` represents the set
of possible answers. An answer can be a function, an entire data structure,
a certificate, or a state to use on the next call.

| What the proof needs | Use |
|---|---|
| An arbitrary answer satisfying `P` | `satisfying P` and `satisfies P` |
| All returning answers satisfy `P` | `Guarantees p P` |
| A witness exists | `Possible p`, then `live.witness sound` |
| Every concrete answer has a related abstract answer | `Matches impl spec R` |
| Different representations throughout a traversal | `Matches.foldlM` with related lists and accumulators |
| An ordered log or a resource count | `Recording W A` and `Records` |

`Guarantees` and `Matches` are one-sided. An empty computation satisfies
every postcondition. Prove `Possible` separately when the conclusion
requires an answer. It establishes existence of a returning computation.
For a bound on all prefixes use `Dynamics.Bounded` or `Dynamics.Duration`.
A duration bound together with progress from every reachable state gives
`Duration.possible`. A refinement may drop all answers, so prove progress
for the replacement wherever the client needs it.

## Pass a result to the next proof

Here is the general pattern for two dependent stages.

```lean
import AlgoFramework
open Engine

example {A B : Type} {first : SetM A} {second : A → SetM B}
    {P : A → Prop} {Q : B → Prop}
    (h : Guarantees first P) (g : ∀ a, P a → Guarantees (second a) Q) :
    Guarantees (first >>= second) Q :=
  h.bind g
```

For a loop use `sound.results s`. For an open method use `sound.results`.
Use `p.observe client` for a mutable protocol. All three results can occupy
either position in the example. Retain earlier answers
in ordinary Lean variables when a later guarantee needs them.

[AdaptiveComposition](../Applications/AdaptiveComposition.lean) uses a
delayed response to choose a later request and then invokes an arithmetic
loop. Its public proof and replacement proof are these terms.

```lean
(replies n).bind fun y hy =>
  (OpenArithmetic.sound.results (n,y)).weaken fun _ hz => ⟨y,hy,hz⟩

(sound n).refine ((refines.observe (client n)).thenDo _)
```

`Protocol.Refines.observe` preserves correlations across all requests of
one client. Two separate calls to `observe` each start in the initial state.
Use `Method.interact` to retain the final state when a later client resumes.
`Method.interact_matches` handles dependent replies and different private
state types. When the observable types also change, use `Matches.bind` with
a relation on intermediate results, then `Matches.transfer` to state the
final consequence. `Matches.restrict` adds a known postcondition to that
relation so the second proof only needs to handle admissible answers.

## Reuse the same argument at different scales

A subroutine can itself make adaptive requests. `Method.interpret` replaces
each request by a computation in any monad. `interpret_link` says a reduction
can be applied before interpretation or inside each handler. The laws for a
particular interpretation explain which guarantees transport.

* For just the answers, use `Ensures.interpret`. `possible_interpret` handles
  existence when every handler can answer.
* For an event count use `a.counted fee s` on a loop. Given `sound` and
  `bound`, `(sound.counted bound s).certify` packages its conclusion as the
  reply type of the next algorithm. Erasing this certificate returns exactly
  the original observations, including their charges. [NestedCalls](../Applications/NestedCalls.lean)
  retains two different call prices even though the second input is adaptive.
* An entire solver may implement a transition. Supply a proof for each
  permitted update and exit via `Correct.nest`. The [numerical example](../Applications/NestedEstimates.lean)
  uses an ordinary convergence estimate, then assembles the result as follows.

```lean
let time := Envelope.duration safe estimate tolerance enough active
sound.nest (time.amortize (fun s _ => price s) credit rate pays)
  (fun s => (move s).counted (cost s) (start s)) exit i
```

The local inequality is `price s + credit t ≤ credit s + rate` on a legal
outer move. The count is bounded by `credit i + rate * rounds i + last`.
The exit pays `last` even when no update is taken. These are the chosen
observations of returning computations. The theorem does not infer a cost
for arbitrary pure Lean functions.

For other observations use Mathlib's `WriterT` over `SetM` through the
`Recording` abbreviation. A monoid suffices for ordered accumulation.
`Records.bind` may use both the previous answer and its observation.
`Matches.recordBind` permits different observation types in the two proofs.
`Recording.loop_bound` accepts a subadditive price. The projections
`outputs_bind`, `outputs_loop` and `Method.outputs_interpret` recover the
answer-only semantics. This lets the correctness proof ignore the log.

## Random choices

Use `import Engine.Probability` for discrete distributions. `Almost p P δ`
bounds the mass of outcomes violating `P`. Given `h : Almost p P δ`,
`h.bind next` adds a bound `ε` for the continuation on supported answers
satisfying `P`. Its distribution can depend on that answer. This argument
does not assume independence. `Method.Ensures.random` gives a zero failure
bound for any handler returning a distribution on the required reply type.
A fallible provider needs a separate bound for the event that its reply
does not meet the contract. Support alone says nothing about positive error
probabilities. For geometric decay with an explicit independent sampling law,
see [RandomDynamics](RandomDynamics.lean).

## Optional prepared services and deployment

### Query services

Import `Engine.Sampling`, open `Engine`. A `Plan A` has `.value : A`,
`.spent`, `.budget` and `.bound : spent ≤ budget`. The units are the events
counted by the providers. A `Prepared R score` supports the same mathematical
queries as `Answer R score` via `.answer`, plus a setup plan `.build` that
returns a function from a key to a single query plan.

* For `h : r.Realizes score R` use `h.prepare` or `h.prepareFilter c` for
  a whole-history constraint. Add `.group members` for a union over keys.
  Both have the same type of relation as the source-only methods in LAYERS.md.
  To change representations use `h.prepareWith store`.
* Given `provide : ∀ a, Prepared (R a) score`, `limit : B → Nat` and
  `rows : Enumeration A`, `cols : Enumeration B`, use
  `(Decisions.thresholds provide limit).cache rows cols`. The type is
  `Plan (Tests (fun a b => ∃ v, R a b v ∧ score v ≤ limit b))`.
  Caching needs DecidableEq and Dictionary.Storage for each axis.
  Use `table.value.correct a b` for the meaning of an entry.
* For `table : Plan (Tests P)`, `s : Finset B`, and Fintype B, use
  `table.greedy rows n s` or `table.sample draws s` (draws is a list).
  Both return plans of the remaining set. Use `.bound` directly on either.
* Let `law : Independent.Law A` with Fintype A, `q : ℚ`,
  `factor : 0 ≤ q ∧ q < 1`, `miss : ∀ b, Tests.miss law P b ≤ q`.
  `table.sample_failure law factor miss n s` gives the bound on the
  law.average of the failure indicator (zero for a final card of zero,
  one otherwise), upper bounded by `(s.card : ℚ) * q ^ n`.
  `table.greedy_success rows law factor miss enough` proves the final value
  is ∅ when `enough : (s.card : ℚ) * q ^ n < 1`. Both apply directly to
  executable results. Neither requires writing an invariant about the cache.

### Stateful computations

Use `import Engine.Stage` for mathematical proofs and `import Engine.KeyedCompiler`
for automatic deployment. Open `Engine`. A `Stage S` consists of `initial : S`
and `step : Transition S`. The latter is a function `fun i x old => (out,next)`
using the request key, payload and previous state. Source state is unrestricted.
`Stage.history answer` takes a function on a list of key-value pairs, most
recent first including the current pair.

For a source `s` and an implementation `f : Transition I` with zero initial
state, give a proof `h : Stage.Implements f s`. Use one of these rules.

* `Stage.direct f` implements `Stage.scan f`.
* `Stage.fold update observe` implements the history answer
  `fun xs => observe (xs.foldr (fun p => update p.1 p.2) Fields.zero)`.
  The implementation returns the observation of the new accumulator and
  stores that accumulator.
* `apply Stage.summarizes summary` for a history goal, or
  `apply Stage.Implements.of_summary summary` in general. Show the empty
  summary equals zero and the step returns both the right output and the
  new summary, in one pair equality. Use `.of_abstraction` in the opposite
  direction when decoding the implementation state is easier.
* `h.pipe g` gives the first output to the second stage as its payload,
  keeping the same key. `h.fork g combine` gives both the same input then
  applies `combine` to their outputs. Both support further composition.

Deployment commands accept these proof terms directly.

```lean
compile_stage globalResult from (h.pipe g)
compile_keyed independentResult from (h.pipe g)
```

The first shares state across keys. The second keeps independent state at
each logical key. Use natural numbers and their products for deployment state.
Outputs and updates can use inputs, stored values, constants, comparisons,
if-then-else, min, max, division, remainder, predecessor and
`Access.advance limit value`. Keep arithmetic that could grow without bound
in the source proof. The compiler supplies the representation and the time
bound. Inspect `#machine_check independentResult` for the full statement.

### Reading the results

Each compilation also gives `globalResult.linear` or `independentResult.linear`.
These prove `s.LinearStream` or `s.LinearRows` for the source expression s.
They hide the state width, operation list and constants. The same statement
holds for different representations. The global bound is linear in the
number of requests plus one. The per-key bound is linear in the number of
logical rows plus requests plus one, including space initialization.
The encoding reserves a contiguous record for each row and addresses its last
field. `Stage.keyed_valid_iff` proves equivalence with the ordinary logical
request list. Invalid logical keys return zero without changing state.
This is a theorem about the encoded input. It charges no conversion of some
other preexisting input format.

For operation counts, put the computation in a named definition returning a
`Plan`. Import `Engine.WorkBound` in a build file and write

```lean
derive_work setupBound for setup
derive_work fullBound for run setup
```

The first identifier after `for` names the computation. Remaining names are
helper definitions to unfold, if any. All parameters are generalized. The
left side is the original computation's `.spent`. The right side is the
simplified budget. Use `#check fullBound` to inspect the result. No target
or resource arithmetic appears in the source proof. See
[PortfolioBuild](../Applications/PortfolioBuild.lean).

### Choosing interfaces and interpreting costs

For a problem record `Problem` put definitions like `def table (p : Problem)`
inside `namespace Problem` so Lean can resolve `p.table` from its type.
The [regional client](../Applications/Regional.lean) uses this style.

The sampling and greedy bounds on the number of remaining items are
`table.sample_expected law factor miss n s` and
`table.greedy_card rows law factor miss n s`. The proofs only need the
miss-mass assumption on an abstract predicate. Sampling takes an explicit
list of draws. Its expectation assumes IID draws under a finite rational
law. It does not construct a random-bit generator.

To make an independent provider, import `Engine.Draws`. Supply a
`Prepared R score` with a build plan and the usual optimum proof. A row
producer need not know about worklists or routing. The
[import check](../Bench/ServiceBoundary.lean) protects this separation.
The [plan operators](Plan.lean) compose pure result transformations,
priced events, dependencies, list traversals and table construction.
`thenWithin` uses a uniform continuation bound when later cost depends
on the first answer. For adaptive computations `bind` may leave a
result-dependent bound. Export simp lemmas for setup and query budgets
when a provider supports an input-only bound.

By default the optimizer prices pushes, pops, heap comparisons and
result probes at one each. Each group pays for its member queries and
one comparison per successful candidate after the first. Each threshold
test and insertion costs one. Consumers charge two dictionary reads per
cached test. Change the rates to isolate a particular operation.
The bound measures those events. Pure transformations preserve the count,
so the bound makes no assumption about the cost of general user functions,
the internal work of a dictionary operation, or rational arithmetic.
The compiled stage fragment instead uses a checked time theorem on the
Formalgo Word RAM. Its current compiler expands conditionals into branches.
The program size and compilation time can grow rapidly with many
independent conditions. It accepts literal decrements up to 64.

## Using an answer without unpacking a run

For `h : p.Solves spec cost`, use `h.result a` as an ordinary mathematical
value and `h.result_spec a` as the proof of `spec a (h.result a)`. The same
interface works for `RunsIn`. You can name a noncomputable function this way
even if several answers are allowed. Its `h.resultPlan` uses `p` and the
original cost proof. No search for a witness is charged or implemented.

If a recurrence reads a parameter chosen by its caller, import
`Engine.CapturePlan`. For a family of `Solves` proofs, `consume.capture_solves`
substitutes `env z` and `arg z` for the environment and input. Its cost
is exactly `cost (env z) (arg z)`. `consume.capture_resultPlan` implements
the corresponding function without a new invariant proof. A single
coefficient across the family gives `consume.capture_runsIn`. When two
independent proofs give different budgets, `consume.capture_result` identifies
their answers by functionality. The same four operations exist for
`repeatWhile`. The stopping test and final projection are fixed across the family.

## Parameters that change between calls

Put any varying observations in the logical input of a single recurrence.
For instance, include the function deciding which cells to skip alongside
the data. This lets one `RunsIn` proof cover all choices of that function
with the same coefficient. Use `h.result (test q, data q)` and
`h.result_spec (test q, data q)` at the call site. For a `consume` or
`repeatWhile` recurrence the planner substitutes the observations into the
initialization and step. The resulting operations still have to implement
the advertised charges. There is no encoding of a function as a RAM cell.

For a new control form prove `p.Pullback f q` from `Engine.Pullback`.
It means that `q` realizes every run of `p` at the corresponding logical
input `f z`, at the same cost. Use `.solves` or `.runsIn` to retain the
specification, `.resultPlan` or `.resultPlanIn` to retain a selected
answer, and `.trans` to compose changes of inputs.

## A step that decides when to return

The optional incidence and estimate imports include `Engine.CompletionStep`.
When one computation supplies both an update and the decision to stop,
write `History.repeatUntil step start fuel`. The step returns `(true, answer)`
to finish and `(false, state)` to continue. Zero fuel returns the initial
state. The step can compute a shared witness just once.

```lean
  apply History.repeatUntil_rank step Good Goal rank _ initial enough
  intro s hs
  -- Unfold just the step. Each terminating branch proves Goal for its
  -- output. A continuing branch preserves Good and lowers the rank.
```

The bound is `enough : rank start < fuel` since the final step costs one.
Use `History.repeatUntil_spec step Inv Goal progress initial enough`
when the remaining credit is a proof witness. Each continuing step
from `Inv s r` yields `∃ k < r, Inv next k`.

For an outer fold with a growing summary use
`History.fold_relate_bounded grows preserve initial bound`. Prove
`grows : ∀ a i, a ≤ update a i` and the final bound
`xs.foldl update start ≤ limit`. The local simulation receives
`i ∈ xs`, the old relation and `update a i ≤ limit`.
It can use that last inequality to justify clipping an intermediate
value or to establish a range required by the next phase.
