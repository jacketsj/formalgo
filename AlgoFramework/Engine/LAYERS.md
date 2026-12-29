# Composing mathematical proofs of algorithms

When the proof can tolerate different replies to the same question, see
[open methods and their implementations](ABSTRACTIONS.md) before choosing
a deterministic optimizer. The substitution rule covers adaptive calls,
ties, and explicitly specified approximation gaps.

For a computation with several stages, use the [composition guide](COMPOSE.md).
Use `prepare` or `prepareFilter` where a subsequent consumer should inherit
setup and per-query costs. The result still exposes `.answer` for mathematical proofs.

## How to divide a large proof

Start with the theorem a caller wants to use. Give a subroutine a fresh
interface when a client depends on less than its implementation provides.
Here are three ways to tell what belongs in the interface.

* If a different admissible witness changes the answer, record the required
  consistency in the state relation. If all witnesses work, use a typed
  reply and quantify over them. Never prove that two implementations make
  the same tie choices unless a client needs that fact.
* If only the proof of speed changes, keep the original correctness theorem.
  Analyze the restricted moves of the new implementation. For example, a
  convergence argument can use a more accurate answer than feasibility
  requires. Keep any numerical range hypotheses local to the estimates
  using them.
* If one logical move corresponds to a sequence of internal changes, use a
  relation between states. Preserve the observable result across that
  relation. Account for the number of changes separately. A useful
  representation for the time argument might include outstanding jobs or
  stored credit that have no meaning to the mathematical client.

For example, a paper might first show that every prefix stays feasible,
then bound the score at every step, and finally use both facts to stop.
In [the checked version](../Applications/Envelope.lean), the feasibility
proof is `safe`. The local progress inequality `improve` is passed to
`safe.affine`. Once the upper bound has been proved, the stopping proof
is two lines.

```lean
  (safe.and bound).deadline fun i s t h move =>
    (not_lt_of_ge (h.2.trans (enough i))) (active i s t h.1 move)
```

The contradiction is exactly the paper argument. At the deadline, the
score is at most the tolerance. A further step would require it to be
strictly greater. No proof about earlier stopping times is needed.
The same stopping theorem works if the estimate was proved by another
method. This separation applies to discrete algorithms as well. The
score can be the cardinality of a set or the size of a pending workload.

For a data structure, the corresponding question is whether a client
can distinguish two histories. [History](../Applications/History.lean)
separates the state that must persist from the choices a provider may make.
Read the [abstraction guide](ABSTRACTIONS.md) for the proof interfaces and
the [compiler guide](../MACHINE_TOOLING.md#compiling-open-methods) for the
separate build file. The routing example below illustrates another
reusable interface, for arguments by induction on derived facts.

### Carry two proofs across a representation change

Suppose the implementation stores state `T` and the mathematical proof
uses `S`. A concrete step can correspond to zero, one or several logical
steps. In the following complete excerpt the first simulation relates
observations, and the second pays for work. The two relations have
different types. `view` describes the initial mathematical state, so
initialization has an explicit proof obligation.

```lean
import Engine.Amortized
import Engine.Trajectory

open Engine
variable {S T O : Type} {logical : Dynamics S O} {physical : Dynamics T O}
    {goal : S → O → Prop} {cap : S → Nat}
    {rep : T → S → Prop} {credit : T → S → Nat → Prop} {factor : Nat}

theorem answer (view : T → S) (init : ∀ t, rep t (view t))
    (h : logical.Correct goal) (sim : physical.Simulates logical rep) :
    physical.Correct (fun t out => goal (view t) out) :=
  (sim.correct h).weaken fun t _ all => all _ (init t)

theorem duration (view : T → S) (reserve : T → Nat) (init : ∀ t, credit t (view t) (reserve t))
    (h : logical.Duration cap)
    (sim : physical.Amortizes logical credit (fun _ _ => 1) (fun _ _ => 1) factor) :
    physical.Duration (fun t => reserve t + factor * cap (view t)) :=
  sim.bounded h _ fun t => ⟨_,_,init t,le_rfl⟩

```

In a larger proof, compose local simulations using `left.trans right`
before applying these two rules. The intermediate state can disappear
from the caller's statement. A single logical step can pay for several
internal changes using saved credit. A genuinely expensive change still
needs a source of credit. When both conclusions concern the model of
a deterministic recurrence, `Iteration.solved` combines them. For the
supported register language, `compile_method name from answerProof using timeProof`
accepts the two proofs directly.

## Mathematical source

Import `Engine.Realization` and `open Engine`. Use `Nat` for the natural
numbers when importing this module alone.

* Define an independent relation `R : K → V → Prop` on slots and results.
* A `Routing K V E` has `seeds : List (K × V)`, `rules : K → List E` and
  `fire : V → E → K × V`. These describe how to derive one more fact.
  To make a rule depend on the source slot, put that slot in the rule.
* Prove `theorem proof : r.Realizes score R := by` followed by
  `apply Routing.Realizes.of_induction`. The five goals are
  1. For any a b e, score a ≤ score b implies the two outputs of firing e
     have equal slots and nondecreasing scores.
  2. For every a e, the score of the output is at least the input score.
  3. Every seed satisfies R.
  4. R is closed under each rule.
  5. Every R fact satisfies any predicate closed under the same seeds and
     rules. Induct on the derivation of R, using that predicate.
  Alternatively provide `⟨mono, inc, model⟩` with
  `model : ∀ k v, r.events.Generated (k,v) ↔ R k v`.
  Inspect Engine/Realization.lean for exact types.

## Build

Import `Engine.Materialize`. Use a finite slot type with decidable equality.
`r.output score store policy : K → Option V` returns the best witness, or
none if no value satisfies R there. See Engine/Optimum.lean for the definition
of `Optimum R (fun x y => score x ≤ score y) out`, including absence.

* `proof.correct store policy` gives this guarantee. Choose
  `Dictionary.functional` or `Dictionary.treeMap compare` and
  `(.heap _)` or `(.list _)`. A list policy requires decidable equality on V.
* `proof.heap store` also supplies the comparison and queue operation bounds.
  Clients can just use this expression as the body of a `def` with inferred
  type, or use `proof.heap store |>.1` to select correctness.
* `proof.agree store policy antisymm other alternative` proves that
  two choices give the same function if the score order is antisymmetric.
  For natural values and identity score, use `fun _ _ a b => Nat.le_antisymm a b`.

For functions with parameters, specialize your proof to the parameters
before calling the methods. Run `Engine/check Name` or `Applications/check Name`
for local cached tests and `./machine PATH` for dependency-aware checking.

## Refining an algorithm with whole-history predicates

Import `Engine.Query`. Given an existing certificate `h : r.Realizes score R`,
define any `c : Constraint E Q P` that implements a predicate P on lists of
fired rules. Use `Constraint.any test` for `∃ e ∈ xs, test e = true`,
`c.both d` for the conjunction of two predicates, `Constraint.fold init step finals`
for membership of a fold result in a list, or `c.congr` for a logically
equivalent presentation. A custom constraint has fields start, update,
accept and correct. Only the build requires Q to be finite.

`r.Matching P k v` means that there exists a derivation trace xs ending
in k and v with P xs. A trace begins with a seed and appends one rule per
step. A constraint can require revisiting a slot with a different history.
No proof about the monitor product, queue or dictionary is needed.

* `let t := r.query score c (Dictionary.treeMap compare) (.heap _)` builds
  an index. Query many keys via `keys.map t.get`.
* `h.query c store policy` proves Optimum for t.get and r.Matching P.
* `h.queryHeap c store` adds the operation and comparison guarantees.
* `Optimum.unique h₁ h₂ (fun _ _ a b => Nat.le_antisymm a b)` proves
  agreement for any two natural-valued optimal tables.
* `Optimum.congr` changes the presentation of the independent relation
  given pointwise equivalence. `Optimum.grouped` optimizes over unions
  of sets of keys. Both are independent of the algorithm and backend.

## Composing certified answers

Import `Engine.Deploy`. A mathematical client consumes an `Answer R score`,
which exposes `.get`, `.correct`, `.absent` and `.found`. Use `a.agree b`
for two answers with identical relation and score `id : Nat → Nat`.
A new implementation can return the same type from its own proof.
`a.group members` accepts a function from query keys to lists of original
keys and returns an Answer for `fun j v => ∃ k ∈ members j, R k v`.
`a.congr` transports an Answer through pointwise equivalence.

* `h.solve` yields the answer on R with a heap and inferred storage.
* `h.filter c` yields an answer on r.Matching P using the same defaults.
  `h.solve_spec` and `h.filter_spec c` also include heap bounds.
* `h.usingComponents store policy` and `h.filterWith c store policy`
  override these defaults. Use Dictionary.indexed to infer ordered maps,
  including nested maps for product keys.
* `Constraint.atMost weight limit` implements
  `fun xs => (xs.map weight).sum ≤ limit` with `Fin (limit+2)`.
  Compose several conditions with `.both`. Use `Constraint.summarize`
  for a custom summary via an initial value and a commuting step.

The order is important. Filtering during search can recover witnesses
discarded by the unconstrained optimum. Grouping afterward chooses among
the finished results. Bind the answer once before querying several keys.

## Incremental views

Import `Engine.Incremental` and open Engine. Define `a : Aggregate R K G`
for records R, output keys K, additive commutative group G. The fields are
`contribution : R → K → G` (math), `emit : R → List (K × G)` (sparse
changes) and `local_eq : ∀ r k, Delta.total (emit r) k = contribution r k`.
Use simp for total_cons and total_nil. Repeated keys and zeros are legal.

* With finite record IDs I, `xs : List (Aggregate.Edit I R)` consists of
  pairs (id, some record) for insertion/replacement or (id, none) for deletion.
  The specification for the final rows is
  `xs.foldl Aggregate.revise (fun _ => none)`. For view key k the expected
  total is `a.sum rows k`, a sum of `a.component (rows i) k` over i.
* `let t := a.build xs` infers nested ordered maps. `t.get k` queries the
  cache and `t.get_eq k` proves the formula. `t.write e` and `t.batch more`
  return updated indices. The row parameter is erased in compiled code.
* `let t := a.empty D C` chooses separate dictionary implementations for
  the record table D and cache C. Use Dictionary.indexed (inferred),
  Dictionary.functional, or Dictionary.treeMap compare. Then use
  `t.batch xs`. For equal row parameters, `t.agree u` proves agreement of
  any two implementations, including after arbitrary edits.
* `t.increments_write e` is exact. `t.increments_le xs (n := n) bound`
  bounds the additional increments over a batch by xs.length * (n+n) if
  `bound : ∀ r, (a.emit r).length ≤ n`. Each increment is one aggregate
  dictionary lookup and one update. Each edit also has a record lookup and
  update. The finite sum is never evaluated to maintain the view.

## Expected potential and implementation choice

Import `Engine.Decay`, open Engine, Engine.Stochastic and Engine.Independent.
For finite draws Ω, a process `p : Process Ω S` supplies `stop : S → Bool`
and `step : S → Ω → S`. A law has a rational mass at each outcome.
`Decay p law q V` states 0 ≤ q < 1, nonnegative potential V, a floor of
one for failure, and expected contraction on continuing steps.
`Decay.of_sum term` handles linearity for `V s = ∑ i, term s i`.
`h.random n s` proves failure probability ≤ V s * q ^ n under independent
draws from law. `h.greedy cover enough` proves acceptance for
`GreedyPolicy.run p id V actions n s` if every action appears and the
same bound is below one. `h.transfer d view stop_eq step_eq` moves
both guarantees to another representation. See Engine/Decay.lean for types.
Use `#guard result == expected` for executable tests to avoid depending on
the pretty printer. Use the combined verification suite to audit axioms.

## Reusing an optimum in another algorithm

Import `Engine.Lookup`. For any `a : Answer R score`,
`a.within k deadline` is a Boolean and `a.within_iff k deadline` means
`a.within k deadline = true ↔ ∃ v, R k v ∧ score v ≤ deadline`.
`Dictionary.tabulate D keys cover f` materializes a function f, with
`cover : ∀ k, k ∈ keys`. Use `Dictionary.indexed` for D when a suitable
order is available. Result `t.get k` reads the table and `t.get_eq k`
rewrites it to `f k`. To store two-dimensional data use nested tabulation
with a let-bound row computation outside the inner loop.

For sums of indicators import `Engine.Counting`. `Decay.of_card active`
takes the factor bounds, nonemptiness on failure, a subset proof, and
a marginal survival bound for an element that is still active. It supplies
the entire indicator expansion and floor argument. Use `classical` for
the membership tests inside that proof if necessary. Successful termination
of a finite-set process can use `decide (s.card = 0)`.

## Decision tables

Import `Engine.Tests` for multiple providers and queries. A `Tests P` bundles
a Boolean `.check` and `.correct` proof for a binary predicate P. If
`supply : ∀ w, Answer (R w) score` and `limit : B → Nat`, then
`Tests.thresholds supply limit` certifies the predicate
`fun w b => ∃ v, R w b v ∧ score v ≤ limit b`.
`t.cache rows cols` computes the table on two Enumerations (each gives
keys and covers). `t.miss_eq law b` rewrites the weighted sum of failed
tests to the mathematical `Tests.miss law P b`. All three operations
preserve the same predicate. In Lean include proof hypotheses as explicit
theorem arguments or use `include` for section hypotheses used only in a proof.

For a counting argument where survival implies an event of small mass,
use `Decay.by_events active event factor` from Engine.Counting. The three
local proofs are nonemptiness on failure, every survivor was active and
its event occurred, and the event mass bound. The event can depend on the
state. This version avoids exposing indicators, rearranging sums, or
reasoning about active indices during the probability calculation.

## Approximation and stopping

The [descent source](Progress.lean) describes a transition relation, an
invariant, positive lower bound and potential. Prove that an unsuccessful
transition preserves the invariant and contracts the potential. The package
supplies the logarithmic stopping argument. The certificate does not mention
storage, the actual oracle, or any machine.

* For a stop test and a state update use [IterationDriver](IterationDriver.lean).
  Supply a projection onto the abstract state and local initial, stop and
  transition laws. `impl.refine` attaches a different representation and
  `Refines.trans` composes changes. `impl.run_budget_correct` discharges the
  whole termination argument.
* If the oracle itself either returns a certified transition or proves
  success, use [Decision](Decision.lean). Give a certificate of strict
  progress for every transition, using the always-false predicate in
  LogDescent. `Decision.run_budget_correct` handles early acceptance and
  the log budget. `Decision.run` calls the oracle once for each attempted
  step. Automatic budget choice uses exact real logs and a ceiling.
  For an executable implementation give an explicit natural bound and use
  `run_correct` instead.
* [The ellipsoid client](../Applications/Descent.lean) uses the same local
  geometry for arbitrary separation oracles and for the finite-inequality
  implementation. All computation in that client is over exact reals.

## Additive transformations

[Additive](Additive.lean) gives `Aggregate.transform entries action` for
lists of keyed values and a record-dependent additive homomorphism. It
automatically proves the sparse emission law, including repeated keys.
See [the matrix product](../Applications/SparseColumns.lean). These cost
guarantees count dictionary increments. Arithmetic, key comparison, map
operation cost and evaluation of emit are separate.

## Scope of the worklist backend

The heap theorem counts pushes, pops and key comparisons. The charged volume
is the number of seeds plus the sum of rule-list lengths over finite slots.
A constraint product can multiply the number of slots by the product of the
state counts. A budget B introduces B+2 states. No claim of polynomial
dependence on log B is made. This implementation enumerates the finite slots
to compute a bound. Computing the lists, scoring, map accesses, selecting
among accepting states and final grouping have their own costs. Keep the
table in a let-binding across queries. The backend supplies a measured Lean
implementation. Turning arbitrary routing programs into a checked RAM
program is outside the current compiler fragment.
