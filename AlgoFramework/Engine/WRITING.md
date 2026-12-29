# Writing an algorithm proof

Start with `import Engine.Basic` and `open Engine`. Keep the mathematical
proof in its own module. Choose the first row that describes the argument.

| What do you need to show? | What to write |
|---|---|
| A function returns a correct answer | `def f (x : A) : B := ...` and `theorem ok (x : A) : goal x (f x) := ...` |
| A sequence of vector updates, extrema or matrix estimates | [Indexed algorithms](ANALYSIS.md) and [finite estimates](ESTIMATES.md) |
| A family of entries defined by their indices | [Finite tables and sums](TABLES.md), `Rectangle.tabulate` |
| A loop maintains an invariant until it stops | `Loop.invariant` and `Loop.Bound.finish` or `repeatWhile.byBudget` |
| One reusable operation satisfies a public contract | `Protocol.represents` or `Protocol.summarizes` |
| Each request depends on earlier answers | [Adaptive clients](ADAPTIVE.md) and `Interface.drive.ranked` |
| Each key has its own state | [Independent objects](REPLICAS.md), `h.replicated` and `Protocol.each_account` |
| Two clients or subroutines must be composed | `h.thenDo g price`, `h.install adapter` and `h.link impl` |
| Recursive operations on a private data structure | [Recursive services](DEVICE.md) and `PricedSimulation` |
| A subroutine has preconditions or private state | `Kernel.Triple`, adding `Pays` if credit crosses calls |
| Any sequence of legal moves works | `Dynamics.Tracks` and `Dynamics.Budget` |

## A function

Write a pointwise theorem. It can be an equality, a predicate, or a
conjunction. Use the same expression `f x` wherever you mean the returned
value. The specification can use arbitrary mathematics. A specification
that just repeats the computation leaves its mathematical meaning unproved.

A fold over `List.range n` visits indices in increasing order. A fold over
`xs` visits the elements in order. Use `step^[n] start` for fixed iteration.
`Kernel.scanResult step xs start` returns `(replies, finalState)` for
`step : S → I → S × O`. Theorems `Kernel.scanResult_state` and
`Kernel.scanResult_length` identify the state with a fold and the reply
count with `xs.length`. A map, scan, fold or iterate may invoke another
traversal. Account for one unit per visit in addition to any inner charge.
For `xs.map f` this gives `xs.length + (xs.map fee).sum` when `fee`
prices `f`. Use `(List.range n).map f` to tabulate by index.

Use ordinary data in a program. Pairs, records, natural numbers, flags,
`Option`, `Sum` and lists of fixed-size items have standard representations.
Read with `(xs[i]?).getD fallback`, write with `xs.set i v`, or initialize
with `List.replicate n v`. The list laws include `List.length_set`,
`List.getElem?_set` and `List.getElem?_replicate`. For a sequence built
from `[]`, use `a :: s`, `s ++ [a]`, `s.tail`, `s.headD d`, `s.length`
and indexed reads or writes. A read-only `List (List A)` supports
iteration over rows and over the entries of `(rows[i]?).getD []`.
Charge a selected row by its own length.

For a batch, `BatchFacts.represents xs step s abstractStep a (R := rel)`
uses just `rel s a` and a one-step preservation proof
`∀ s a i, i ∈ xs → rel s a → rel (step s i) (abstractStep a i)`.
Use `.representsSummary` for a function of the processed prefix, `.cover`
for one fact per processed item or `.origins` to justify all new facts.
`PartialMap.cells xs i` reads a `List (Option V)` with absent default.
`PartialMap.cells_set_update` reduces an in-bounds write to `Function.update`.

## Count events separately

Use `Loop S` for a fixed mathematical input and state `S`. Define it as
`⟨initial, more, next⟩`. Lean infers the decision procedure for `more` at
construction. The transition may depend on parameters of the problem.
With `l : Loop S`, write `l.run n` for a run padded to a fixed horizon.

```lean
theorem complete {S : Type} {l : Loop S} {P : S → Prop}
    {visits resets : S → Nat} {a b d : Nat}
    (inv : l.Invariant P) (hv : l.Bound visits a) (hr : l.Bound resets b)
    (remaining : S → Nat)
    (pay : ∀ s, P s → l.more s →
      1 + remaining (l.next s) ≤ visits s + d * resets s + remaining s) :
    let n := a + d * b + remaining l.start
    P (l.run n) ∧ ¬ l.more (l.run n) :=
  ((hv.add (hr.scale d)).amortize inv remaining pay).finish inv
```

`l.invariant P initial preserve` proves an invariant once. Use
`inv.maintain` to prove another fact assuming the first, then `inv.and`
to combine them. `inv.bound fee credit drop` charges individual events
to a potential. `inv.rounds` is the special case of a strict rank decrease.
Every `Bound` holds for every finite prefix. The event counters and potentials
are functions of the mathematical state and need no stored representation.

For a loop with priced calls, prove these facts about
`repeatWhile.iteration start more step x` for each input `x`. Bound the fee
`fun s => (step x s).cost + 1` by `cap x`. Then
`repeatWhile.byBudget inv pay done` gives the complete loop contract with
time `fun x => (start x).cost + cap x`. Use `byBudgetOn` for an input
precondition. Here the accounting only charges actual iterations. A
fixed-horizon `l.run n` pays for all `n` tests.

## An invariant

Use a state `S`, an invariant `inv : A → S → Prop`, a natural measure
`rank : A → S → Nat`, and a relation `goal : A → B → Prop`. The original
input is available throughout the proof. It need not be stored in the state.

```lean
theorem ok : (Kernel.recurrence start more (Kernel.act next) answer).RunsIn
    goal (fun x => rank x (start x)) :=
  Kernel.runs_recurrence_action start more next answer inv rank initial move finish
```

Here `initial : ∀ x, inv x (start x)`, `move : ∀ x s, inv x s → more s →
inv x (next s) ∧ rank x (next s) < rank x s`, and `finish : ∀ x s,
inv x s → ¬ more s → goal x (answer s)`. Use `refine` with three `?_`
arguments to prove these locally.

If setup or an update calls a nonconstant subroutine, use
`Kernel.iterateCalls start build more next fee answer` and
`Kernel.runs_calls start build more next fee answer inv rank`.
The middle goal also requires `fee s + rank x (next s) ≤ rank x s`.
The resulting estimate is `build x + rank x (start x)`.
A decreasing measure pays for loop overhead. Each function still needs
an implementation fitting the corresponding allowance.

For independent arguments use `h := Dynamics.invariant start more next inv
initial preserve` where `preserve` proves just preservation. Derive more
invariants via `h.maintain`, `h.allFacts` for newly asserted facts or
`h.obligations` for facts that are either established or pending.
`h.countNew keys done keep fresh` bounds iterations by the cardinality of
`keys x` when each step marks a fresh key and keeps existing marks.
`h.run bound answer finish` produces `RunsIn` from a unit-charge budget.
Use `h.runCalls build fee bound answer finish` when the budget charges `fee s + 1` per move.

## A stateful operation

Let `update : S × I → S × O` and `spec : Protocol I O M`. Prove
`h : (Protocol.action start update).Refines spec` with a relation between
private and public state. `Protocol.represents rel initial move` needs
`rel start spec.initial`. For each related pair and request, exhibit a
new public state compatible with the reply and related to the new private
state. Explicitly the step proof must show
`∀ s m i, rel s m → ∃ n, spec.step i m (update (s,i)).2 n ∧ rel (update (s,i)).1 n`.
`h.scan xs` supplies `spec.accepts xs` for the replies of the scan with
`fun s i => update (s,i)` and state `start`.
`h.stream` supplies the whole conversation theorem. Use
`(h.actions g).stream` to feed replies to a second operation.

When `spec = Protocol.history answer`, use
`Protocol.summarizes summary empty step` with `summary : List I → S`.
Prove `start = summary []` and, for each `xs i`, prove both
`(update (summary xs, i)).1 = summary (i :: xs)` and
`answer (i :: xs) (update (summary xs, i)).2`. The newest request is first.

If setup or a request needs more than constant time, use
`Component.priced_provides start build update fee h`, with
`h : ∀ x, (Protocol.action (start x) update).Refines (spec x)`.
For arbitrary construction, state-dependent legal requests or amortized
updates, use `Component.ProvidesOn`. Its `.session` rule exposes a reusable
specification for calls, `.requests` restricts a conversation to valid
inputs, and `.batchOn` accepts a separately proved input domain.

## A subroutine

`p.Triple P Q cost` means that for any mathematical context `x` and
program input `a` with `P x a`, a bounded run can produce `b` with
`Q x b`. Only `a` is given to the program. The estimate `cost x` is up to
a uniform factor and an additive constant. Compose matching assertions
with `.thenDo`. Use `.use` to choose the callee's context, `.refine` to
weaken the postcondition and `.within` to change the estimate. A triple
starting at equality closes to `RunsIn`. A precondition of the form
`fun x a => x = a ∧ valid x` closes on the subtype with `.restrict sample`.

In `p.Pays P Q cost` each assertion has one extra argument for stored
credit. Transfer from ordinary triples with `.paid`. The rules `.first`,
`.second` and `.both` frame independent state and its credit.

## A family of legal moves

Use `d.track` to establish an assertion on all prefixes. Derive other
assertions with `.derive`, combine them with `.and`, and prove an exit
property with `.finish`. Prove a count by `.rounds` or an aggregate
charge by `.budget`. A `Budget` applies to every prefix from each input.
Its `.actions` or `.realize` rule connects the argument to a chosen state
representation, initialization, one legal move, and return rule.

## Request the end theorem

A separate module imports the proof and `MachineKit.FunctionPlans`.
For a pointwise theorem write `build_all result within time for f from ok`.
For a complete work theorem write `build_all result within time from ok`.
Here `time : A → Nat` is the promised estimate. The shared interface adds
a single input-reading term and a constant. The build checks every charged
call. Put `attribute [local function_plan] implementation` in that build to
choose an `Algorithm f` or a `Solves` / `RunsIn` theorem with postcondition
`fun x y => y = f x`. This applies at calls inside other operations too.

## Returning and exchanging collections

Use ordinary pairs for a computation that switches between two collections.
For instance, the following definitions describe a constant amount of work
per round, independently of both list lengths.

```lean
abbrev S := List Nat × List Nat
def rotate (q : S) : S := (q.2, q.1)
def out (p : Nat × S) := rotate^[p.1] p.2
```

A correctness theorem about `out p` can use induction on `p.1`. The time
bound for `build_all` is `fun p : Nat × S => p.1 + 1`. The same exchange
can depend on a test inside the round. Keeping two independently edited
versions of the *same* list is a different operation. Give the proof a
construction of the second version and account for the work it performs.
