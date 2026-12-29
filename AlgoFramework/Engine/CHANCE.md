# Finite independent choices

The finite probability layer is included in `Engine.BasicChance`. The theory uses exact rational probabilities.
For counts, common random inputs, and confidence budgets see [Concentration](TAILS.md).

```lean
import Engine.BasicChance

open Engine.Independent Engine.Stochastic

def fair : Law Bool := Law.uniform Bool
def twoBits : Law (Bool × Bool) := fair.product fair

example :
    twoBits.event (fun z => z.1 = true ∧ z.2 = true) =
      fair.event (fun b => b = true) * fair.event (fun b => b = true) :=
  fair.product_event fair (fun b => b = true) (fun b => b = true)
```

For other finite types, use `Law.uniform Ω` when the type is nonempty,
or `Law.ofWeights w nonneg positiveTotal` for rational weights. The
`Law.uniform_event` theorem computes an event's probability as its
favorable cardinality divided by the cardinality of the type.
`Law.event_eq_sum` exposes the finite sum for a decidable predicate.

Point events simplify directly to masses, including reversed equality.

```lean
example {Ω : Type*} [Fintype Ω] (d : Law Ω) (a : Ω) :
    d.event (fun x => x = a) = d.mass a :=
  d.event_point a

example {Ω : Type*} [Fintype Ω] (d : Law Ω) (a : Ω) :
    d.event (fun x => a = x) = d.mass a :=
  d.event_point_rev a

example {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]
    (d : Law Ω) (e : Law Θ) (a : Ω) (b : Θ) :
    (d.product e).event (fun z => z.1 = a ∧ z.2 = b) = d.mass a * e.mass b :=
  d.product_event_point e a b
```

For an explicit event predicate on finite product types, expose the sums
with `rw [Law.event_eq_sum, Fintype.sum_prod_type]`, then simplify the law,
predicate and finite enumerations. For example, with the definitions above,

```lean
example : twoBits.event (fun z => z.1 = z.2) = (1/2 : ℚ) := by
  rw [Law.event_eq_sum, Fintype.sum_prod_type]
  simp [twoBits, fair] <;> norm_num
```

Simplify constructor equalities first, before calling `norm_num`. Use
`event_point` or the sum form when the cardinality of a filtered set
does not reduce by computation.

The expression `d.probability n (fun xs => P xs)` is the probability
of a predicate of a list of exactly `n` independent draws from law
`d`. For a rational-valued observation use `d.average n observation`.
The successor equations expand a single draw, leaving a smaller
independent sample. The theorems `Law.average_prod` and
`Law.average_zip_prod` factor expectations of products of independent
observations.

## Stop on the first present value

Use any single-draw function `attempt : Ω → Option B`. Returning
`none` requests another draw. The state after the available draws is
`(Process.retry attempt).run xs none`.

```lean
example {Ω B : Type*} [Fintype Ω] (d : Law Ω)
    (attempt : Ω → Option B) (n : Nat) :
    d.probability n (fun xs => (Process.retry attempt).run xs none = none) =
      d.event (fun x => attempt x = none) ^ n :=
  Process.retry_none d attempt n

example {Ω B : Type*} [Fintype Ω] (d : Law Ω)
    (attempt : Ω → Option B) (n : Nat) (b : B) :
    d.probability n (fun xs => (Process.retry attempt).run xs none = some b) =
      d.event (fun x => attempt x = some b) *
        opportunities (d.event (fun x => attempt x = none)) n :=
  Process.retry_some d attempt n b
```

The deterministic first-success facts work for any draw and result types.
For `attempt : Ω → Option B`, `x : Ω`, `xs : List Ω`, `b d : B` and
`c : Option B`, the reduction rules are

- `Process.retry_run_nil attempt c` gives `(Process.retry attempt).run [] c = c`.
- `Process.retry_run_some attempt xs b` gives `(Process.retry attempt).run xs (some b) = some b`.
- `Process.retry_run_state attempt xs c` gives
  `(Process.retry attempt).run xs c = c.orElse (fun _ => (Process.retry attempt).run xs none)`.
- `Process.retry_run_cons attempt x xs` gives
  `(Process.retry attempt).run (x :: xs) none = (attempt x).orElse (fun _ => (Process.retry attempt).run xs none)`.
- `Process.retry_getD_cons attempt x xs d` gives
  `((Process.retry attempt).run (x :: xs) none).getD d = (attempt x).getD (((Process.retry attempt).run xs none).getD d)`.

Use `simp` for the list and present-state equations, including when the
process is unfolded. To show a property of the returned value, prove it
for each successful attempt. To identify the first successful observation,
use the filter-map equation.

```lean
example {Ω B : Type*} (attempt : Ω → Option B) (P : B → Prop)
    (local_ok : ∀ x b, attempt x = some b → P b) (xs : List Ω) (b : B)
    (h : (Process.retry attempt).run xs none = some b) : P b :=
  Process.retry_support attempt P local_ok xs h

example {Ω B : Type*} (attempt : Ω → Option B) (xs : List Ω) :
    (Process.retry attempt).run xs none = (xs.filterMap attempt).head? :=
  Process.retry_filterMap attempt xs

example {Ω B : Type*} (attempt : Ω → Option B) (accept : Ω → Bool)
    (observe : Ω → B)
    (h : ∀ x, attempt x = if accept x then some (observe x) else none)
    (xs : List Ω) :
    (Process.retry attempt).run xs none = ((xs.filter accept).map observe).head? :=
  Process.retry_filter_map attempt accept observe h xs
```

If the one-draw probabilities of two values agree, their probabilities
by the horizon agree by the second formula. The geometric factor
`opportunities q n` is the sum of `q^i` for `0 ≤ i < n`.
`opportunities_balance` proves
`(1 - q) * opportunities q n = 1 - q^n`, including the case `q = 1`.

## Adaptive state

For a more general state type `C`, define a process with a Boolean stop
test and a one-draw update.

```lean
def process {Ω C : Type*} (done : C → Bool) (step : C → Ω → C) :
    Process Ω C :=
  { stop := done, step := step }

example {Ω C : Type*} (p : Process Ω C) (xs : List Ω) (c : C) :
    p.run xs c = xs.foldl p.transition c :=
  p.run_fold xs c
```

The transition retains a stopped state. For an observable result
`observe : C → B`, the value `p.report observe xs c` is an
`Option B`. The following theorems apply to an invariant `inv : C → Prop`
preserved by each update from an active state.

- `p.failure_exact` shows that if the one-step probability of remaining active
  is always `q`, the probability of exhausting `n` draws from an
  active state is `q^n`.
- `p.failure_le_of_hazard` shows that if the local probability of remaining
  active is at most `q` and `0 ≤ q`, that same power is an upper bound.
- `p.event_exact` applies to a final-state event which implies stopping, if
  its one-step probability is always `r` and the one-step survival
  probability is always `q`, its probability by the horizon is
  `r * opportunities q n`.
- `p.terminal_expectation` gives the same formula for a rational terminal
  score, provided the score is zero while active and its conditional
  one-step expectation is `r`.

The local hypotheses quantify over every active state satisfying
`inv`, so the update may depend on all information retained from prior
draws. The initial state must satisfy the invariant and be active.
`p.report_none` identifies the event that the report is absent with
the failure probability. `p.report_some` identifies the event of a
particular reported value with `p.eventProbability` of the corresponding
terminal-state event.

## Authoring a full result

Supply the random tape as a list. The same function `solve` appears in
probability statements and in a pointwise correctness theorem on every
tape. Use a named function, for example

```lean
def solve (xs : List Ω) := p.run xs initial
def work (xs : List Ω) := xs.length
-- theorem ok (xs : List Ω) : ... solve xs ... := ...
-- build_all verified within work for solve from ok
```

Here `Ω` is a concrete type, `p` is a fixed process and `initial` a fixed
state. Each transition takes constant work when it uses a fixed number of
tests and scalar or tuple operations. The generic plan reads the whole
tape once, retaining the state after the stop test first succeeds.
For the number of bits consumed by a fixed-width draw, multiply the
number of tape entries by the width. Both statements also cover an empty tape.

For proofs by list induction use the equations
`p.run [] c = c` and
`p.run (x :: xs) c = if p.stop c then c else p.run xs (p.step c x)`.
The lemma `p.run_stopped h xs` simplifies the remaining run when
`h : p.stop c = true`. For a retry process its stop test is
`Option.isSome`, its update is `fun _ x => attempt x`.

All event probabilities and intermediate fractions have type `ℚ`.
Use `unfold solve` before applying a law about the corresponding process.
