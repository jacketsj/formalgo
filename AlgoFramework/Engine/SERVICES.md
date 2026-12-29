# Data structures and clients

Use `import Engine.Basic` and `open Engine`. Give the mathematical state
and one observable operation. Choose a private state, define how a request
transforms it, and prove that each step agrees with the public operation.
A traversal proof is already available for every request stream.

## Public behavior

For a starting value `initial : M` and a pure function
`update : M × I → M × O`, define `spec := Protocol.action initial update`.
Then `spec.accepts requests replies` is the independent inductive trace
specification. It means exactly one reply per request, in order, with
the corresponding state transitions from initial. The state comes first
on **both** sides of update. `spec.step i m o n` means `(n,o) = update (m,i)`.
You may define spec using pattern matching, lists, append or any pure
mathematics. A more general protocol can specify a relation instead.

## Private state with a fixed initial value

Use ordinary Lean definitions. A `Charged A` is `⟨value, cost⟩` with
projections `.value` and `.cost`. A request has a built-in constant charge.
Use `.free v` for no additional work, and `.pay xs.length v` for a traversal
of xs, including reversal. For example, `.pay xs.length (state, reply)`
constructs a charged pair. Parentheses alone construct ordinary pairs. Charge the length even if several observations
share one traversal. Ordinary choices, list length, head, tail, adding
one item at either end, reading and updating an entry have no extra
charge. Keep the representation and the logical model separate.

```lean
-- start : S
-- step : S → I → Charged (S × O)
-- view : S → M, inv : S → Prop, credit : S → Nat
-- initial : M, update : M × I → M × O
-- spec := Protocol.action initial update
-- fee : Nat is a constant you choose, covering additional work per step
def work (xs : List I) : Nat := xs.length
theorem ok : (serve start step).RunsIn spec.accepts List.length := by
  refine serve.action fee view inv credit ?_ ?_
  · -- inv start ∧ view start = initial ∧ credit start = 0
  · intro s i hs
    -- For t = step s i show inv t.value.1,
    -- (view t.value.1, t.value.2) = update (view s, i),
    -- and t.cost + credit t.value.1 ≤ fee + credit s.
-- build_all verified within work from ok
```

Use `fun _ => True` for an unnecessary invariant or `fun _ => 0` for
zero credit. For relational specs use
`serve.amortized (fee := fee) view inv credit`. The operation goal then
has the form `spec.step i (view s) t.value.2 (view t.value.1)`.

## A reusable component with a construction parameter

For a capacity, configuration or other parameter P, use
`start : P → Charged S` and the same step type as before. Include the
parameter in S if step needs it. Use `view : P → S → M`, `inv : P → S → Prop`,
`credit : P → S → Nat`, `initial : P → M`, `update : P → M × I → M × O`.
Name the public spec `spec p := Protocol.action (initial p) (update p)`.
The build allowance `cost : P → Nat` and `fee : P → Nat` cover extra
work. Use zero for constant-time operations without potential.

```lean
theorem localProof : (service start step).Provides spec
    (fun p => cost p + 1) (fun p _ => fee p + 1) := by
  refine service.action (build := cost) (fee := fee)
    view inv credit initial update ?_ ?_
  · intro p
    -- For t = start p show inv p t.value, view p t.value = initial p,
    -- and t.cost + credit p t.value ≤ cost p.
  · intro p s i hs
    -- Same three step facts with p passed to view, inv, credit, update and fee.
theorem ok : (service start step).batch.Solves
    (fun x ys => (spec x.2).accepts x.1 ys)
    (fun x => cost x.2 + 1 + (1 + (fee x.2 + 1)) * x.1.length + 2) :=
  localProof.uniform
-- build_all verified within work from ok
```

Define the advertised `work : List I × P → Nat` separately, as a simple size
bound. `localProof` applies to any client, including choices depending
on previous replies. `localProof.pipe other` feeds replies to a second
component with a uniform fee. `localProof.refine` changes the public
model by a simulation. Neither reveals the private credit.

## Lean details

* Products and `Option Nat` work as inputs and outputs. For updates
  use ordinary `if i = none then ... else ...`, `i.getD 0`,
  `if xs.length = 0 then ... else ...`, `xs.head?`, `xs.tail`, `xs.reverse`,
  `ys ++ [x]`, `xs.set k x`. Prove branches with `cases i` or
  `by_cases e : ...` and `simp [step, view, update, e, Charged.free]`.
* `List.reverse_cons`, `List.append_assoc`, `List.reverse_reverse` and
  `List.length_reverse` are useful. Use `simp [...] <;> omega` when
  arithmetic might remain after simplification.
* When an abstract state already has the desired representation, the
  view can be the identity. The operation proof still needs the invariant
  and the credit inequalities.
