# A family of independent objects

Use `import Engine.Basic` and `open Engine`. A request specifies a key
and an input. Specify one object and implement a single request on it.
The same proof applies to many objects with interleaved requests. Only
the selected object changes. The theorem covers arbitrary valid streams.

## A local account and a specification in one proof

When the stored and mathematical states coincide, define a local
`spec : Protocol I O V` and `handle : V × I → V × O` as below.
For two measurements `charge receive : O → Nat`, let
`bal : V → Nat` measure credit held between operations. Check one
transition and its inequality together.

```lean
abbrev Input := List (Nat × I) × Nat
def allSpec := Protocol.each (fun _ : Nat => spec)
def goal (x : Input) (ys : List O) :=
  allSpec.accepts x.1 ys ∧ (ys.map charge).sum ≤ (ys.map receive).sum

theorem ok : (Protocol.replicas handle).batch.RunsFor
    Protocol.within goal Protocol.volume := by
  refine Protocol.replicateAccount spec charge receive bal rfl rfl ?_
  intro i m
  -- With z = handle (m,i), prove
  -- spec.step i m z.2 z.1 ∧ charge z.2 + bal z.1 ≤ receive z.2 + bal m
-- build_all verified from ok
```

The two `rfl` arguments prove `spec.initial = default` and
`bal spec.initial = 0`. When using a logical representation relation,
prove refinement of `spec.withAccount charge receive bal` and use
`h.replicatedAccount zero`.

### Arithmetic

Use `Nat.dist a b` for the absolute difference, defined by
`a - b + (b - a)`. The simplifier knows `Nat.dist_self`.
`Nat.dist.triangle_inequality a b c` gives
`Nat.dist a c ≤ Nat.dist a b + Nat.dist b c`.
When a branch test mentions a defined function, keep it folded during
`simp [h]` so the hypothesis matches. Use `omega` for the resulting
linear inequalities.

## One object

I is the local request type, O the reply type, M the model, V the
representation. In the program use naturals, flags and fixed-size
products. The initial representation is `default`, which is zero for Nat,
false for Bool, and componentwise for pairs. The model is unrestricted.
The order in `handle : V × I → V × O` puts the state first on both sides.

```lean
def spec : Protocol I O M where
  initial := ...
  step i m o n := ...  -- legal reply o and next logical state n
def handle (x : V × I) : V × O := ...
theorem one : (Protocol.action default handle).Refines spec := by
  refine Protocol.represents rel ?_ ?_
  · -- rel default spec.initial
  · intro v m i h
    -- h : rel v m
    -- ∃ n, spec.step i m (handle (v,i)).2 n ∧ rel (handle (v,i)).1 n
```

For identical state types use `rel := Eq` and `rintro v _ i rfl`.
If the mathematical specification is a function,
`Protocol.action initial update` gives the step equation
`(n,o) = update (m,i)`.

## Multiple objects

Define `allSpec := Protocol.each (fun _ : Nat => spec)`.
Its state is `Nat → M`, initially constant. A request `(k,i)` runs
`spec.step i (m k) o next` and replaces m by `Function.update m k next`.
`allSpec.accepts xs ys` states that every request in xs received the
corresponding legal answer in ys. It remembers all the intervening
logical states existentially.

```lean
abbrev Input := List (Nat × I) × Nat
def goal (x : Input) (ys : List O) := allSpec.accepts x.1 ys ∧ ...
theorem ok : (Protocol.replicas handle).batch.RunsFor
    Protocol.within goal Protocol.volume := by
  refine one.replicated.refine ?_
  intro x ys valid trace
  -- x.1 is the request sequence, x.2 the number of objects
  -- valid : ∀ a ∈ x.1, a.1 < x.2
  -- trace : allSpec.accepts x.1 ys
  exact ⟨trace, ...⟩
-- build_all verified from ok
```

The work estimate `Protocol.volume x` is `x.2 + x.1.length`,
including initialization. The collection has an abstract supplier.
A build chooses a representation and proves its bound. No supplier
needs to be chosen in the source.

## Accounting for other quantities

For observable quantities `charge receive : O → Nat` use an arbitrary
local balance `bal : M → Nat`. For `h : allSpec.accepts xs ys`,
`Protocol.each_account` gives a proof of
`(ys.map charge).sum ≤ (ys.map receive).sum`.

```lean
  refine Protocol.each_account (s := fun _ : Nat => spec) h
    charge receive (fun _ => bal) ?_ ?_
  · intro k
    -- bal spec.initial = 0
  · intro k i m o n hs
    -- hs : spec.step i m o n
    -- charge o + bal n ≤ receive o + bal m
```

This argument applies to any key type with decidable equality.
Objects may also have different specifications and balances.
`Protocol.each_telescope` works over an ordered additive commutative
monoid. It can also track local invariants, deposits from requests, and
nonzero initial and final balances. For a single object use
`Protocol.Trace.account` and `Protocol.Trace.telescope`.
