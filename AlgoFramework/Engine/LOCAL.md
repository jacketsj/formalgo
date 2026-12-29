# State changes, costs and inductive facts

Use `import Engine.Basic`, `open Engine`. Write ordinary Lean. Start
with a mathematical specification independent of the chosen computation.
Always annotate quantified list indices, as in `∀ k : Nat, ...`.
Lean also supports Fin indices, so it cannot guess.
Give every named estimate a definition, including `work : I → Nat` used by
the build command. Use a lambda for an estimate if it has no name.
State input hypotheses as a predicate `valid : I → Prop`. Use `RunsFor`
with just that predicate. Leave example inputs and Nonempty instances out
of the proof. The build handles ordinary input shapes automatically.

## Process a sequence with a changing suffix

A `Charged A` is `⟨value, cost⟩` with projections `.value` and `.cost`.
Use `.free v` for zero extra cost and `.pay n v` for n extra units. A step pays one unit automatically.
Use ordinary `if test then ⟨..., ...⟩ else ...`. Store fixed inputs only
once, outside the mutable state. Use `(rows[i]?).getD []`, `xs.set i v`,
`List.replicate n v`, `ys ++ items.map f` or `items.map f ++ ys`. Price a replication by n and
a mapped append by items.length. Scalar operations and indexing are free.

```lean
-- I, S, A, B are the input, state, item and output types.
-- start : I → Charged (S × List A)
-- step : I → S → A → List A → Charged (S × List A)
-- finish : S → B
-- valid : I → Prop (the mathematical promise on an input)
-- result : I → B → Prop, work : I → Nat
-- inv : I → S → List A → Prop, bank : I → S → Nat, allowance : I → Nat
theorem ok : (consume start step finish).RunsFor valid result
    (consume.estimate start allowance) := by
  refine consume.fundedFor inv bank ?_ ?_ ?_
  · intro i hi
    -- initial invariant and bank i (start i).value.1 ≤ allowance i
  · intro i hi s a rest h
    -- h : inv i s (a :: rest)
    -- for t = step i s a rest, show inv i t.value.1 t.value.2 and
    -- Funded (bank i) s rest t
  · intro i hi s h
    -- h : inv i s [] gives the goal result i (finish s)
-- build_all verified within work from ok
```

Each move takes one item and returns the next state and the entire next
sequence. Use `by_cases e : ...`, then `simp only [step, if_pos e]`
or `simp only [step, if_neg e, Charged.free]`. After splitting, prove
the invariant and the funding separately with `constructor`.

## Charging a batch once

`consume.fundedFor` counts each item on creation. Its estimate is the
initialization cost plus the initial item count plus the allowance.
The allowance covers all the nonconstant calls and all new items.
The bank holds what remains of that allowance. A step is funded when
its cost pays for the increase over the remaining length and this cost
is covered by a decrease of the bank.

* `exact Funded.keep` settles the funding of `Charged.free (s, rest)`.
* For `⟨(next, rest ++ items.map f), items.length⟩` use
  `exact Funded.appendMap paid` where `paid : bank i s = items.length + bank i next`.
  There is also `Funded.prependMap` for prepending a mapped batch.
* `Funded.of_le` takes a spending inequality and a length inequality
  when there is no exact payment.

For unrestricted inputs use `.RunsIn result (consume.estimate start allowance)`
and `consume.fundedAll` with no `hi`. To choose your own credit on
the entire state and pending sequence use `consume.proveFor inv credit`
or `consume.prove inv credit`. The initial goal then requires setup cost
plus initial credit at most the time estimate and each step spends
its cost plus one from the credit. For arbitrary loops, use
`repeatWhile start more step finish` with `more : S → Prop`,
`step : I → S → Charged S`, and `repeatWhile.proveFor` or `.prove`.

## Credits

`PartialMap.cells m i` reads a list of optional entries, default none.
`unspent xs w m` totals weights `w` on the items in `xs` at indices
where `m` is absent. Combine independent credits by addition and scaling.
For row lengths use `unspent rows List.length m`. The equality
`unspent_row rows m i v inside fresh`, where `inside : i < m.length`
and `fresh : PartialMap.cells m i = none`, reads

```lean
unspent rows List.length m = ((rows[i]?).getD []).length +
  unspent rows List.length (m.set i (some v))
```

`simp only [unspent_rows_blank, le_refl]` reduces the initial credit of a
blank table `List.replicate n (none : Option V)` to `rows.flatten.length`.
The automatic per-item charge in `consume.fundedFor` is independent of this account.

## Induction and optimal representatives

`Routing K V E` is a mathematical inductive specification. It has
`seeds : List (K × V)`, `rules : K → List E`, `fire : V → E → K × V`.
For such a p, `p.Derives k v` is the **least** relation containing seeds
and closed under applying any rule at a derived key to its value. It can
define a mathematical witness relation directly. It mentions no algorithm.
Given `h : p.Derives k v`, `h.induct (fun k v => P k v) seed extend`
proves `P k v` from `seed : ∀ k v, (k,v) ∈ p.seeds → P k v` and
`extend : ∀ k v e, P k v → e ∈ p.rules k → P (p.fire v e).1 (p.fire v e).2`.

A domain hypothesis may be expressed as `p.Preserves P`, meaning
`(∀ x ∈ p.seeds, P x.1) ∧ ∀ k, P k → ∀ v e, e ∈ p.rules k → P (p.fire v e).1`.
Use `Routing.Preserves.key hi h` to get `P k` from `hi : p.Preserves P` and
`h : p.Derives k v`.

`Optimum R (· ≤ ·) m` says for **every** k, none iff no v satisfies
`R k v`, and any stored v satisfies R with least value. Use this directly
in the specification. For natural values the following are proof rules.

* `p.Pending id (PartialMap.cells m) q` says stored and outstanding
  facts are derived, stored ranks precede pending ranks, and seeds and
  consequences of stored facts are covered or pending.
* `Routing.Pending.blank p id n` proves this for a length n blank table
  and p.seeds. Given `h` for `x :: xs`, `h.head : p.Derives x.1 x.2`.
* `h.discard present` gives the fact for xs when `present : PartialMap.cells m x.1 ≠ none`.
* `h.write inside fresh low inc` gives it for `m.set x.1 (some x.2)`
  and `xs ++ (p.rules x.1).map (p.fire x.2)`. Supply the bounds and
  absence as above, `low : ∀ y ∈ xs, x.2 ≤ y.2` and
  `inc : ∀ e ∈ p.rules x.1, x.2 ≤ (p.fire x.2 e).2`.
* `h.perm order` changes the sequence by a permutation.
* At `[]`, `h.minimum mono` proves `Optimum p.Derives (· ≤ ·) (PartialMap.cells m)`
  given `mono : ∀ a b e, a ≤ b → (p.fire a e).1 = (p.fire b e).1 ∧
  (p.fire a e).2 ≤ (p.fire b e).2`.

## Order

`Band k width q` means the Nat keys are nondecreasing and within width.
`Band.single k width x` proves this on [x]. Given `h : Band k width (x :: xs)`,
use qualified names (Band is an abbrev). `Band.tail h` holds for xs. `Band.first h` gives `∀ y ∈ xs, k x ≤ k y`.
`Band.advanceMap h items f levels` gives the band on
`xs ++ items.map f` when `levels : ∀ e ∈ items, k (f e) = k x + width`.
