# A service with early stopping

Use `import Engine.Basic` and `open Engine`. Work with mathematical lists
and numbers. For constructor calculations use
`cases a <;> simp [definitions] <;> omega`, including nonrecursive
branches. Simplification alone does not commute additions. Avoid
`decide` for propositions with variables, even unused state arguments.
Use the same operation name for client lemmas and the service contract.
If an operation ignores the request, its lemmas can quantify over the
request anyway. When a short alias is useful, `abbrev` allows Lean to see
through it. With a `def`, include every wrapper in `simpa [step, ...]`
when matching an unfolded result.

Choose a construction parameter P, private state S, request I,
reply O and mathematical state M. These can be ordinary Lean types.
For a stream of identical requests, I may be Nat and the service can
ignore the request value.

## Specify the replies

```lean
def spec (p : P) : Protocol I O M where
  initial := ...                -- initial mathematical state
  step i m o n := ...           -- meaning of reply o and next state n
```

The proposition `(spec p).accepts requests replies` requires a valid
transition and the correct reply for every request, starting at
`(spec p).initial`. The spec can describe an equation instead of
computing the new state. Put all constraints needed for a unique
observable answer into the relation.

## Write the two functions

`start : P → Charged S` describes initialization.
Use `Charged.pay k (List.replicate k v)` to initialize k entries to v.
`step : S → I → Charged (S × O)` describes one update and reply.
A `Charged X` has fields `.value : X` and `.cost : Nat`. An operation
doing fixed work can use `.free x`, with zero extra charge.

`editPrefix visit seed xs` edits a list in place, with a running state.
It returns the edited list and final running state, charging one per
item visited. The visiting function

```lean
visit : B → A → A × B × Bool
```

takes the current state and item. It returns the new item, new state,
and whether to continue. A false flag keeps the unvisited suffix intact.
The seed may be constant or depend on the request. The running state B
is also the reply type when the step returns the prefix edit directly.

* On `[]` the result is `.free ([], seed)`.
* On `a :: rest` with `visit seed a = (b,t,false)` it is
  `.pay 1 (b :: rest, t)`.
* On `a :: rest` with `visit seed a = (b,t,true)` let
  `r := editPrefix visit t rest`. The result is
  `.pay (1 + r.cost) (b :: r.value.1, r.value.2)`.
* `simp [editPrefix.cons, visit]` reduces these equations on constructors,
  along with `.pay` and `.free` projections. `simp` also knows
  `(editPrefix visit seed xs).value.1.length = xs.length`.
* If induction yields an equation about the child, keep that application
  intact, e.g. by using `simp only [editPrefix.cons, visit, ...]` or
  `change`. Use `simp [...] <;> omega` to handle residual arithmetic even in
  branches doing no recursive work. For boolean items use `cases a` to expose constructor cases.
  For powers, `pow_succ` exposes a constant factor. `omega` can combine
  additions and constant multiples of an unknown quantity. Avoid arbitrary
  products when a branch or a conditional suffices.

## Change a prefix selected by a predicate

When the test and the change depend only on the current entry, use
`GuardedPrefix`. Each visit to an active entry changes it and collects
a contribution to the reply. The first inactive entry stops the scan
and stays unchanged. The remaining suffix is never inspected. For
additive replies use

```lean
abbrev scan (i : I) := GuardedPrefix.sum
  (fun a : A => ...) (fun a => ...) (fun a => ...)
abbrev step (xs : List A) (i : I) := (scan i).run 0 xs
```

The three functions give the test (an ordinary decidable proposition),
the replacement, and the contribution. For more general replies use
a record `p : GuardedPrefix A S` with fields `active : A → Prop`,
`test : DecidablePred active`, `change : A → A` and
`collect : S → A → S`. Write `test a := by unfold ...; infer_instance`
if the predicate is named. The arguments below refer to `p := scan i`
and `r := p.run seed xs`. Keep component definitions as `abbrev`
for dot notation and arithmetic. Where needed use
`dsimp [scan, ...] at h ⊢` before arithmetic.

* `p.boundary seed xs` gives the existential statement in
  [the boundary rule below](#a-scan-that-stops-early), with
  `p.active` and `p.change`. There are no visit obligations.
* `p.map_eq f keep seed xs` proves `r.value.1.map f = xs.map f`
  given `keep : ∀ a, p.active a → f (p.change a) = f a`.
* `p.maintain P keep seed before` preserves `∀ a ∈ xs, P a` given
  `keep : ∀ a, p.active a → P a → P (p.change a)`.
* For a zero seed, `p.sum_change w pay xs` proves
  `(r.value.1.map w).sum = (xs.map w).sum + r.value.2`.
  The only obligation is
  `pay : ∀ a, p.active a → ∀ s, w (p.change a) + s = w a + p.collect s a`.
  For a general seed, `p.balance w meter pay seed xs` is the balance
  rule below, with an extra `p.active a` hypothesis in `pay`.
* `p.progress mark gain seed xs` gives
  `(xs.map mark).sum + r.cost ≤ (r.value.1.map mark).sum + 1`
  given `gain : ∀ a, p.active a → mark a + 1 ≤ mark (p.change a)`.
* `p.atHead (P := P) yes no seed xs` gives `∀ a ∈ r.value.1.head?, P a`
  from `yes : ∀ a, p.active a → P (p.change a)` and
  `no : ∀ a, ¬p.active a → P a`.
* `p.isChain both last seed chain` preserves `chain : xs.IsChain R`
  with just two obligations. Only pairs affected by the scan occur.

```lean
both : ∀ a b, R a b → p.active a → p.active b → R (p.change a) (p.change b)
last : ∀ a b, R a b → p.active a → ¬ p.active b → R (p.change a) b
```

For a test depending on earlier visits, use the more general scan
below.

## A scan that stops early

A single argument about `visit` can replace induction on the scan.
For `r := editPrefix visit seed xs`, the following rules cover the
entries changed, the new boundary and the untouched suffix.

| Desired fact | Local obligation |
| --- | --- |
| `editPrefix.head visit seed xs` | The new head is `xs.head?.map (fun a => (visit seed a).1)`. |
| `editPrefix.map_eq visit f keep seed xs` | `keep : ∀ s a, f (visit s a).1 = f a` preserves `xs.map f`. |
| `editPrefix.related visit skip change seed xs` | `∀ a, R a a` and `∀ s a, R a (visit s a).1` give `List.Forall₂ R xs r.value.1`. |
| `editPrefix.isChain visit pair seed old` | For every adjacent pair related by R, its new values are related by R. |

Here `old : xs.IsChain R` uses only adjacent pairs. For the last rule,
`pair` is exactly

```lean
section
variable {S A : Type} (visit : S → A → A × S × Bool) {R : A → A → Prop}
example (pair : ∀ s a b, R a b →
    R (visit s a).1 (if (visit s a).2.2 then (visit (visit s a).2.1 b).1 else b))
    (seed : S) {xs : List A} (old : xs.IsChain R) :
    (editPrefix visit seed xs).value.1.IsChain R :=
  editPrefix.isChain visit pair seed old
end
```

Use `ChainBounds.propagate chain first advance` to deduce `∀ a ∈ xs, P a`
from `chain : xs.IsChain R`, `first : ∀ a ∈ xs.head?, P a` and
`advance : ∀ a b, R a b → P a → P b`. For ordered intervals,
`ChainBounds.overlap stamp span chain first positive` uses
`R a b := span a + span a ≤ span b ∧ stamp a < stamp b + span b`.
A head bound `now < stamp a + span a` and positive spans then give
`now < stamp a + (span a + span a)` everywhere. Use `overlap_le`
for nonnegative spans and weak inequalities.

The exact affected prefix has a description independent of the
running state. Suppose `active : A → Prop` and `replace : A → A`.
Prove the following two facts from a single visit.

* `go : ∀ s a, active a → (visit s a).2.2 = true ∧ (visit s a).1 = replace a`
* `stop : ∀ s a, ¬active a → (visit s a).2.2 = false ∧ (visit s a).1 = a`

Then `editPrefix.boundary visit active replace go stop seed xs` gives

```lean
∃ front rest, xs = front ++ rest ∧ (∀ a ∈ front, active a) ∧
  (∀ a ∈ rest.head?, ¬ active a) ∧
  (editPrefix visit seed xs).value.1 = front.map replace ++ rest ∧
  (editPrefix visit seed xs).cost = front.length + (if rest.isEmpty then 0 else 1)
```

For `active : A → Bool`, use `editPrefix.boundary_bool` with the same
arguments. It gives the last two equalities for `xs.takeWhile active`
and `xs.dropWhile active` directly.

## Charge the progress

Choose any natural marker for each entry. A continuing visit must
increase it by at least one. A stopping visit must preserve or
increase it. At most one visit is unpaid.

```lean
section
variable {S A : Type} (visit : S → A → A × S × Bool)
example (mark : A → Nat)
    (step : ∀ s a, mark a + (if (visit s a).2.2 then 1 else 0) ≤ mark (visit s a).1)
    (seed : S) (xs : List A) :
    (xs.map mark).sum + (editPrefix visit seed xs).cost ≤
      ((editPrefix visit seed xs).value.1.map mark).sum + 1 :=
  editPrefix.cost_le_progress visit mark step seed xs
end
```

The bound telescopes over successive requests. For a nonnegative
increment δ in an ordered additive commutative monoid, use
`editPrefix.movement visit mark δ nonneg step seed xs`. It charges
`r.cost • δ` and allows δ at the stopping point.

## Mathematical observations

* `changes xs ys` counts the different positions in lists of equal length.
  `editPrefix.changes_eq visit different seed xs` proves
  `changes xs (editPrefix visit seed xs).value.1 = (editPrefix visit seed xs).cost`
  from `different : ∀ s a, (visit s a).1 ≠ a`.
* `weighted b w xs` is the sum of `w a * b^i` for items a at positions i
  starting at zero. It simplifies on the empty list to zero and on
  `a :: rest` to `w a + b * weighted b w rest`. For concrete item types
  give a weight function `w : A → Nat`.
  `weighted.lt_pow b w small xs` proves `weighted b w xs < b ^ xs.length`
  when `small : ∀ a, w a < b`.
  `weighted.replicate_zero b w a h n` proves
  `weighted b w (List.replicate n a) = 0` from `h : w a = 0`.
  `weighted.append b w xs ys` gives the sum of the two values, with
  the second multiplied by `b ^ xs.length`.

## Work paid by progress

The running state of a visit can be just a counter. Write
`editPrefix (visit i) seed xs` to give each call access to its request
`i`. The operation itself need only return the new entries and the
final counter. The following rules refer to `r := editPrefix visit seed xs`.

* `editPrefix.maintain visit P keep seed before` preserves a predicate
  on the entries. Use `before : ∀ a ∈ xs, P a` and
  `keep : ∀ s a, P a → P (visit s a).1`.
* `editPrefix.balance visit weight meter pay seed xs` gives
  `(r.value.1.map weight).sum + meter seed =
  (xs.map weight).sum + meter r.value.2`. For that, prove
  `pay : ∀ s a, weight (visit s a).1 + meter s =
  weight a + meter (visit s a).2.1`. Use `id` for a numerical meter.
  `editPrefix.conserve` proves the corresponding conservation law
  when total weight plus the meter stays constant.

Use `service.progressFor` to pay for a stream by increases in a
quantity `mark : S → Nat`. The setup parameter is `P` and the batch
input is `Batch := List I × P`. The premise `good x` may constrain
the entire input. In particular, the invariants in this proof can
use a bound on all the requests, even when the operations don't
receive it. Here is the shape of the proof.

```lean
theorem ok : (service start step).batch.RunsFor good
    (fun x ys => (spec x.2).accepts x.1 ys)
    (fun x => allowance x + x.1.length) := by
  refine service.progressFor (setup := allowance) K view inv mark ?_ ?_ ?_
  · intro x s hx hs
    -- hx : good x, hs : inv x s. Show (start x.2).cost + mark s ≤ allowance x.
  · intro x hx
    -- Show inv x (start x.2).value and view (start x.2).value = (spec x.2).initial.
  · intro x hx s i hs hi
    -- hi : i ∈ x.1. For t := step s i show
    -- inv x t.value.1 ∧ (spec x.2).step i (view s) t.value.2 (view t.value.1) ∧
    -- mark s + t.cost ≤ mark t.value.1 + K
-- build_all verified from ok
```

Use `view := id` if the state itself is the model. `K` is any fixed
natural. For a decreasing potential instead, `service.batchFor` takes
`K view inv credit` and the last two proofs above. Add
`(start x.2).cost + credit x (start x.2).value ≤ allowance x` to
initialization and prove `t.cost + credit x t.value.1 ≤ K + credit x s`.
A promise must admit an input. If empty lists and zero parameters do
not work, supply a `Nonempty (Subtype good)` instance.

### Geometric estimates

For `chain : xs.IsChain R` use
`chain.imp_of_mem_imp (fun a b ha hb hab => ...)` to weaken R on
all consecutive entries. In particular, suppose
`doubling : xs.IsChain (fun a b => span a + span a ≤ span b)`
and `positive : ∀ a ∈ xs, 0 < span a` for natural spans.

* `ChainBounds.div_progress hd move` gives `a/d + 1 ≤ b/d`
  from `hd : 0 < d` and `move : a + d ≤ b`.
* `ChainBounds.sum_div_le span value M doubling positive bound`
  gives `(xs.map (fun a => value a / span a)).sum ≤ M + M`
  if `bound : ∀ a ∈ xs, value a ≤ M`.
* `ChainBounds.sum_div span M doubling positive` handles a constant
  numerator. For any sequence of halving weights, use
  `ChainBounds.sum_halving w chain cap` with the cap on the head.

## A configuration determined by the state

If `config : S → P` stays fixed (often `List.length`), specify the
operation directly at `config s` for each state s. Choose `view : S → M`
and `credit : S → Nat`. An amortized allowance K and setup allowance
`size : P → Nat` yield both a reusable contract and the stream theorem.

```lean
theorem localProof : (service start step).Provides spec
    (fun p => size p + 1) (fun _ _ => K + 1) := by
  refine service.indexed (size := size) K config view credit ?_ ?_ ?_ ?_
  · intro p
    -- For z := start p, show config z.value = p ∧
    -- view z.value = (spec p).initial ∧ z.cost + credit z.value ≤ size p
  · intro s i
    -- config (step s i).value.1 = config s
  · intro s i
    -- (step s i).cost + credit (step s i).value.1 ≤ K + credit s
  · intro s i
    -- For r := (step s i).value, prove just
    -- (spec (config s)).step i (view s) r.2 (view r.1)

def work (x : List I × P) := size x.2 + x.1.length
theorem ok : (service start step).batch.RunsIn
    (fun x ys => (spec x.2).accepts x.1 ys) work :=
  localProof.linear
-- build_all verified from ok
```

The export uses the exact estimate in the theorem. Put the name of your
final proof after `from`. No second copy of the estimate is necessary.
Use `size := id` when the parameter is the construction size.
Give any independent mathematical lemmas before `localProof`. For
additive credit `def credit (xs : List A) := (xs.map weight).sum`,
a single-item payment law replaces induction on the cost. With
`allow : B → Nat` as the allowance at each running state, prove

```lean
pay : ∀ s a, let t := visit s a
  1 + weight t.1 + (if t.2.2 then allow t.2.1 else 0) ≤ allow s + weight a
```

Then `editPrefix.amortized visit weight allow pay seed xs` is exactly

```lean
(editPrefix visit seed xs).cost + credit (editPrefix visit seed xs).value.1
  ≤ allow seed + credit xs
```

A constant `fun _ => K` is fine for `allow`. The lemmas
`List.map_replicate`, `List.sum_replicate_nat` and `List.sum_cons`
simplify credits. The algorithm does not compute the credit.
