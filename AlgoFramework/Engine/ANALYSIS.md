# Indexed algorithms and finite histories

Use `import Engine.BasicAnalysis` and `open Engine`. This adds finite
sums, indexed extrema, rounding and potential estimates to
[the basic interface](WRITING.md). It contains no solver.

Name a recurrence lemma `path_next` or `step_eq`. Lean reserves
`rec`, `local`, `prefix` and `variable` for syntax. When unfolding
a definition with a leading `let`, use `dsimp only [name]` before
`split` to expose its branch condition.

## Writing a finite-dimensional iteration

An ordinary iteration may use **finite functions directly** as its
private state. This avoids lists, length invariants and transport
lemmas in the proof of the algorithm. Here is the shape with an
arbitrary mathematical update and observation.

```lean
section
variable {X Y : Type} {S : X → Type}
    (init : ∀ x, S x) (step : ∀ x, S x → S x) (T : X → Nat)
    (out : ∀ x, S x → Y)

example (x : X) : Y := out x (History.atStep (step x) (init x) (T x))

example (x : X) (t : Nat) :
    History.atStep (step x) (init x) (t+1) =
      step x (History.atStep (step x) (init x) t) :=
  History.atStep_succ ..
end
```

* A typical input `X` is a product of natural parameters and a
  `List Nat`. Use `Rectangle.matrix m n data` for a matrix with
  `m` rows and `n` columns. For positive dimensions, storing the
  predecessor and taking `n := parameter + 1` avoids empty cases.
  Use `abbrev` for dimensions or give each index an explicit
  type `Fin (n x)`. For extrema, give the positivity proof that exact
  dimension, for example `(show 0 < n x from Nat.succ_pos _)`.
* Let `S x` be a product of natural scalars and functions
  `Fin (n x) → Nat` of possibly different dimensions. Define the
  initial functions by constants or `Coordinates.vector n data`.
  Replace a whole function by a lambda
  or change one entry with `Function.update v j a`.
* A matrix state or result can be a function
  `Fin (m x) → Fin (n x) → Nat`, or the same with `Int` entries.
  Write `fun i j => ...` to replace it. Each entry can read the old
  matrix. For example, `fun i j => a j i` transposes a rectangular
  matrix when the output dimensions are swapped. A full update
  takes one traversal of the rows and their entries, plus the cost of
  computing the entries. Both dimensions can be zero.
  See [checked examples](../Bench/MatrixViews.lean).
* Use ordinary arithmetic, `∑ i : Fin n, ...`, `pair`, `total`,
  `mulVec`, `IndexFold.argmin`, `IndexFold.argmax`, `Grid.bounded`,
  and coordinate reads in the update. Bind a shared value with
  `let`. Independent field replacements can occur in the same step.
* For a trajectory `def path (x : X) := History.atStep (step x) (init x)`,
  use `have h : path x (t+1) = step x (path x t) := History.atStep_succ ..`.
  Prove a coordinate recurrence with `rw [h]` and `rfl`. Keep
  vector results as functions. If you specifically want to state a
  theorem about lists, `Coordinates.materialize` gives the list. Scalar
  observations can also use reductions over the final state.
  A named projection such as `def values (x : X) := (path x (T x)).2`
  can feed both a list output and a numerical observation.

For an implementation theorem the step, initialization, number of
iterations and observation must be defined. See [time and result](#time-and-result)
for the command. The target can include quantified comparisons in
an ordered field even when the data and all updates are natural.

### A local rule instead of a time-indexed proof

`History.watch next init field t` is `field (History.atStep next init t)`.
When a transition law holds for **every** state, prove it once for an
arbitrary `s`. You can often supply `fun _ _ => rfl` for a coordinate
update. For example, if `pick : S → I` and `c : S → I → Nat`,

```lean
section
variable {S I : Type} [DecidableEq I]
    (next : S → S) (init : S) (pick : S → I) (c : S → I → Nat)

example (T : Nat) (zero : ∀ i, c init i = 0)
    (add : ∀ s i, c (next s) i = c s i + if pick s = i then 1 else 0) :
    c (History.atStep next init T) = Visits.count (History.watch next init pick) T :=
  Visits.watch_count next init pick c T zero add
end
```

`History.watch_succ` exposes one step.
`History.watch_eq next init field rhs localEq t` uses
`localEq : ∀ s, field (next s) = rhs s` to rewrite the next observation
as `History.watch next init rhs t`. The initial state and the transition
are exactly those used in the source definition.

## Stop when a condition holds

Use `History.runWhile more next init T` if updates should stop
when the guard becomes false. Write an ordinary decidable predicate
and a total function `next`. Over a horizon of T iterations the state
stays fixed after the first false guard. The proof can count just
the actual updates. A typical argument is

```lean
section
variable {S : Type} (more : S → Prop) [DecidablePred more]
    (next : S → S) (init : S) (T : Nat)

example (P : Nat → S → Prop)
    (start : P 0 init)
    (step : ∀ k < T, ∀ s, P k s → more s → P (k+1) (next s))
    (finish : ∀ s, P T s → ¬ more s) :
    let z := History.runWhile more next init T
    ¬ more z ∧ ∃ k ≤ T, P k z :=
  History.runWhile_deadline more next init T P start step finish
end
```

Here P can include a decreasing potential or an error estimate.
If an independent argument bounds every path of
`Dynamics.whileDo more next` by T, pass it to
`History.runWhile_budget more next init T`. It gives a path to the
actual result and the false guard. Charge for all T iterations in
the fixed-horizon version, including the test in each iteration.

### Several phases

When an invariant `P` has a natural-valued rank, use
`History.runWhile_rank more next init T P rank start cap progress`.
It gives both `P` of the final state and the false guard. Show
`cap : rank init ≤ T` and, whenever the guard is true and `P s` holds,
prove `P (next s) ∧ rank (next s) < rank s`.

An outer `List.foldl` often has a much simpler mathematical
interpretation than its implementation. Use
`History.fold_relate` to lift a one-step simulation through an entire
list. Its premises are the local simulation, the relation on initial
states and a promise on all input elements. Use
[`History.fold_rank`](PhaseHistory.lean) when each step of the
simulation itself runs a loop. The phase invariant and rank can refer
to **both entry states**. Neither has to be carried in the program.
A decreasing rank proves termination. Count total work separately
when different steps have different costs.

## Using lists and finite views

Keep a table in the program and use a function on a finite type in
the proof. Pick the dimensions from the input and keep them fixed.
There is no need to give a second implementation on finite types.

| In the program | In the proof |
| --- | --- |
| `Coordinates.read xs i.val` | `Coordinates.vector n xs i` for `i : Fin n` |
| `Rectangle.read n data i.val j.val` | `Rectangle.matrix m n data i j` for `i : Fin m`, `j : Fin n` |
| `IndexFold.sum n f` | `∑ j : Fin n, f j.val` by `IndexFold.sum_fin` |
| `IndexFold.least n f` | `(IndexFold.minimumIndex f hn).val` for `hn : 0 < n` |
| `IndexFold.greatest n f` | `(IndexFold.maximumIndex f hn).val` |

The first two rows are definitional equalities. Use `rfl`, `change`,
or `simp only [Coordinates.read_val, Rectangle.read_val]`.
The matrix is a flat list in row order. An absent entry reads as
the default value. Extrema on an empty range return index zero.

When a formula in the proof is simpler than the expression in
the program, prove their agreement once.

```lean
open Engine

example {n : Nat} (hn : 0 < n) (f : Nat → Nat) (g : Fin n → Nat)
    (agree : ∀ j : Fin n, f j.val = g j) :
    IndexFold.sum n f = ∑ j, g j ∧
    ∀ j, g (IndexFold.minimumIndex f hn) ≤ g j :=
  ⟨IndexFold.sum_eq agree, IndexFold.minimumIndex_le f hn agree⟩
```

The dual rule is `IndexFold.le_maximumIndex f hn agree j`. For an
index test `P`, `IndexFold.first n P` chooses the least satisfying index,
with zero as fallback. See [IndexCut](IndexCut.lean) for the two cases.

## Finite functions

You can also choose directly from a function `f : Fin n → Nat`.
Use `j := IndexFold.argmin hn f` with `hn : 0 < n`. The theorem
`IndexFold.argmin_le hn f k` proves `f j ≤ f k` for every `k`.
The dual pair is `argmax` and `le_argmax`. If `g : Nat → Nat`
agrees with `f` at every finite index, `argmin_val hn agree`
identifies the selected index exactly, including in a tie.

`Coordinates.materialize f` stores every coordinate in order.
`vector n (materialize f) = f` and `(materialize f).length = n`
are simp rules in `Coordinates`. Use `materialize_const` for a
constant function, `materialize_update` for `Function.update`,
and `materialize_add_one` for adding an indicator. Each law is an
equality and can be applied in either direction.

```lean
open Engine.Coordinates in
example {n : Nat} (hn : 0 < n) (f : Fin n → Nat) (j : Fin n) :
    vector n (materialize f) (IndexFold.argmin hn f) ≤ f j := by
  rw [vector_materialize]
  exact IndexFold.argmin_le hn f j
```

## One update

Use `List.replicate n a` or `Coordinates.tabulate n f` to initialize.
`Coordinates.replace xs f` constructs the next vector at the same
length, with entries allowed to read the whole old state.
Use `xs.set i b` for one coordinate, or `Coordinates.increment xs i`.
All three preserve length by `simp`.

With `h : xs.length = n` and `i j : Fin n`, the rules in the
`Coordinates` namespace are

* `vector_replicate n a i` and `vector_tabulate n f i`
* `vector_replace h f i` giving `f i.val`
* `vector_set h i j b` giving `if j = i then b else vector n xs j`
* `vector_increment h i j` giving `vector n xs j + if i = j then 1 else 0`.

Use `rw` to apply the chosen law before unfolding any definitions.
A reduction may be a named function used by several fields of the
same update. Preserve its value by binding it with `let`. A pair can
carry the fixed input together with the evolving state.

## All updates

Use `History.atStep step init t` in both program and proof. It is
definitionally `step^[t] init`. The zero and successor equations are
simp rules. For a fixed field use the following pattern.

```lean
example {S X : Type} (step : S → S) (init : S) (field : S → X)
    (keep : ∀ s, field (step s) = field s) (t : Nat) :
    field (History.atStep step init t) = field init :=
  History.fixed keep t
```

* `History.invariant (P := P) start move t ht` propagates
  `P : Nat → S → Prop` up to a horizon `T`. Its premises are
  `P 0 init` and `∀ t < T, ∀ s, P t s → P (t+1) (step s)`.
* `History.project commute t` transports a projection through all
  steps. `History.relate initial preserve t` transports a relation.
* `History.sum_eq` and `History.sum_le` telescope one-step equalities or
  upper bounds of the form `value (t+1) ≤ value t + fee t`.
* For `x : Nat → ι` and `c : Nat → ι → Nat` initially zero, assume
  `∀ t < T, ∀ j, c (t+1) j = c t j + if x t = j then 1 else 0`.
  Then `Visits.history_count x c T zero move j` rewrites the last
  value to `Visits.count x T j`. The counts sum to `T` by
  `Visits.total_count x T`. For any `f : ι → R`,
  `Visits.history_sum x c T zero move f` gives
  `∑ j, (c T j : R) * f j = ∑ t ∈ Finset.range T, f (x t)`.

For finite functions, `Visits.history_pointwise x T c zero move`
proves the function equality `c T = Visits.count x T`. Use
`Visits.history_eq x T c zero move` if the update is instead written as
`c (t+1) = Function.update (c t) (x t) (c t (x t) + 1)`.
Rewrite with that equality and then apply one of the following.

| Expression | Rule | Result |
|---|---|---|
| `total (Visits.count x T)` | `Visits.total_visits` | `T` |
| `pair (Visits.count x T) f` | `Visits.pair_count` | `∑ t ∈ Finset.range T, f (x t)` |
| `pair f (Visits.count x T)` | `Visits.count_pair` | the same sum |
| `mulVec a (Visits.count x T) i` | `Visits.mulVec_count` | `∑ t ∈ Finset.range T, a i (x t)` |

Here `total`, `pair` and `mulVec` are from `Engine.FinitePairing`.
State the type of `x t` explicitly when it depends on an input.
This keeps expressions with the same dimension syntactically aligned
when using `rw`.

## Prefix extrema and finite covers

`Visits.positive_iff x T j` rewrites `0 < Visits.count x T j` to
`∃ i < T, x i = j`. It connects a histogram with the ordered
observations that produced it.

### State an update once

Use `History.Running op v sample` to say that a time series satisfies
`v (t+1) = op (v t) (sample t)` for every t. The following example
works for any choice of state, step and coordinate. It keeps both
time series visible to Lean even when time occurs inside a larger
expression.

```lean
section
variable {S I : Type} (next : S → S) (init : S)
    (value sample : S → I → Nat)
    (update : ∀ s i, value (next s) i = min (value s i) (sample s i))

include update in
example (i : I) :
    History.Running min
      (fun t => value (History.atStep next init t) i)
      (fun t => sample (History.atStep next init t) i) :=
  History.Running.observe next init min
    (fun s => value s i) (fun s => sample s i) (fun s => update s i)
end
```

When the update follows by definition, use `(fun _ => rfl)` as the
last argument. Alternatively, a proof `step : ∀ t, ...` of the
recurrence gives `have h : History.Running min v sample := ⟨step⟩`.
Make `v` and `sample` explicit with `fun t => ...` when selecting
one coordinate. Once you have `h`, use the following directly.

```lean
section
variable {α : Type} [LinearOrder α] {v sample : Nat → α}
    (h : History.Running min v sample) {i T : Nat}
include h

example (hi : i ≤ T) : v T ≤ v i := h.antitone hi
example (hi : i < T) : v T ≤ sample i := h.le_sample hi
example (ht : 0 < T) (base : sample 0 ≤ v 0) :
    ∃ i < T, v T = sample i := h.min_attained ht base
end
```

For `max` the dual methods are `h.monotone`, `h.sample_le` and
`h.max_attained`. For addition `h.sum_eq T` gives the initial
value plus the sum of the first T samples. For any operation use
`h.next t`, `h.invariant` and `h.map` for unfolding, induction and
changing the observation.

`Collision.repeated xs belongs cover` applies the pigeonhole principle
to a sequence and any cover by a finite index type. If
`d : A → A → Nat` is symmetric and satisfies
`∀ a b c, d a c ≤ d a b + d b c`, and `centers : Fin m → A` satisfy
`cover : ∀ x, ∃ k, d x (centers k) ≤ r`, then
`Collision.closePair d symm triangle xs centers cover` yields
`∃ i j, i < j ∧ j ≤ m ∧ d (xs i) (xs j) ≤ r + r` for any
`xs : Nat → A`. Repeated entries and overlapping sets are allowed.

For progress estimates, [discrete decay](DECAY.md) gives logarithmic
stopping times, deductions along a sequence of choices and comparison
with fractional vectors.

## Potentials on an incidence relation

Use `g : Incidence V E`, with fields `src dst : E → V`, and
amounts `x : E → R`. Work with any additive commutative group
for balances, including `Int` for differences of natural quantities.
`g.net x i` is the outgoing amount less the incoming amount.
`Incidence.transfer u v q` puts q at u and its opposite at v.

* `g.net_update x e q i` gives the old balance plus the transfer
  of `q - x e` between the endpoints. Compose updates with
  `transfer_add`, `transfer_reverse`, `transfer_trans` and `net_add`.
* `g.sum_net x S` cancels all contributions internal to a finite set S.
  For arbitrary potentials `p : V → R`, `g.pairing x p` pushes the
  pairing through to the edges with coefficient `g.price p e`.
* For a linearly ordered commutative ring, `g.sum_price_eq_bound_iff`
  characterizes equality in the interval bound by its local endpoint
  conditions. Binary potentials give an upper bound by
  `∑ e ∈ Finset.univ.filter (fun e => g.src e ∈ S ∧ g.dst e ∉ S), hi e`.
  If `netEq : g.net x = Incidence.transfer s t q`, `hs : s ∈ S`,
  `ht : t ∉ S`, `lo : ∀ e, 0 ≤ x e`, `up : ∀ e, x e ≤ hi e`, use
  `g.transfer_le_crossing S x hi s t q netEq hs ht lo up`.
  The same arguments to `g.transfer_eq_crossing_iff` turn equality
  into two pointwise tests. Crossing edges in the forward direction
  attain hi and those in the reverse direction attain zero.

* For movements on intervals use `a : Incidence.Direction E`, an edge
  paired with a forward flag. `slack cap x a` measures room in this
  direction. `move x a d` changes just this coordinate.
  `g.net_move cap x a d hd i` adds the transfer from `g.tail a`
  to `g.head a` when `hd : d ≤ slack cap x a`.
  `move_le`, `slack_move`, `slack_move_flip` and `slack_move_other`
  give the new bounds and available changes.
* For `hw : g.Walk u p v` use `moveWalk x p d` to move the same
  amount along a whole walk. If `(p.map Prod.fst).Nodup` and the
  amount fits each step, `moveWalk_le` preserves all bounds and
  `Walk.net_moveWalk` adds a single transfer from u to v.
  `Walk.potential_le` sums local unit inequalities. If the bound
  is tight, `Walk.potential_eq` gives equality at every step.

## Sharing a computed intermediate vector

Use `History.staged produce consume init scratch T` if one round
computes an intermediate object that many coordinates of the next
state read. Give any initial value of its type for `scratch`.
Rewrite with `History.staged_eq` to reason about the ordinary iteration
`History.atStep (fun s => consume s (produce s)) init T`.
The two passes account for one call to each function per round.

## Signed coordinates

A state or return value can combine natural fields and signed fields
`Int` or `Fin (n x) → Int`. Use ordinary integer expressions in the
proof. Addition, subtraction, negation, multiplication, comparisons,
`if`, casts from natural numbers and finite sums work directly.
For example, for a vector `v : Fin n → Int` an observation can be
`(v, ∑ i, (i.val : Int) * v i)`. This shares the computed vector.
The time estimate should include a linear scan for that observation.

When the mathematical input uses natural data, cast each coordinate
before subtracting. For example `(f i : Int) - g i` can be negative.
Casting the result of natural subtraction would lose the sign.
The signed output guarantee includes exact dimensions and recovery of
the original mathematical value. For a branch on a signed value it
suffices to use `if v i < 0 then ... else ...`. No integer division
or exact fractional arithmetic is assumed by this interface.

## Time and result

Define both the mathematical output and the expression bounding
its work. The name following `within` must refer to a declared
function. For example, for one pass through n entries per step,

```lean
section
variable {X : Type}

def time (T n : X → Nat) (x : X) : Nat := (T x + 1) * (n x + 1)
end
```

In a submission with fixed dimension functions and iteration count,
write `def time (x : Input) : Nat := ...` next to `def result`.
If the proof assumes a promise, put it in the **theorem parameters**.
Leave it out of `goal` itself. An ordinary output type can depend on
the input, as in this signature with a vector and a scalar.

```lean
section
variable {X : Type} (n : X → Nat) (valid : X → Prop)
  (goal : ∀ x, (Fin (n x) → Nat) × Nat → Prop)
  (result : ∀ x, (Fin (n x) → Nat) × Nat)
  (proof : ∀ x, valid x → goal x (result x))

example (x : X) (hx : valid x) : goal x (result x) := proof x hx
end
```

Use `theorem ok (x : Input) (hx : valid x) : goal x (result x)`
or omit `hx` for unconditional claims. If a proof uses `positivity`,
first unpack a conjunction of numerical promises with `obtain` so each
positive quantity is available in its own hypothesis. Open the concrete result once
with `dsimp only [goal, result]` before splitting a conjunction.
For `change P c ∧ _` the underscore keeps the old projection in all
remaining clauses, which can block `rw` later. To avoid that, give
the whole claim about the local values or unpack the result first. A goal can quantify
over all competitors. Finish with
`build_all verified within time for result from ok`.
The derived relation `Domain.reports` guarantees that each output
vector is reported by a list of **exactly** its dimension and that
your theorem holds on the coordinate functions recovered from those
lists. The same guarantee for rectangular results uses the product
of the two dimensions. No list conversions are required in the proof. Products nest
freely. To choose a different encoding, give `view : ∀ x, Domain (Y x) B`
and write `for result using view from ok`.
The time estimate must cover every input to the total function.
The proof and the program need no assumptions about representation.

Allow linear work for initialization and replacement, one visit
per reduction index plus the cost of the body, and one per iteration
plus the cost of the update. An operation such as a reduction used
by all entries and independent of their index can be computed once.
For example, traversing a range of `n` items with a sum over `m`
entries per item costs at most a constant times `(n+1)*(m+1)`.
Use [the estimates guide](ESTIMATES.md) for the mathematical bounds.

## Work over a changing sparse set

Use `seek stop start test` for the first accepted position beginning at
start. The result is stop if none is left, with `start ≤ stop`.
A start beyond stop stays unchanged. Give `test : Nat → Prop` and
a decision procedure. The compiler checks the predicate as a basic
operation and accounts for one visit per passed position plus fixed
overhead. For a time estimate use `seek stop start test - start + 1`.

* `seek.start_le stop start test` gives the lower bound and
  `seek.le_stop h test` gives the upper bound under `h : start ≤ stop`.
  Use `seek.found lt` when the result is below stop. A witness j with
  `lo : start ≤ j` and `ok : test j` gives `seek.le_of_hit lo ok`.
* `seek.optimal key sorted lo hi ok` proves that the found position
  passes and has a key at least as large as that of any accepted j.
  Here `hi : j < stop` and `sorted : AntitoneOn key (Set.Ico start stop)`.
* When the new predicate implies the previous one inside the range,
  `seek.reuse h shrinks` replaces a fresh search by one starting at
  the previous position. No monotonicity in the index is needed.
* `seek.balance` expresses the exact loss of remaining length.
  `seek.total_advance` telescopes the entire history and
  `seek.total_with_refills` allows arbitrary charged resets.

For batches changing sums, the optional `Engine.WithEstimates`
surface adds `Sparse.Family I J A G`. Give the contribution of coordinate
i to observation j as a function of its value, a duplicate-free list
`neighbors i`, and a proof that unlisted contributions vanish.
The observations can take values in any additive commutative group.
`f.observe_update x i v` relates one local edit to recomputation.
`f.batch_init_correct x edits` gives all final observations on an
arbitrary stream. `f.batch_work s edits` counts coordinate writes plus
the sum of affected list lengths. This count excludes initialization and
does not assign a cost to an arbitrary contribution function.

### Accumulating a stream of signed changes

The optional `Engine.WithEstimates` import also exposes
`Engine.Sparse.Updates`. Use `maintains f x es len init` for a
finite family of integer observations. This gives equality with
full recomputation after every edit in es, including repeated keys.
`work_events f x es s` prices accumulation at the initial table
length plus the total affected entries plus one. The caller supplies
the changes. The cost of generating them is separate. The build in
`Applications/SignedUpdates.lean` derives the three target results
for arbitrary input tables and streams.

## Charging disjoint groups

Given a list xs and a function `uses : A → List I` with finite I,
write `used := xs.flatMap uses`. If `h : used.Nodup`, then

```lean
  exact Grouped.disjoint_charge xs uses weight price b c h localBound
```

proves `b * (xs.map weight).sum ≤ c * ∑ i, price i` from the
corresponding inequality on each member of xs and its own list of
indices. Use `Grouped.sum_update_add is price i d hn` for one change
on a duplicate-free list with proof hn, or
`Grouped.sum_update_pair_add is price i j di dj hn hij` for distinct
indices. `Grouped.total_update_pair_add price i j di dj hij` handles
the whole finite family. Use `Grouped.sum_updateMany_add` for larger
groups. A coordinate repeated in the update list is assigned once.
