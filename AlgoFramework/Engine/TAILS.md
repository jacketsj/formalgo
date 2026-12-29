# Confidence from independent finite draws

Use `import Engine.BasicChance`. A law `d : Law Ω` has rational mass,
`d.event P` is the probability of one draw satisfying P, and
`d.probability n Q` is the probability of Q on a list of n independent draws.
`d.Likely n e Q` says the failure probability is at most e. The success
bound is `h.probability`. For `e < 1`, use `h.exists_of_lt_one small` to
obtain a list of length n satisfying Q.

## Use a rate and combine guarantees

For decidable P, `hits P xs` counts the draws satisfying P with multiplicity.

* `d.likely_hit P l h` takes `h : 1 ≤ (m : ℚ) * d.event P`. In `m*l`
  draws it gives `0 < hits P xs` with error at most `1/2^l`.
* `d.likely_few P l h` takes `h : (n : ℚ) * d.event P ≤ (k : ℚ)`.
  In n draws it gives `hits P xs < 2*k+l` with the same error.
* `Likely.allFin` adds the errors across an indexed family. For a
  finset and nonuniform errors use `Likely.all s h`.
* `h.both g` adds the errors of two properties on the **same** list.
  `h.mono` lets you use the list length and the property to prove a new
  property. `h.weaken` enlarges the error bound.

```lean
import Engine.BasicChance
open Engine.Independent Engine.Independent.Law
open scoped BigOperators

variable {Ω : Type} [Fintype Ω] (d : Law Ω) {m n k : Nat}

example (P : Fin m → Ω → Prop) [∀ i, DecidablePred (P i)]
    (h : ∀ i, 1 ≤ (n : ℚ) * d.event (P i)) (l : Nat) :
    d.Likely (n*l) (m * (1/2^l)) (fun xs => ∀ i, 0 < hits (P i) xs) := by
  exact Likely.allFin (fun i => d.likely_hit (P i) l (h i))

example {e f : ℚ} {P Q R : List Ω → Prop}
    (p : d.Likely n e P) (q : d.Likely n f Q)
    (step : ∀ xs, xs.length = n → P xs → Q xs → R xs) :
    1 - (e + f) ≤ d.probability n R :=
  ((p.both q).mono (fun xs size h => step xs size h.1 h.2)).probability
```

## Uniform intervals

For `[NeZero n] [NeZero D]`, use the product law on `Fin n × Fin D`.
When the second coordinate is compared with a threshold depending on
the first, the frequency is a finite sum. With `h : ∀ i, f i ≤ D`,
`le_uniform_interval_rate f h b` supplies the rate hypothesis of
`likely_hit` for `m = n` given `b : D ≤ ∑ i, f i`. The other direction
works as follows.

```lean
example {D : Nat} [NeZero n] [NeZero D]
    (f : Fin n → Nat) (h : ∀ i, f i ≤ D) (u : (∑ i, f i) ≤ k * D) (l : Nat) :
    let draws := (uniform (Fin n)).product (uniform (Fin D))
    draws.Likely (n*l) (1 / 2^l)
      (fun xs => hits (fun z => z.2.val < f z.1) xs < 2*(k*l)+l) := by
  intro draws
  exact draws.likely_few _ l (uniform_interval_rate_le f h u l)
```

Use `Law.uniform_product_interval` for the exact probability.
`d.event_mono` compares the rates of two events by inclusion.

## Relate a mathematical list to data

Give the algorithm ordinary inputs such as a `List (Nat × Nat)`.
Use total access `(xs[i]?).getD a`, where a is a default.
For a mathematical draw list `xs : List Ω` and a conversion `g : Ω → β`,
use `xs.map g` as the input. The following identity holds even outside
the list.

```lean
example {Ω β : Type} (xs : List Ω) (g : Ω → β) (a : Ω) (i : Nat) :
    ((xs.map g)[i]?).getD (g a) = g ((xs[i]?).getD a) := by
  rw [List.getElem?_map, Option.getD_map]
```

For a draw of two finite indices use `fun z => (z.1.val, z.2.val)`.
With `a := (0,0)`, the converted default is also `(0,0)`.
`List.length_map` simplifies the length. For arbitrary defaults and
`hi : i < xs.length`, use `simp [List.getElem?_eq_getElem hi]` after
expanding `List.getElem?_map`.

* `(hits_pos_iff P xs a).mp hp` gives
  `∃ i < xs.length, P ((xs[i]?).getD a)`.
* `hits_eq_card_of_iff P (xs := xs) (Q := Q) a agree` gives
  `hits P xs = ((Finset.range xs.length).filter Q).card` for
  `agree : ∀ i < xs.length, Q i ↔ P ((xs[i]?).getD a)`.
  Q may describe the output of the algorithm at position i.

Keep the pointwise specification of the entire output under arbitrary
input in `theorem ok`, as in the table or sequence guide. Prove the
distributional theorem on the same function applied to the converted
draws. Equivalently give the distributional theorem for *every* output
satisfying the pointwise specification. State precisely the law on the
tape. Reading supplied draws does not generate them.

## Multiple choices on the same tape

A family of observers can accept different subsets of a decisive event
B. Suppose a favorable draw G is accepted by all observers of interest.
Give a guarantee about the first B draw which is also in G. With
`sub : ∀ x, G x → B x` and rates `hq : q ≤ (n : ℚ) * d.event G` and
`hb : (n : ℚ) * d.event B ≤ 1`, prove `q / 2 ≤ d.probability n P` by

```lean
  refine d.first_witness n G B sub ?_ q hq hb
  intro xs length x good first
  -- good : G x, first : FirstHit B x xs
```

Use `first.mem`, `first.accepted` and the following rule separately
for each observer. No independence between observers is required.

```lean
first.read encode fallback test value accept subset
-- FirstValue.choose fallback (xs.map encode) test value = value (encode x)
```

Here `accept : test (encode x)` follows from `good` and
`subset : ∀ a, test (encode a) → B a`. For a direct, unencoded tape,
use `(first.restrict accept subset).choose fallback value`.
The conclusion P can inspect any number of results on that tape.

## The first decisive draw

For `G B : Ω → Prop` with `sub : ∀ x, G x → B x`, think of B as a
decisive event and G as the favorable part. The predicate
`P : List Ω → Prop` describes the desired final result. Use

```lean
d.probability_first_ge n G B P sub win skip q hq hb
-- q / 2 ≤ d.probability n P
```

Supply the local rules `win : ∀ x xs, G x → P (x :: xs)` and
`skip : ∀ x xs, ¬ B x → P xs → P (x :: xs)`. The rates are
`hq : q ≤ (n : ℚ) * d.event G` and `hb : (n : ℚ) * d.event B ≤ 1`.
In particular `uniform_interval_rate f h` rewrites n times an interval
probability as `(∑ i, (f i : ℚ)) / D`.

If a favorable draw also requires all the other draws to avoid B, use
`d.probability_unique_ge` with the same arguments. Its win rule is
`∀ x xs, G x → (∀ y ∈ xs, ¬ B y) → P (x :: xs)` and the resulting
lower bound is `q / 4`. Both rules allow arbitrary dependence of P on
the whole list. Use `d.probability_mono n` to transfer a lower bound
to another event by an implication on lists of length n.

## Threshold estimates without rational arithmetic

Use `Law.pairs n D` for uniform pairs with positive ranges.
For `f : Fin n → Nat`, the predicate `below f z` means
`z.2.val < f z.1`. Given `h : ∀ i, f i ≤ D`, use the following rules.

* `interval_hit f h k l mass` gives a positive hit count in
  `k*n*l` draws except with probability at most `1/2^l`,
  if `mass : D ≤ k * ∑ i, f i`.
* `interval_few f h k l b mass` gives fewer than `2*(b*l)+l` hits
  with the same error and tape length when
  `mass : k * (∑ i, f i) ≤ b*D`.
* `interval_first f g hg sub a b hb enough limited win` gives the
  lower bound `(a : ℚ) / b / 2` in n draws. Supply `hg : ∀ i, g i ≤ D`,
  `sub : ∀ i, f i ≤ g i`, `hb : 0 < b`, `enough : a*D ≤ b*∑ i, f i`,
  `limited : (∑ i, g i) ≤ D`. For win, introduce xs, its length, a
  draw x below f, and `FirstHit (below g) x xs`.

To obtain a probability goal from combined estimates write
`refine h.conclude ?_ ?_`. Prove the numerical comparison of
success bounds, then the implication about the actual tape and its
output. The goal supplies the target property.

## Adaptive draws up to a stopping rule

With `Engine.WithStochasticEstimates`, open `Engine.Stochastic` and
`Engine.Independent`. A `Process Ω S` uses the next independent symbol
in a state-dependent way. Its transition is the identity after stopping,
so the horizon can be any fixed upper bound on the number of draws.

To compare two cumulative quantities `x y : S → ℝ`, prove
`c : Process.Comparison p d inv x y`. Supply four local facts at live
states satisfying `inv`.

* Every next state satisfies `inv`.
* Each increase of `x` is in `[0,1]`.
* Each increase of `y` is in `[0,1]`.
* The conditional mean increase of `x` is at most that of `y`.

The increases may depend on the same random symbol. Given
`hδ : 0 ≤ δ`, `h1 : δ ≤ 1` and `hs : inv s`, apply
`c.tail hδ h1 a n hs`. With `z = p.run tape s`, it bounds the
probability of

    y z − y s + a ≤ (1 − δ) (x z − x s)

by `Real.exp (-(δ / 2 * a))`. To combine guarantees directly,
use `c.likely hδ h1 a he n hs`, where `he` bounds that exponential by
the rational failure allowance. For a different nonnegative potential
use `p.tail_of_drift` with a one-step expectation inequality.

To change the implementation, relate the states by `R`. For each
related pair, prove the probability that the two next states cease to
be related under a common draw is at most `e`. Apply
`p.likely_simulation q d R e he local_step n s t h` for error
`n * e`. Apply `p.likely_transport q d R e he local_step n s t h P Q f transfer hp`
to transfer the success property from `P` to `Q` with total failure
allowance `f + n * e`. Here `h : R s t`, `he : 0 ≤ e`, and
`transfer` proves `∀ s t, R s t → P s → Q t`.

### Composing draws and rounding thresholds

Write `d.bind k` to draw from `d` and then from a distribution chosen by
the first result. For a deterministic change of value use `d.map g`.
For independent draws use `d.product e`. To toss a biased coin and choose
a distribution use `d.mix e p hp`. The identities `mean_bind`, `mean_map`,
`mean_product` and `mean_mix` work with rational and real payoffs.
For events use `event_bind` and `event_map`.

For a shared uniform draw `i : Fin D`, `threshold_disagree` computes the
exact probability that two integer thresholds differ in their decisions.
An ideal probability `q` on this grid uses `i.val < tick D q`.
If each implemented threshold `k j` satisfies `|k j / D - q j| ≤ ρ j`,
`shared_threshold_approx` bounds the chance that any decision changes by
`∑ j, (ρ j + 1 / D)`. No independence between decisions is needed.

### Sampling from weights that change during a process

In `Engine.WithStochasticEstimates`, form a law with
`Law.ofWeights w nonneg total_pos`. Apply `ofWeights_mean_of_mul_eq`
when a payoff cancels a weight. The identities `ofWeights_product`
and `ofWeights_add` factor product weights and mixtures. For a zero
total on one side use `ofWeights_add_zero_left` or
`ofWeights_add_zero_right`.

Let `p : Stochastic.Adaptive Ω S` specify `draw s` and `step s a`.
After stopping, set the step to the identity. For an ideal calculation
use `p.payoff n reward s` and `p.failure n good s`. Both unfold one
draw at a time. To apply the result to a process `q` reading a fixed
independent tape, use `p.transfer q d R e he local_step n s t h P Q f preserve hp`.
At each related pair of states, give one joint law with the requested
two marginals and prove that the next states fail the relation with
probability at most `e`. The draw types can differ. The theorem changes
the error allowance from `f` to `f + n * e`.

Use `h.and k` and `Adaptive.Likely.all` to add failure allowances.
Use `h.weaken` to derive the final property from the simultaneous
bounds. Theorems `p.failure_of_drift` and `Adaptive.Comparison.tail`
use the current law at each state. When proving stability or bounding
an increment, only outcomes with positive mass need to be considered.
An adaptive law is a way to analyze the process. The independent draw
implementation and its cost are still required.

## Weighted sampling and finite accuracy

In `Engine.WithStochasticEstimates`, open `Engine.Library.MassTree.Tree`.
If each weight is a positive common unit times a natural count, select
ticket `i` at position `unit * i`. `card_fin_ticket_fiber` gives the exact
number of tickets landing at each leaf, including leaves with count zero.
`uniformTicketLaw_map_select` transports the uniform law on the tickets to
the weighted law. `ticket_mean_eq_descendMean` gives the expected payoff.
These probability statements require positive total weight.

For inexact weights use `Engine.Factor.recurrence` for per-step
multiplicative errors, `recurrence_budget` for a prescribed error budget,
and `abs_sub_div_sum_le_budget` when normalizing a finite vector.
