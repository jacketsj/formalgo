# Estimates on finite families

Use `import Engine.BasicAnalysis` and `open Engine`. The conclusions
below are independent of how the numbers were produced.
[Indexed algorithms](ANALYSIS.md) explains how to connect them to
computed tables and histories.

## Local laws along a trajectory

For a centered estimate it suffices to define the observations on one
state, without naming each time series. Use
`Quadratic.centered_watch next init w inc fee zero move center size rate`.
Here `w inc : S → I → Nat`, `fee : S → Nat`, and the five laws are

* `zero : ∀ i, w init i = 0`
* `move : ∀ s i, w (next s) i = w s i + inc s i - fee s`
* `center : ∀ s, fee s = Grid.roundUp (pair (w s) (inc s)) (total (w s))`
* `size : ∀ s i, inc s i ≤ B`
* `rate : Fintype.card I * B ^ 2 ≤ T`

The conclusion bounds each coordinate sum of
`History.watch next init inc` through `T` steps by the sum of
`History.watch next init fee` plus `T`. Apply it to an index `i`
to get the bound for that index. The general time-indexed form
below also accepts laws that hold only on reachable states.

## Pairing and scaling

Open `Engine.FinitePairing`. Use `total x = ∑ i, x i`,
`pair x y = ∑ i, x i * y i`, `mulVec a x i = ∑ j, a i j * x j`,
`transpose a j i = a i j`. These are definitions. The lemmas
`cast_pair`, `cast_total` and `cast_mulVec` push natural casts inside.
The following is the entire change-of-order argument with upper
and lower estimates.

```lean
open Engine.FinitePairing

example {I J R : Type} [Fintype I] [Fintype J] [CommSemiring R]
    [LinearOrder R] [IsStrictOrderedRing R]
    (a : I → J → R) (x : J → R) (w : I → R) (b c : R)
    (hx : ∀ j, 0 ≤ x j) (hw : ∀ i, 0 ≤ w i)
    (hi : ∀ i, mulVec a x i ≤ b) (lo : ∀ j, c ≤ mulVec (transpose a) w j) :
    total x * c ≤ total w * b :=
  interchange_le a x w b c hx hw hi lo
```

* `adjoint a x w` gives `pair w (mulVec a x) = pair x (mulVec (transpose a) w)`.
* `pair_le w v b hw hv` bounds the pairing by `total w * b` for
  nonnegative weights and `∀ i, v i ≤ b`. Use `le_pair` for the reverse.
* `total_le_card_mul x b h` bounds the sum by `Fintype.card I * b`.
  The reverse is `card_mul_le_total`.
* `pair_mul_right w v c` factors out multiplication of the second
  argument by a constant on the right. `total_div x b`,
  `pair_div_right w v b` and `mulVec_div a x b i` factor out division.
  `mulVec_div_le_one a x hb upper i` normalizes a uniform upper
  bound `upper : ∀ i, mulVec a x i ≤ b` given `hb : 0 < b`.

### Extremal choices

For `a : I → Fin n → Nat` and prices `w : I → Nat`,
`score a w j` abbreviates `pair w (fun i => a i j)`. The family
`score a w` works directly with `IndexFold.argmin hn` and
`IndexFold.argmax hn` for `hn : 0 < n`.

* `min_le_average a w hn x b hx upper` gives
  `(score a w (IndexFold.argmin hn (score a w)) : R) * total x ≤ (total w : R) * b`
  when `hx : ∀ j, 0 ≤ x j` and
  `upper : ∀ i, mulVec (liftMatrix R a) x i ≤ b`.
* `average_le_max` gives the reverse comparison at a maximum
  from individual lower bounds. Neither argument requires division.
* For other objectives, supply the whole function in
  `IndexFold.argmin_le hn f j`. Lean cannot recover `f` from one value.

### Summing rows against unit weights

When comparing all rows equally, use the following immediate
consequences of interchanging the two sums. Let `a : I → J → Nat`,
`c : Nat`, and `lo : ∀ j, c ≤ ∑ i, a i j`.

* `column_totals a x b c hx hi lo` gives
  `(c : R) * total x ≤ (Fintype.card I : R) * b` when
  `hx : ∀ j, 0 ≤ x j` and `hi : ∀ i, mulVec (liftMatrix R a) x i ≤ b`.
* `total_le_card a x hc hx hi lo` gives
  `total x ≤ (Fintype.card I : R)` when `hc : 0 < c` and
  the row bound is `(c : R)`. For `I = Fin m`, use
  `simpa only [Fintype.card_fin] using ...`.
* For natural `v` and `b`, `positive_upper a v hc hv hi lo` gives
  `0 < b` given `hc : 0 < c`, `hv : 0 < total v` and
  `hi : ∀ i, mulVec a v i ≤ b`.

## Relative error

For a returned normalized vector, **use its mass directly**. A proof
`mass : total c = t` may refer to a local name for the vector. Lean
can use this name in `exact` even when rewriting a projection like
`(result x).1` would fail. The following works for arbitrary finite
vectors and all ordered fields.

```lean
example {J : Type} [Fintype J] {c : J → Nat} {t k d : Nat} {v e ε y : ℚ}
    (mass : total c = t) (hd : 0 < d)
    (bound : (d : ℚ) * v ≤ (t : ℚ) * y)
    (h : y ≤ (k : ℚ) + e) (herr : e ≤ ε * (k : ℚ)) :
    v ≤ (1 + ε) * total (scaled ℚ c k d) :=
  upper_total mass hd bound herr h
```

When the local bound is just reassociation of two errors, write
`exact upper_total mass hd bound herr (by linarith)`. This infers the
error from the supplied tolerance proof before simplifying expressions.
Use `lower_total` for the corresponding lower estimate.

Reduce multiplicative guarantees to additive estimates by clearing
positive scales. This avoids working with division in inequalities.
After rewriting the total with `total_scaled`, for example, use

```lean
example {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {v t b d e y : R} (hb : 0 < b) (hd : 0 < d) (ht : 0 ≤ t)
    (scaled : d * v ≤ t * y) (localBound : y ≤ b + e) :
    v ≤ (1 + e / b) * (t * b / d) :=
  Relative.upper hb hd ht scaled localBound
```

For a single equivalence, `rw [Relative.upper_iff hb hd]` changes
the goal to `d * v ≤ t * (b + e)`. The lower forms `Relative.lower`
and `Relative.lower_iff` use `1 - e / b` and `b - e` instead.
Obtain positivity of a natural cast using
`Nat.cast_pos.mpr h` or `by exact_mod_cast h`.

### Changing units and specifying a tolerance

For `a : I → J → Nat`, a vector `x : J → R` and a positive natural
`k`, use `scale_iff a x hk b i`. It identifies the upper constraint
on row `i` of `fun i j => k * a i j` at bound `↑(k*b)` with the
original one at `↑b`. Apply `.mpr` to rescale a bound and `.mp`
to undo it. `row_scale_iff` accepts a separate scale for each row.
`mulVec_scaleRows_cast` moves that factor outside a row product.

To prove a requested relative tolerance rather than deriving one,
use `Relative.upper_of_error hd ht bound localBound error` with
`hd : 0 < d`, `ht : 0 ≤ t`, `bound : d * v ≤ t * y`,
`localBound : y ≤ b + e` and `error : e ≤ ε * b`. This proves
`v ≤ (1+ε) * (t*b/d)`. The lower form reverses the comparisons
and subtracts the error. These lemmas also work at zero tolerance.

## Rounding

For naturals, `Grid.roundUp a d` is the ceiling of `a / d`, zero
when `d = 0`. `Grid.bounded a d cap` searches indices up to `cap`,
so charge `cap + 1` for this operation plus any cost of its inputs.
Use `Grid.bounded_eq h` whenever `h : a ≤ cap * d`.

For `w v : I → Nat`, set `q := Grid.roundUp (pair w v) (total w)`.

* `Grid.weighted_le_roundUp w v` proves `pair w v ≤ q * total w`.
* `Grid.roundUp_le_max w v B h` proves `q ≤ B` when `∀ i, v i ≤ B`.
* `Grid.cast_roundUp_le w v hb hc h` proves `(q : R) * c ≤ b + c`
  when `hb : 0 ≤ b`, `hc : 0 ≤ c` and
  `h : (pair w v : R) * c ≤ (total w : R) * b`.
  Here R can be any linearly ordered commutative ring.

All three handle zero total weight. For arbitrary ratios use
`Grid.cast_roundUp_mul_le hb hc h` with `h : (a : R) * c ≤ (d : R) * b`.

## Natural data in an ordered field

The scalar result of `total`, `pair` or `mulVec` is inferred from
the entries. It can then be used directly in a larger scalar type.
For example, if `v w : Fin n → Nat`, then `(pair w v : ℚ)` and
`(total w : ℚ)` cast just the result.

`scaled R v k d i` means `(v i : R) * k / d` for natural data.
`liftMatrix R a i j` casts a natural entry. Use
`scaled_nonneg v k d i`, `total_scaled v k d` and
`mulVec_scaled a v k d i` to move the common quotient through a
sum or a row. For instance, these are the two useful directions of
comparison across types.

```lean
section
variable {I J R : Type} [Fintype I] [Fintype J]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] (a : I → J → Nat)

example (v : J → Nat) (k : Nat) {d : Nat} (hd : 0 < d)
    (upper : ∀ i, mulVec a v i ≤ d) :
    ∀ i, mulVec (liftMatrix R a) (scaled R v k d) i ≤ (k : R) :=
  mulVec_scaled_le a v k hd upper

example (x : J → R) (w : I → Nat) (b : R) (c : Nat)
    (hx : ∀ j, 0 ≤ x j) (upper : ∀ i, mulVec (liftMatrix R a) x i ≤ b)
    (lower : ∀ j, c ≤ pair w (fun i => a i j)) :
    (c : R) * total x ≤ ((total w : Nat) : R) * b :=
  interchange_cast a x w b c hx upper lower
end
```

## Quadratic potential

Write `w inc fee : Nat → I → Nat` for any histories on a finite
type. A single local estimate suffices to sum the signed changes.
Use `Quadratic.cumulative_nat (w := w) (inc := inc) (fee := fee)
(T := T) (B := B) (a := a) zero update opposed hi hf budget i`.

| Hypothesis | Meaning |
| --- | --- |
| `zero` | `∀ i, w 0 i = 0` |
| `update` | `∀ t < T, ∀ i, w (t+1) i = w t i + inc t i - fee t i` |
| `opposed` | `∀ t < T, pair (w t) (inc t) ≤ pair (w t) (fee t)` |
| `hi`, `hf` | `∀ t < T, ∀ i, inc t i ≤ B` and likewise for `fee` |
| `budget` | `T * Fintype.card I * B ^ 2 ≤ a ^ 2` |

The conclusion is `(∑ t ∈ Finset.range T, inc t i) ≤
(∑ t ∈ Finset.range T, fee t i) + a`. Use
`Quadratic.cumulative_rate` with `Fintype.card I * B ^ 2 ≤ T` to
obtain the bound with `a = T`.

For signed data and updates `max 0 (w t i + g t i)`, use
`Quadratic.cumulative_bound` with `dot (w t) (g t) ≤ 0`,
`|g t i| ≤ B` and a nonnegative allowance. The one-step form is
`Quadratic.step_bound`. The estimates work with arbitrary choices of
increments at every time.

When all coordinates pay the same rounded weighted mean, two common
obligations disappear. Use `Grid.bounded_mean w v B h` with
`h : ∀ i, v i ≤ B` to identify `Grid.bounded (pair w v) (total w) B`
with `Grid.roundUp (pair w v) (total w)`. Apply the following rule
with the actual increment and fee histories.

```lean
example {I : Type} [Fintype I] {w inc : Nat → I → Nat} {fee : Nat → Nat}
    {B T : Nat} (zero : ∀ i, w 0 i = 0)
    (move : ∀ t < T, ∀ i, w (t+1) i = w t i + inc t i - fee t)
    (center : ∀ t < T, fee t = Grid.roundUp (pair (w t) (inc t)) (total (w t)))
    (size : ∀ t < T, ∀ i, inc t i ≤ B)
    (rate : Fintype.card I * B ^ 2 ≤ T) :
    ∀ i, (∑ t ∈ Finset.range T, inc t i) ≤ (∑ t ∈ Finset.range T, fee t) + T :=
  Quadratic.centered zero move center size rate
```

## Accumulating local estimates

If `q ≤ (∑ t ∈ Finset.range T, fee t) + a`, multiply this bound
by a nonnegative scalar `c` and substitute a uniform upper bound
`b` for each scaled fee. `History.sum_scaled_le hc budget localBound`
yields `(q : R) * c ≤ (T : R) * b + (a : R) * c`. For the special
case `a = T` there is a factored form.

```lean
example {R : Type} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {q T : Nat} {b c : R} {fee : Nat → Nat} (hc : 0 ≤ c)
    (budget : q ≤ (∑ t ∈ Finset.range T, fee t) + T)
    (localBound : ∀ t < T, (fee t : R) * c ≤ b) :
    (q : R) * c ≤ (T : R) * (b + c) :=
  History.mean_scaled_le hc budget localBound
```

Use `sum_scaled_ge` for lower estimates, or `finset_scaled_le` and
`finset_scaled_ge` for an arbitrary finite index set.

## Arithmetic on grids with explicit error bounds

Open `Engine.Grid`. The estimates hold in any linearly ordered field.
For positive natural b and k, `gridValue a b` interprets the fraction a/b.
The assertion `Encloses k lo hi x` means lo/k ≤ x ≤ hi/k.
Use `ratio_encloses (R := ℚ) a b k hb hk` to enclose a/b by
`lowerNumerator a b k` and `upperNumerator a b k`. The endpoints
differ by at most one unit by `ratio_gap_le a b k hb hk`.
`gridValue_le_iff hk hd` reduces comparisons to cross multiplication.
For bounds `hx : Encloses k l u x` and `hy : Encloses d v w y` use

* `hx.rescale hk hd` to change the denominator to d.
* `hx.mul hk hd hy` for a product rounded outwards at k.
* `hx.add hy` for exact addition when d = k.
* `Encloses.pairing hd hk hw hv` for a sum of products of two
  indexed interval families. It rounds **once**, after summing.

These are arithmetic guarantees. Use the work of the chosen division
procedure when computing rounded numerators.

## Smooth extrema on finite supports

Open `Engine.SoftExtrema`. For positive `τ` the smooth maximum
`smoothMax s τ x` bounds every value on `s` from above. An upper bound
`b` on all values on a nonempty support gives the upper bound
`b + Real.log s.card / τ`. Use `le_smoothMax` and `smoothMax_le`.
The dual laws are `smoothMin_le` and `le_smoothMin`. For a changing
support use `smoothMax_mono` and `smoothMin_antitone`.

For increments `d i` in the unit interval and `0 < τ ≤ 1`,
`smoothMax_change_le` bounds the increase by
`(1 + τ) * mean s τ x d`. The increase of the smooth minimum is at
least `(1 - τ) * mean s (-τ) x d` by `smoothMin_change_ge`.
These are analytic estimates. The program can maintain different
quantities provided its proof relates them to the estimates.

## Propagating relative error

With `Engine.WithEstimates`, use `FactorBounds k x y` for two nonnegative
quantities with `1 ≤ k`, `x ≤ k*y` and `y ≤ k*x`. The type of x and y
can be any linearly ordered field. Zero is exact in either direction.
For a common k, `h.add h'` and `FactorBounds.sum s hk hterms` preserve
the factor. Chaining approximations with `h.trans h'` multiplies factors,
as do `h.mul h'` and `h.div h'`. When a ratio has an application-specific
meaning, establish denominator positivity separately.

For `h : FactorBounds k x y` and `g : FactorBounds l u v`,
`h.le_of_mul_le g test` turns `test : (k*l)*y ≤ v` into `x ≤ u`.
This lets the decision compare estimates with a margin. For positive
d and b, `FactorBounds.roundUp a d hd hb lower` gives factor `1+1/b`
between `a/d` and its grid ceiling when `b ≤ a/d`.
`FactorBounds.roundDown` needs `b+1 ≤ a/d` for the same guarantee.
These are mathematical accuracy lemmas. An implementation must still
justify how it obtains the approximations and how much work they cost.

In rational sampling proofs, use `h.bounds` to pass an existing
`Factor` estimate to these laws and `Factor.ofBounds` to return.
