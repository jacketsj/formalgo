# Pointwise proofs over finite tables

Use `import Engine.Basic` and `open Engine`. The program can be a
single function of a record or tuple. Input dimensions and coefficients
can be ordinary natural numbers. A common positive denominator lets
integers describe fractions exactly. Compare scaled quantities by
cross-multiplication. Mathematical assumptions and auxiliary functions
belong in the proposition, so they need no implementations.

## Tabulate an expression

For `m n : Nat` and `entry : Nat → Nat → α` use
`Rectangle.tabulate m n entry : List α`. A table with no rows or no
columns is empty. With an ordinary default value for α, use
`Rectangle.read n xs i j` for a coordinate in a table of width n.
A read is total. Outside the rectangle make no assumption about its
value. The two laws most pointwise arguments use are

```lean
Rectangle.length_tabulate m n entry
-- (Rectangle.tabulate m n entry).length = m * n

Rectangle.read_tabulate entry hi hj
-- Rectangle.read n (Rectangle.tabulate m n entry) i j = entry i j
-- given hi : i < m and hj : j < n
```

Both work with `simp [hi, hj]`. Entries may use named functions, the
indices, other tables and fixed-size fields of the input. Arithmetic
and comparisons take constant work per entry. A traversal in an entry
is priced separately at every visited coordinate. A one-dimensional
table uses `(List.range n).map f` with `(xs[i]?).getD default`.

For a local update use `Rectangle.write n xs i j v`.
`Rectangle.read_write_same v h` uses `h : i*n+j < xs.length`.
`Rectangle.index_lt hi hj` gives `i*n+j < m*n`.
`Rectangle.read_write_other xs v h` uses `h : i*n+j ≠ k*n+l`.

## One row per source record

Use `Rectangle.rows n xs f` for columns of width n and one row per
record of `xs : List α`, with `f : α → Nat → β`. The result is a
flat list. The relation `Rectangle.Maps n xs f out` states its exact
length and every valid entry. When `data : X → List α`, `width : X → Nat`
and `entry : X → α → Nat → Nat` are your own functions, use

```lean
def result (x : X) := Rectangle.rows (width x) (data x) (entry x)
def good (x : X) (ys : List Nat) := Rectangle.Maps (width x) (data x) (entry x) ys
def time (x : X) := (data x).length * width x + (data x).length
theorem ok (x : X) : good x (result x) := Rectangle.maps_rows _ _ _
-- build_all verified within time for result from ok
```

The model conclusions include input and output costs. A conversion
`g : γ → α` of mathematical records can stay in the proof. For any
default a, and `hi : i < xs.length`, `hj : j < n`, use

```lean
Rectangle.read_rows_map g f a hi hj
-- read n (rows n (xs.map g) f) i j = f (g ((xs[i]?).getD a)) j
```

This equality can be used with `simpa [result, ...] using ...` or
`erw [Rectangle.read_rows_map g f a hi hj]` after exposing the rows.
`h.read_map a hi hj` gives the same law for any
`h : Rectangle.Maps n (xs.map g) f out`. For an ordinary list,
`Rectangle.read_rows f hi hj` gives the entry using the default of α.

## Mathematical coordinates

Use `Rectangle.matrix m n xs : Fin m → Fin n → α` on the proof side.
In particular `(Rectangle.matrix n n xs) i j` is definitionally equal
to `Rectangle.read n xs i.val j.val`. Use it with explicit dimensions
in hypotheses such as `∀ j : Fin n, (∑ i, Rectangle.matrix n n xs i j) ≤ k`.
A bare list carries no dimension from which Lean could infer a summation
domain. The simp rules `matrix_tabulate`, `matrix_rows` and
`matrix_rows_map` evaluate valid finite coordinates.

## A theorem on the whole result

Let `X` have the numerical fields `rows`, `cols` and any data used by
the computation. Use `structure X where` or a tuple. An author can choose
the relation `good : X → List Nat → Prop` freely.

```lean
def result (x : X) := Rectangle.tabulate x.rows x.cols (entry x)
def time (x : X) := x.rows * x.cols + x.rows

theorem ok (x : X) : good x (result x) := by
  ...
-- build_all verified within time for result from ok
```

The parameter to `ok` is just x. Put any hypotheses and quantified
auxiliary data inside `good`. Use `intro` for them after unfolding it.
The last line requests the complete theorem in a separately checked
module. It includes reading the input. The displayed time is for
constant-cost entries. With a more expensive inner computation give a
bound covering its work, or omit `within time` for the sum of charges.

## Finite sums

Use `∑ i ∈ Finset.range n, f i`. For `hi : i ∈ Finset.range n`,
`Finset.mem_range.mp hi` proves `i < n`. Use `Finset.card_range n`
and `show (Finset.range n).Nonempty from ⟨0, Finset.mem_range.mpr hn⟩` for `hn : 0 < n`. For a decidable
predicate p, `Finset.mem_filter.mp h` supplies both membership and p.

For `s t : Finset ι`, `f : ι → Nat` and `q k : Nat`, use the
following comparison rules from `Engine.FiniteSum`.

* `exists_large hs h` takes `hs : s.Nonempty` and
  `h : q ≤ ∑ i ∈ s, f i`, giving `∃ i ∈ s, q ≤ s.card * f i`.
  `exists_small` reverses both inequalities.
* `charge (f := f) (k := k) (q := q) sub lower` takes `sub : t ⊆ s`
  and `lower : ∀ i ∈ t, q ≤ k * f i`. It gives
  `t.card * q ≤ k * ∑ i ∈ s, f i`.
* `charge_filter (s := s) (p := p) (f := f) (q := q) (k := k) lower`
  takes `lower : ∀ i ∈ s, p i → q ≤ k * f i`. It gives the same
  bound for `t = s.filter p`. For a divided bound on t.card use
  `count_hits` with the same named parameters and proofs `0 < q`
  and `lower`.

Use `Nat.mul_le_mul_left a h` for multiplication on the left by a
nonnegative factor. Use `Nat.le_of_mul_le_mul_right h positive` to cancel
a positive factor on the right. `omega` handles linear inequalities
after multiplication or cancellation.
