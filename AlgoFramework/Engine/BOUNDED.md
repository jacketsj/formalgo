# Finite choices in a mathematical program

Use `import Engine.Basic` and `open Engine`. For a probability proof
use `Engine.BasicChance` instead. The same programs can use nested
decisions, traversals and computations over a fixed number of records.
A compounded time bound can use the product of their sizes, including
setup work when an inner traversal can be empty.

## Quantifiers

Use `Bounded.someBelow n P` and `Bounded.allBelow n P` as ordinary
conditions in an `if` expression, for a decidable `P : Nat → Prop`.
The equivalences `Bounded.someBelow_iff` and `Bounded.allBelow_iff`
give `∃ i < n, P i` and `∀ i < n, P i`. The forms
`Bounded.someBelow_fin` and `Bounded.allBelow_fin` give
`∃ i : Fin n, P i.val` and `∀ i : Fin n, P i.val`.
Use `Bounded.allBelow_fin.mp h` to read a hypothesis at any finite index
and `apply Bounded.allBelow_fin.mpr` to prove a guard. The same directions
work for all four equivalences, even for n = 0. These conditions examine
the range in linear work, plus the charges of the predicates. For example

```lean
def below (n : Nat) (P : Nat → Prop) [DecidablePred P] :=
  if Bounded.allBelow n P then 1 else 0

example (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    below n P = 1 ↔ ∀ i : Fin n, P i.val := by
  simp [below, Bounded.allBelow_fin]
```

For a complete algorithm the predicate is a concrete computation.
Supply mathematical hypotheses separately in the theorem.

## First matching entry

Use `FirstValue.choose fallback xs p value` to return `value x` for the
first entry x satisfying p, and fallback when no entry qualifies. The
fallback can also be a legitimate value. Use a lambda or an `abbrev` for
a decidable test. The input list may be empty.

* `choose_cons` rewrites the result on `x :: xs` to
  `if p x then value x else FirstValue.choose fallback xs p value`.
  It is a simp rule, as are `choose_nil` and `choose_map`.
  To use a known test outcome use `rw [FirstValue.choose_cons, if_pos h]`
  or `rw [FirstValue.choose_cons, if_neg h]`.
* `choose_spec` gives an invariant of the chosen value. Supply a
  property of the fallback and a proof for an arbitrary eligible entry.
  For a property that uses the value several times specify `Q` explicitly.
* `FirstValue.choose_cases fallback xs p value` gives the disjunction
  of equality to the fallback and existence of a matching list member
  whose value the choice equals. It needs no equations about the fold.

```lean
example (xs : List (Nat × Nat)) (m : Nat) (hm : 0 < m) :
    FirstValue.choose 0 xs (fun x => x.2 < m) Prod.snd < m := by
  exact FirstValue.choose_spec (Q := fun y => y < m) hm (fun _ _ h => h)
```

Keep fixed input and a varying sequence as separate arguments to a
function. When one theorem changes only the sequence, you can apply a
pointwise equality directly. If a local abbreviation expands to a
long expression, use `change` or `dsimp only [abbreviation]` before
rewriting. For a record field use a projection or a distinct name for
the accessor to avoid overloading standard notation.

## First nondefault value

For `xs : List α` and `f : α → β`, `FirstValue.pick z xs f` returns the
first value of f different from z, or z if there is none. Use `[DecidableEq β]`.
A natural label can be stored as `i + 1` with 0 for absence. The fold visits
all the records and pays for f only until it has found a value.

After `open Engine.FirstValue` the rules are

* `pick_nil`, `pick_cons` and `pick_map` simplify the empty list, one step,
  and a map of the input records. In particular `pick z (xs.map g) f`
  simplifies to `pick z xs (fun x => f (g x))`.
* `eq_default_iff z xs f` equates `pick z xs f = z` with
  `∀ x ∈ xs, f x = z`.
* `of_ne_default h` applied to `h : pick z xs f ≠ z` gives
  `∃ x ∈ xs, f x = pick z xs f`.
* `eq_of_unique occurs unique` proves `pick z xs f = v` given
  `occurs : ∃ x ∈ xs, f x = v` and
  `unique : ∀ x ∈ xs, f x ≠ z → f x = v`.
* `FirstValue.congr` transports a pointwise equality on list members.

## Result indexed by a finite type

Use `(List.range n).map f` for a list containing f at all positions.
With `i : Fin n`, the equality at that coordinate follows from
`simp [i.isLt]` after unfolding the name of the result.

```lean
example (n : Nat) (f : Nat → Nat) (i : Fin n) :
    ((List.range n).map f)[i.val]? = some (f i.val) := by
  simp [i.isLt]
```

If the output takes one scan of m records and up to n units of inner
work per record for each of k coordinates, a bound is
`k * (m * (n + 1) + 1)`. A one-time setup or additional pass has
its own charge. End the submission with the ordinary function theorem
and the build request described in [Tables](TABLES.md).
