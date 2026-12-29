# Sequence transformations

Write `import Engine.Basic` and `open Engine`. Use ordinary Lean definitions
and mathematical postconditions. For each exported `def f (xs : List A) := ...`,
write `theorem ok (xs : List A) : ... (f xs) ... := ...`, a named estimate
`def work (xs : List A) : Nat := ...`, and a separate request on its own line

```lean
-- build_all result within work for f from ok
```

Use distinct names for each result. Keep the literal application `f xs` in
the theorem. It can occur more than once. All three time theorems follow
from the chosen operations. No representation, array or cost proof is
needed for the forms below.

## Choose an order

* `xs.foldl step seed` sees a prefix with `step : S → A → S`.
* `xs.foldr step seed` sees a suffix with `step : A → S → S`.
  Both take linear work for a constant size update. The accumulator can
  be a growing list. Use `match s with | [] => ... | p :: rest => ...`,
  products with `p.1` and `p.2`, `if`, `::`, and `s ++ [a]` to edit one end.
* `xs.flatMap (fun a => List.replicate (n a) (g a))` and
  `xs.flatMap (fun a => (List.range (n a)).map (g a))` take work
  `xs.length + (xs.map n).sum` for constant size expressions.
  As usual `List.flatMap_cons` gives the first block appended to the
  remaining blocks. `List.replicate_succ` exposes one item, and
  `List.length_replicate` gives the block size. A mathematical specification
  can also use list recursion, `++`, `List.map` and `List.flatten`.

## Give the update law

`RightFold.invariant step I seed init move xs` proves
`I xs (xs.foldr step seed)` from

```lean
init : I [] seed
move : ∀ a suffix s, I suffix s → I (a :: suffix) (step a s)
```

For two simultaneous claims you can instead use
`RightFold.realizes step seed view inv spec init move xs`.
The conclusion is `inv xs (xs.foldr step seed) ∧ view (xs.foldr step seed) = spec xs`.
The hypotheses are

```lean
init : inv [] seed ∧ view seed = spec []
move : ∀ a suffix s, inv suffix s → view s = spec suffix →
  inv (a :: suffix) (step a s) ∧ view (step a s) = spec (a :: suffix)
```

Often the view law is independent of the invariant. Prove a separate
one-step equality by cases on the accumulator and `by_cases` on the guard.
Rewrite with that equality before simplifying the view of the old state.
For goals about projections under a predicate, `simp` reduces fields
before doing arithmetic. `decide` needs the whole proposition to be
closed, even when a variable appears only in an unused field.
An ordinary induction with `List.foldr_cons` works too.

## Local sequence conditions

`Linked P R xs` asserts `P` of every item and `R` of consecutive items in
order. The fields are `h.valid : ∀ a ∈ xs, P a` and
`h.chain : xs.IsChain R`. Empty and singleton conditions simplify by
`simp`. Given `h : Linked P R (b :: rest)`, these rules express common edits.

| Proof | Result |
| --- | --- |
| `h.head` | `P b` |
| `h.tail` | `Linked P R rest` |
| `h.prepend ha edge` for `ha : P a`, `edge : R a b` | `Linked P R (a :: b :: rest)` |
| `h.replace ha keep` for `ha : P a`, `keep : ∀ c, R b c → R a c` | `Linked P R (a :: rest)` |

For `h : Linked P R xs` and `k : Linked P R ys`, use `h.append k join`.
Here `join : ∀ a ∈ xs.getLast?, ∀ b ∈ ys.head?, R a b`.
