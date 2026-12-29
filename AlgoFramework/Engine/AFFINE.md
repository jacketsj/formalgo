# Linear inequalities and selection

In an advanced exercise importing `Engine.WithAveraging` use
`open Engine Engine.Library`. It includes BasicAnalysis and BasicChance.
The optional procedure solves finite systems approximately in the
unit cube. Its input consists of nonnegative integer affine forms on
both sides of each comparison. A feasible vector appears only in the
proof. The output uses a common positive denominator.

## Write constraints as formulas

For a finite coordinate type J with decidable equality use
`Form.coord j : Form J`, `Form.const n`, zero, addition, natural
multiples `n • p`, and `Form.sum (fun i => ...)`. A sum visits the
whole finite index type of i. Use `Form.mask pred` for the sum of
all coordinates satisfying a decidable predicate. An ordinary
`if condition then p else 0` works. For a finite family of rows,
the type of a system side is `I → Form J`. In proofs, cases on
the row index isolate the different constraints.

`p.eval d x` multiplies the constant by d and reads the variables
from x. The abbreviation `p.value x` uses d=1 over any semiring and
`p.atScale d x` uses natural numerators. The simp lemma `Form.eval_smul`
rewrites `(n • p).eval d x` to `(n : R) * p.eval d x`. All form constructors
have simp equations for eval. This example uses a finite type with a
distinguished element and a subset given by a decidable predicate.

```lean
variable {J : Type} [Fintype J] [DecidableEq J]
example (j : J) (s : J → Prop) [DecidablePred s] (x : J → ℚ) :
    (Form.const 2 + (3 : Nat) • Form.coord j + Form.mask s).value x =
    2 + 3 * x j + ∑ a, if s a then x a else 0 := by
  simp [Form.value]
```

## Choose the best passing candidate

Given `hn : 0 < n`, `score : Fin n → Nat` and `p q : Fin n → I → Form J`
with finite I and J, use

```lean
  let a := Form.choose hn score p q B
  let y := Form.candidate (p a) (q a) B
  let T := Form.scale I B
```

Here `T = Fintype.card I * B ^ 2 + 1`. For each guess k, the procedure
computes the T-step average and accepts if every numerator on the left is
at most its right side plus T. It chooses a passing guess of maximum
score if one exists. Every entry satisfies `Form.candidate_le p q B j`.
For comparison against an arbitrary exact feasible guess k, use

```lean
  obtain ⟨better, positive, bounded, approx⟩ :=
    Form.choose_spec hn score p q B k x lo hi fits hp hq
```

Here `x : J → R` over a linearly ordered field, with
`lo : ∀ j, 0 ≤ x j`, `hi : ∀ j, x j ≤ 1`,
`fits : ∀ i, (p k i).value x ≤ (q k i).value x`,
`hp : ∀ i, (p k i).atScale 1 (fun _ => 1) ≤ B` and similarly hq.
This gives `score k ≤ score a`, `0 < T`, `∀ j, y j ≤ T` and
`approx : ∀ i, (p a i).atScale T y ≤ (q a i).atScale T y + T`.
To use a single inequality, use `have h := approx i` then
`simp [p, q, Form.atScale] at h`. For a single system without
selection use `Form.approximate p q x lo hi fits hp hq` to obtain
the final three facts. Scaling the forms by L gives error 1/L.

## Costs and concrete data

With r rows, c coordinates and coefficients already tabulated,
the optional dense procedure costs O((T+1)(r+1)(c+1)). Each round
uses two passes over the table. Checking a candidate costs another
pass. Count the cost of constructing the two tables and of each call.
A sweep examines every guess. Its score can be any natural function,
such as the complement of a bounded quantity being minimized.

`Averaging.Dense.solve` takes `(r,c,B,(a,A),(b,M))`, with lists
of constants a,b and flat row-major coefficient lists A,M. It returns
a `Fin c → Nat`. The pure guarantees are `Dense.solve_le`,
`Dense.solve_counts` and `Dense.correct` in `Engine.Library.Averaging`.
Keep high-level indices and concrete data related by an explicit
enumeration when changing the shape of tables.

## Change the enumeration

Use `Dense.pack e f p q B` where `e : Fin m ≃ I` enumerates the rows
and `f : Fin n ≃ J` enumerates the variables. The four arrays have
combined length `2*m*(n+1)` by `Dense.pack_size`. With the all-ones
bound hp on the left side, `Dense.solve_pack e f p q B hp j` says
that its j-th solution coordinate equals `Form.candidate p q B (f j)`.
This is exact, including ties. `Dense.work_pack` gives
`(m*B^2+2)*(m+1)*(n+1)` for the solve on the constructed input.
The enumeration and the construction of the data each carry their
own costs in a client.

## Bound the effect of changing coordinates

If `h : ∀ j, x j ≤ y j + e j`, `p.atScale_le_add_error d h` bounds
the loss by `∑ j, p.coeff j * e j`. For a uniform error T use
`p.atScale_le_add_uniform d T h`. For `z j := L*x j - T`, natural
subtraction clips at zero. The two lemmas
`p.atScale_clip_le L T d x` and `p.atScale_le_clip_add L T d x`
bound `p.atScale (L*d) z` between the scaled evaluation and that
evaluation minus T times the coefficient mass.

For `p = Form.mask s`, `Form.mask_atScale_le_clip_add s L T d x`
allows loss `T * Fintype.card J`. To keep only one coordinate of
a nonnegative masked sum, use `Form.le_mask_atScale s d x hj`
given `hj : s j`. To bound all of it use
`Form.mask_atScale_le_card_mul s d T x (fun j hj => ...)`.

## Materializing a finite family

With `Engine.WithAveraging`, choose a `Numbering` of each index set.
`Engine.Library.Form.Provider.tabulated I J B` uses these orders for
the input rows, columns and answer. `Provider.table_run_tabulated`
relates the table of the result to the dense solver on `packNumbered`.
Use `Provider.run_tabulated` for the pointwise result. The matrix
conversion is `Numbering.materialize_matrix_table`. The size and work
identities are `Dense.packNumbered_size` and `Dense.work_packNumbered`.

## Keep the deterministic calculation independent of the tape

Give the solver an argument containing only the public instance. Write
the random step as a separate function of the instance, the solver's
answer, and the tape. When the probability proof replaces a tape, the
threshold and its denominator are then unchanged by definition. Use a
local name for the solver's answer and reason about its specification.
Unfolding a finite iteration to compare two tape projections can exhaust
the elaborator before any probability argument is reached.
