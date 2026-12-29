# Progress on finite families

Use `import Engine.BasicAnalysis`, `open Engine` and
`open Engine.FinitePairing`. [Indexed algorithms](ANALYSIS.md)
describes the input, update, history and output. The statements here
use ordinary mathematical functions. The proof can define extra
observations that are never computed.

## A logarithmic number of blocks

Let `next : S → S`, `init : S` and `value gain : S → Nat`. Prove
progress and a comparison separately. A positive `k` is the maximum
ratio of value to gain. The gain may depend on a choice made at this
step. The rate only constrains steps with positive remaining value.

```lean
example {S : Type} (next : S → S) (init : S) (value gain : S → Nat)
    {k upper : Nat} (hk : 0 < k)
    (decrease : ∀ s, value (next s) + gain s ≤ value s)
    (rate : ∀ s, value s ≤ k * gain s)
    (beginning : value init ≤ upper) :
    value (History.atStep next init (k * (Nat.log2 upper + 1))) = 0 := by
  have h := History.Contracts.of_gain next init value gain hk decrease rate
  exact h.zero_of_le beginning le_rfl
```

For any such `h`, writing `v t := value (History.atStep next init t)`,
`h.antitone` proves `Antitone v`, `h.half t` proves
`2 * v (t + k) ≤ v t` and `h.blocks b` gives
`2 ^ b * v (k * b) ≤ v 0`. If the decrease holds only on
reachable states, use `History.Contracts.of_gain_on next init P value
gain hk start keep progress rate`. The two additional hypotheses are
`start : P init` and `keep : ∀ s, P s → P (next s)`. Both remaining
hypotheses receive `s` and `P s` before the inequalities above.

For observations already indexed by time, use
`History.Contracts.along (v := v) (g := g) hk progress rate`. Here
`progress : ∀ t, v (t+1) + g t ≤ v t` and `rate : ∀ t, v t ≤ k * g t`.

## Add up local changes

* `total_gain old new gain step` gives
  `total new + total gain ≤ total old` if
  `step : ∀ i, new i + gain i ≤ old i`.
* `total_eq_add old new gain step` handles equality with
  `step : ∀ i, old i = new i + gain i`.
* `(total_eq_zero_iff v).mp h` gives `∀ i, v i = 0` from `total v = 0`.
  `total_le_card_mul v b h` gives
  `total v ≤ Fintype.card I * b` from `h : ∀ i, v i ≤ b`.
  Use `simp [total]` for sums of constants.
* `Visits.balance choice T row v step` gives
  `v T = v 0 - pair row (Visits.count choice T)` from
  `step : ∀ t, v (t+1) = v t - row (choice t)`.
  `Visits.accrual` is the same for addition. For a matrix `a`,
  `pair (a i) c` is definitionally `mulVec a c i`. For an arbitrary
  sample sequence, use `History.Running.sub_eq` or `.sum_eq`.

## Compare weighted sums

Let `a : I → J → Nat`, `w : I → Nat`, `x : J → ℚ` and `k c : Nat`.
Write `pair w (fun i => a i j)` for a column score and
`mulVec (liftMatrix ℚ a) x i` for a rational row product.
Use `bound_total a x w k c hx mass lower upper` to prove
`total w ≤ k * c` by exchanging sums when

* `hx : ∀ j, 0 ≤ x j` and `mass : total x ≤ (k : ℚ)`
* `lower : ∀ i, 1 ≤ mulVec (liftMatrix ℚ a) x i`
* `upper : ∀ j, pair w (fun i => a i j) ≤ c`.

For a general row lower bound `b : ℚ`, use
`interchange_ge_cast a x w b c hx lower upper` to obtain
`(total w : ℚ) * b ≤ total x * (c : ℚ)`.
The reverse estimate is `interchange_cast`. Use `interchange_ge` or
`interchange_le` when all vectors and the matrix have a common scalar
type. See [estimates on finite families](ESTIMATES.md) for rounding
and approximate comparisons.
