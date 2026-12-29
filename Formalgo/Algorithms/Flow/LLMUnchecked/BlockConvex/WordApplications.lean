import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.WordSpec
import BlockFlow.Word.Program
import BlockFlow.Word.Applications.Direct
import BlockFlow.Word.Applications.Direct.DualExports
import BlockFlow.Word.Applications.High
import BlockFlow.Word.Applications.Multi
import BlockFlow.Word.Applications.Multi.KCommPair

set_option linter.all false

/-! # Public word-RAM theorems for block-convex flow and its applications

All twelve public block-convex, dual-certifying, and multicommodity flow statements proved
on the transdichotomous logarithmic-word RAM `tdWordRAM [.less, .add, .sub, .mul, .div]`.

## Reading the complexity parameters

Every theorem fixes one uniform `TDAlgorithm` per risk exponent `a : ℕ`, with:
- **Running time:** `C * PublicInput.size x * (logScale x) ^ d` steps on every trial
  (including input reading, initialization, computation, and output readout).
- **Random bits:** `bits.eval x ≤ time.eval x` independent fair bits appended to the
  encoded input; rejection occurs on at most a `1 / (PublicInput.R x : ℚ) ^ a` fraction
  of bit strings, while **every** accepted answer (`flag = 1`) is unconditionally valid
  (even on exceptional bit strings).
- **Word width:** `program.wordSize t ≤ B * logScale t.input` where
  `logScale x = Nat.clog 2 (PublicInput.R x) + 1`.
- **Accuracy parameters:** grid numbers have denominator `U ≥ 1`, relative accuracy is
  `ε = eps / U` (so `U / eps = 1 / ε` and `Nat.sqrt (U / eps) + 1 = Θ(1 / √ε)`), and
  additive accuracy is `δ = delta / U` (so `1 / δ ≤ U ≤ R`, giving `O(log(1/δ))`
  dependence through `logScale`).

## Summary of all twelve theorems

- `tCirc`: algebraic-circuit block-convex flow, `(1 + ε) · dual + δ`,
  in `Õ((n + m k² (k² + s) + K(k + s)) · D / √ε)` time
- `tLin`: separable linear edge costs above lower bounds, `(1 + ε)OPT + δ`,
  in `Õ((n + m) / √ε)` time
- `tQuad`: separable quadratic edge costs `((w_e/U)(f_e - ℓ_e))²`, `(1 + ε)OPT + δ`,
  in `Õ((n + m) / √ε)` time
- `tPow`: powers of overlapping weighted load totals `∑ (∑ w z)^p`, `(1 + ε)OPT + δ`,
  in `Õ((n + m k² (k² + r(k + log p)) + K(1 + r(k + log p))) · p / √ε)` time
- `tHigh`: high powers `∑_B F_B(f)^p`, purely relative `(1 + ε)OPT`,
  in `Õ((n + m k² (k² + s + log p) + K(s + k + log p)) · p · D / √ε)` time
- `tMinCost`: signed-cost minimum-cost flow (`shiftedCost`), `(1 + ε)OPT + δ`,
  in `Õ((n + m) / √ε)` time
- `tMinCostDual`: dual-certifying signed min-cost flow, `(1 + ε) · minCostDual + δ`,
  in `Õ((n + m) / √ε)` time
- `tSquareOverLinear`: convex perspective `z_num² / (z_den + offset/U)`, `(1 + ε)OPT + δ`,
  in `Õ((n + m k² (k² + 1) + K) / √ε)` time
- `tSquareOverLinearDual`: dual-certifying perspective flow, `(1 + ε) · sqOverLinDual + δ`,
  in `Õ((n + m k² (k² + 1) + K) / √ε)` time
- `tKCommodity`: `(1 + ε)`-approx min-congestion `k`-commodity flow (interior start),
  in `Õ(k(n + m) / ε)` time
- `tKCommodityPair`: `(1 + ε)`-approx min-congestion `(s_i, t_i)`-pair `k`-commodity flow
  (no `start_pos`, exact infeasibility detection), in `Õ(k(n + m) / ε)` time
- `tKMultiflow`: `(1 - ε)`-approx maximum `k`-multiflow (no start flow),
  in `Õ(k(n + m) / ε)` time

Note on `k`-commodity flow: `tKCommodity` assumes a strictly positive feasible starting
flow on every edge per commodity (`start_pos`, automatically met on strongly connected or
bidirectional graphs). `tKCommodityPair` removes the `start_pos` assumption completely,
working on arbitrary directed graphs (including DAGs, disconnected graphs, dead-ends, and
infeasible instances with exact infeasibility certification) in `Õ(k(n + m) / ε)` time.
`tKMultiflow` likewise requires no starting flow and allows arbitrary directed or
disconnected graphs.
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.BlockConvexFlow.Word

/-! ## Compact public statements -/

/-- **T-circ (rational-circuit block-convex flow on the word RAM):**
for every risk exponent `a : ℕ`, one fixed logarithmic-word RAM program solves every valid
rational-circuit block-convex flow instance, returning a feasible flow `f` and dual price
certificate `y` satisfying `objective f ≤ (1 + ε) * dual y + δ`
(hence `≤ (1 + ε) * OPT + δ`), in time `Õ((n + m k² (k² + s) + K(k + s)) · D / √ε)`
with `log(1/δ)` dependence. -/
theorem tCirc (a : ℕ) : TCirc a :=
  BlockFlow.Word.Program.tCirc a

/-- **T-lin:** separable linear edge costs above lower bounds, `(1 + ε)OPT + δ`,
in time `Õ((n + m) / √ε)` with `log(1/δ)` dependence on the logarithmic-word RAM. -/
theorem tLin (a : ℕ) : TLin a :=
  BlockFlow.Word.Applications.tLin a

/-- **T-quad:** separable quadratic edge costs `∑_e ((w_e / U)(f_e - ℓ_e))²` above lower
bounds, `(1 + ε)OPT + δ`, in time `Õ((n + m) / √ε)` with `log(1/δ)` dependence.
(Arbitrary non-square rational edge resistances are also covered by `tCirc`.) -/
theorem tQuad (a : ℕ) : TQuad a :=
  BlockFlow.Word.Applications.tQuad a

/-- **T-pow:** powers of overlapping weighted load totals `∑_B ∑_i (∑_j w_{B,i,j} z_{B,j})^p`,
`(1 + ε)OPT + δ`, in time
`Õ((n + m k² (k² + r(k + log p)) + K(1 + r(k + log p))) · p / √ε)` with `log(1/δ)`
dependence on the logarithmic-word RAM. -/
theorem tPow (a : ℕ) : TPow a :=
  BlockFlow.Word.Applications.tPow a

/-- **T-high (high-power relative-error block-convex flow):** purely relative `(1 + ε)OPT`
high-power block-convex flow `∑_B F_B(f)^p` (additive error `0`), given a bracket on
`OPT^(1/p)`, in time `Õ((n + m k² (k² + s + log p) + K(s + k + log p)) · p · D / √ε)`. -/
theorem tHigh (a : ℕ) : THigh a :=
  BlockFlow.Word.Applications.tHigh a

/-- **T-mincost:** signed-cost minimum-cost flow (`shiftedCost`), `(1 + ε)OPT + δ`,
in time `Õ((n + m) / √ε)` with `log(1/δ)` dependence on the logarithmic-word RAM. -/
theorem tMinCost (a : ℕ) : TMinCost a :=
  BlockFlow.Word.Applications.tMinCost a

/-- **T-mincost-dual:** dual-certifying signed-cost minimum-cost flow returning both a
feasible flow `y.flow` and vertex potentials `y.price` satisfying
`shiftedCost y.flow ≤ (1 + ε) * minCostDual x y.price + δ`, in time `Õ((n + m) / √ε)`
with `log(1/δ)` dependence on the logarithmic-word RAM. -/
theorem tMinCostDual (a : ℕ) :
    SolvesNearLinear MinCostInput MinCostInput.acceptsDual a :=
  BlockFlow.Word.Applications.Direct.tMinCostDual a

/-- **T-sq-over-lin:** convex perspective `∑_B z_{num(B)}² / (z_{den(B)} + offset_B / U)`
(directed spectral cuts), `(1 + ε)OPT + δ`, in time `Õ((n + m k² (k² + 1) + K) / √ε)`
with `log(1/δ)` dependence on the logarithmic-word RAM. -/
theorem tSquareOverLinear (a : ℕ) : TSquareOverLinear a :=
  BlockFlow.Word.Applications.tSquareOverLinear a

/-- **T-sq-over-lin-dual:** dual-certifying convex perspective flow returning both a
feasible flow `y.flow` and vertex potentials `y.price` satisfying
`energy y.flow ≤ (1 + ε) * sqOverLinDual x y.price + δ`, in time
`Õ((n + m k² (k² + 1) + K) / √ε)` with `log(1/δ)` dependence on the word RAM. -/
theorem tSquareOverLinearDual (a : ℕ) :
    SolvesNearLinear SqOverLinInput SqOverLinInput.acceptsDual a :=
  BlockFlow.Word.Applications.Direct.tSquareOverLinearDual a

/-- **T-k-commodity:** `(1 + ε)`-approximate minimum-congestion `k`-commodity flow on networks
with a strictly positive feasible starting flow, in time `Õ(k(n + m) / ε)`. -/
theorem tKCommodity (a : ℕ) : TKCommodity a :=
  BlockFlow.Word.Applications.tKCommodity a

/-- **T-k-commodity-pair:** `(1 + ε)`-approximate minimum-congestion directed `(s_i, t_i)`-pair
`k`-commodity flow with **no `start_pos` assumption** — works on arbitrary directed graphs
(including DAGs, disconnected graphs, dead-ends, and infeasible instances with exact
infeasibility detection) in time `Õ(k(n + m) / ε)` on the logarithmic-word RAM. -/
theorem tKCommodityPair (a : ℕ) : BlockFlow.Word.Applications.Multi.TKCommodityPair a :=
  BlockFlow.Word.Applications.Multi.tKCommodityPair a

/-- **T-k-multiflow:** `(1 - ε)`-approximate maximum `k`-multiflow on arbitrary directed
capacitated networks (no starting flow required), in time `Õ(k(n + m) / ε)`. -/
theorem tKMultiflow (a : ℕ) : TKMultiflow a :=
  BlockFlow.Word.Applications.tKMultiflow a


end Formalgo.Algorithms.BlockConvexFlow.Word
