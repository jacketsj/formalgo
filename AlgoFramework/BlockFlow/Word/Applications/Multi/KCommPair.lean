import BlockFlow.Word.Applications.Multi.KCommPairMath
import BlockFlow.Word.Applications.Multi.KCommPairRegion

/-!
# General Directed `(s_i, t_i)`-Pair `k`-Commodity Flow (`Multi/KCommPair.lean`)

Umbrella module re-exporting:
- `BlockFlow.Word.Applications.Multi.KCommPairMath`:
  `KCommodityPairData`, `KCommodityPairData.Valid`, `KCommodityPairData.Feasible`,
  `KCommodityPairData.congestion`, `KCommodityPairInput`, `KCommodityPairInput.accepts`,
  `TKCommodityPair`, `PairStartSpec`, `kPairToHigh`, `kPair_infeasible_accepts`, and
  `kPairPost_accepts`.
- `BlockFlow.Word.Applications.Multi.KCommPairRegion`:
  `pairToMultiRawKeepRegion`, `pairPrepKeepRegion`, `pairAugmentKeepRegion`,
  `kPairEmitHighKeepRegion`, `kPairScatterPostRegion`, `kCommodityPairSolverRegion`, and
  `tKCommodityPair (a : ℕ) : SolvesNearLinear KCommodityPairInput KCommodityPairInput.accepts a`.

Requires NO `start_pos` assumption and works on arbitrary directed graphs (including DAGs,
disconnected graphs, dead-ends, and infeasible instances) in `Õ(k · (n + m) / ε)`
word-RAM time.
-/

set_option autoImplicit false
