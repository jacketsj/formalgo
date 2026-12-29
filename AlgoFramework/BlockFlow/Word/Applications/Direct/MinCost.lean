import BlockFlow.Word.Applications.Direct.MinCostReduce

/-!
# WP7a: `T-mincost` via edge-reversal `CoreProvider` + `tCorePost` (D82)

Proves `tMinCost (a : ℕ) : TMinCost a` by combining:
- `minCostProvider_exists` (`CoreProvider MinCostInput CircuitStore` built by reversing
  negative-cost edges into `edgeCoreInstance 1`),
- `minCostPostRegion` (compiled `O(y.2.2.1.length + 1)` post-processor swapping `(pos, neg)` on
  negative-cost edges while preserving `flag`, `denom`, `prices`, and `inputMetric`),
- `tCorePost` + `acceptsCompare_of_acceptsDual` + `minCostPost_accepts`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Direct

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word BlockFlow.Word.Program

/-- **T-mincost:** `(1 + ε)OPT + δ` minimum-cost flow with signed edge costs in
`Õ(m / √ε)` word-RAM time (logarithmic in `1 / δ`). -/
theorem tMinCost (a : ℕ) : TMinCost a := by
  obtain ⟨A, P, hcore⟩ := minCostProvider_exists
  refine tCorePost P minCostPostRegion 6 1
    minCostPost_flag
    (fun x y => by
      have hc := minCostPostRegion_cost (Formalgo.Code.encode (Value := ℕ) x.1.sections) y
      have hlog : 1 ≤ logScale x := by unfold logScale; omega
      change minCostPostRegion.plan.cost (Formalgo.Code.encode (Value := ℕ) x.1.sections, y) ≤ _
      rw [hc, pow_one]
      have h1 : 6 * y.2.2.1.length + 6 ≤
          6 * (PublicInput.size x + y.2.2.1.length + y.2.2.2.length + 1) := by omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hlog))
    (fun x y => by
      change inputMetric (minCostPost (Formalgo.Code.encode (Value := ℕ) x.1.sections, y)) ≤ _
      rw [minCostPost_inputMetric_eq, pow_one]
      omega)
    (fun x y hy => by
      have hcomp := acceptsCompare_of_acceptsDual (P.core x) y hy
      rw [hcore x] at hcomp
      obtain ⟨hden, hfl, hfeas, hopt⟩ := hcomp
      have hcomp' : AcceptsCompare (minCostToEdge x).1.toNetData
          ((minCostToEdge x).1.shifted 1)
          (minCostToEdge x).1.ε (minCostToEdge x).1.δ y := by
        refine ⟨hden, hfl, hfeas, fun g hg => ?_⟩
        have h1 := hopt g hg
        dsimp only at h1
        rwa [edgeCoreInstance_objective 1 le_rfl (by decide) A (minCostToEdge x),
          edgeCoreInstance_objective 1 le_rfl (by decide) A (minCostToEdge x)] at h1
      exact minCostPost_accepts x y hcomp')
    a

end BlockFlow.Word.Applications.Direct
