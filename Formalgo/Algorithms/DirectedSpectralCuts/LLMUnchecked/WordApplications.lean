import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.WordSpec
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.BallGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.KNNGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.BallGraphGaussianSep
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereSeparators
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MinorFreeEigen
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.UnconditionalMinorFree
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.UnconditionalGenus
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MetricRounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.RoundingObstructions
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinorSeparators
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.ArbitraryH
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.PaddedTaRounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.AvgDistortionGeneric
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.PaddedDecompLogLog
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.DualSignRounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.DegreeSignGeometric
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphere3Exact
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphere2K5Free
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.RoundRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SpectralSolveRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DirectedSpectralCutRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DualCostCutRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DegreeSignRoundRisk
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.UnifiedCutCorollaries
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.TaRoundRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.TaRoundCorollaries
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.FarSetsRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.FarSetsCorollaries
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DegreeSignUnifiedCut
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.MasterUnifiedCut
import BlockFlow.Word.Applications.Direct.DualExports
import BlockFlow.Word.Applications.Multi.KCommPair

set_option linter.all false

/-! # Word-RAM implementations, intermediate rounding routines, and branch corollaries

**For the clean, authoritative top-level public theorems** (zero intermediate rounding routines,
zero redundant hypotheses), see `Formalgo.Algorithms.DirectedSpectralCuts.Statement`.

This module collects the underlying Word-RAM entry points, intermediate rounding subroutines
(`tSpectralRound`, `tDegreeSignRound`, `tTaRound_*`, `tFarSetsRound_*`), individual branch
algorithms (`tDualCostSpectralCut`, `tSpectralTaCut`, `tSpectralFarSetsCut`,
`tSpectralDegreeSignCut`, `tUnifiedVertexCut`), and supporting dual-certifying flow /
`k`-commodity flow theorems on `tdWordRAM [.less, .add, .sub, .mul, .div]`.

## Reading the complexity parameters

Every theorem fixes one uniform `TDAlgorithm` per risk exponent `a : ℕ`, with:
- **Running time:** `C * PublicInput.size x * (logScale x) ^ d` steps on every trial
  (including input reading, initialization, computation, and output readout).
- **Random bits:** `bits.eval x ≤ time.eval x` independent fair bits appended to the
  encoded input; outside an exceptional event `bad` of probability at most
  `1 / (PublicInput.R x : ℚ) ^ a`, the program outputs flag `1` and an accepted answer.
  For the Las Vegas flow theorems (`tKCommodityPair`, `tSquareOverLinearDual`, `tMinCostDual`),
  every flag-`1` answer is additionally unconditionally valid even on exceptional bit strings.
- **Word width:** `program.wordSize t ≤ B * logScale t.input` where
  `logScale x = Nat.clog 2 (PublicInput.R x) + 1`.
- **Accuracy parameters:** grid numbers have denominator `U ≥ 1`, relative accuracy is
  `ε = eps / U` (when present), and additive accuracy is `δ = delta / U` (so `1 / δ ≤ U ≤ R`,
  giving `O(log(1 / δ))` dependence through `logScale`).

## Summary of public theorems

- `tSpectralRound`: spectral rounding (`Õ((n + m) · k)`)
- `tSpectralSolve`: `(1 + ε)`-approximate `γ_κ(G, π, c)` + embedding (`Õ((n + m) / ε⁷)`)
- `tDirectedSpectralCut`: balanced cut vs `√(γ_κ · M_{c/π} · Ξ_π(Γ_c))` (`Õ(n + m)`)
- `tDirectedSpectralCut_vs_balancedExpansion_thm`: `κ = 1/α` vs
  `√(ψ⃗_α · M_{c/π} · Ξ_π(Γ_c))`
- `tDirectedSpectralCut_edgeConductance_thm`: directed edge conductance `O(√ψ⃗_α)`
  (no `log(1/φ⃗)`)
- `tDirectedSpectralCut_vertexExpansion_thm`: directed vertex expansion
  `O(√(ψ⃗_α · Ξ_π(Γ)))` (cancelling `M_{c/π} ≤ 1`)
- `tDirectedSpectralCut_vs_optSeparator_thm`: single `(2 / 3)`-component separator comparison
  `O(√(OPT_{2/3}(G) · n · Ξ(G)) + n δ)` at `κ = 6` (no hereditary hypothesis)
- `tDirectedSpectralCut_undirected_of_hereditary_lambda2Star_thm`: hereditary `λ₂* ≤ λ`
  separator
- `tDirectedSpectralCut_uniform_logLog_thm`: uniform measure `√(log n / log log n)` factor
- `tDirectedSpectralCut_polyBallGrowth_thm`: polynomial ball growth `√(ln C + 3 D)` factor
- `tDirectedSpectralCut_forest_thm`: forests/trees (`Γ.IsAcyclic`), balanced `O(√n)` separator
- `tDirectedSpectralCut_hereditarySeparator_sparse_thm`: sparse hereditary-`s`-separable graphs
- `tDirectedSpectralCut_boundedGenus_thm`: bounded genus `g`, balanced `O(√(g n))` separator
- `tDirectedSpectralCut_planar_thm`: planar graphs, balanced `O(√n)` separator (no `log n` factor)
- `tDirectedSpectralCut_minorFree_thm`: `K_h`-minor-free, balanced `O(h log h √n)` separator
- `tDirectedSpectralCut_minorFree_of_costWeightedSeparator_thm`: `K_h`-minor-free from minor-closed
  cost-weighted separator + Kostochka–Thomason edge density (self-contained `λ₂*` bound)
- `tDirectedSpectralCut_planar_of_costWeightedSeparator_thm`: planar graphs from Euler density +
  minor-closed cost-weighted separator (self-contained `λ₂*` bound)
- `tDirectedSpectralCut_boundedGenus_of_costWeightedSeparator_thm`: bounded genus `g` from Euler
  density + minor-closed cost-weighted separator (self-contained `λ₂*` bound)
- `tDirectedSpectralCut_plyBallGraph_thm`: `p`-ply ball graphs in `ℝ^d` (`2 ≤ d`), explicit
  `√(2 + ln(1 + 2 p) + d ln 3) · (p / n)^{1/d}` vertex expansion
- `tDirectedSpectralCut_kissingSphereGraph_thm`: kissing sphere graphs in `ℝ^d` (`2 ≤ d`),
  explicit `√(4 + d ln 3) / n^{1/d}` vertex expansion
- `tDirectedSpectralCut_ballGraph_thm`: general ball graphs in `ℝ^d` (`4 ≤ d`, no ply bound),
  explicit `√(2 + ln(1 + 2 m / n)) · ((2 m + n) / n²)^{1/d}` expansion (zero `d`-dependence)
- `tDirectedSpectralCut_ballGraph_allDim_thm`: general ball graphs in ALL `2 ≤ d` (no ply bound)
- `tDirectedSpectralCut_knnGraph_thm`: `k`-NN graphs in `ℝ^d` (`2 ≤ d`), explicit
  `√(2 + ln(1 + 2 k)) · ((k + 1) / n)^{1/d}` expansion (zero `d`-dependence)
- `tDirectedSpectralCut_mixedBallSphere_nested_thm`: `L`-nested mixed ball–sphere graphs in
  `ℝ^d` (`4 ≤ d`, no ply bound), explicit
  `L^{1/d} · √(2 + ln(1 + 2 m / n)) · ((2 m + n) / n²)^{1/d}` expansion (zero `d`-dependence)
- `tDirectedSpectralCut_mixedBallSphere_nested_allDim_thm`: `L`-nested mixed ball–sphere graphs
  in ALL `2 ≤ d` (`1 ≤ L`, no ply bound)
- `tDirectedSpectralCut_mixedBallSphere_unconditional_thm`: arbitrary mixed ball–sphere graphs
  in ALL `2 ≤ d` (no nesting bound, no ply bound)
- `tDirectedSpectralCut_sphereGraph_unconditional_thm`: arbitrary hollow sphere graphs in ALL
  `2 ≤ d` (no nesting bound, no ply bound)
- `tSpectralSolve_invDeg_lineAvgDistortion_thm`: `tSpectralSolve` inverse-degree dual lengths and
  unified / ball-growing / Rademacher / padded-decomposition separators from hereditary line
  average-distortion
- `tSpectralSolve_ballGraph_degPow_approx_thm` & `tSpectralSolve_ballGraph_degPow_thm`:
  `tSpectralSolve` degree-power `(deg + 1)^{-2/d}` (or factor-2 rational approximation) dual
  lengths and unified separators for ALL ball graphs in `ℝ^d` (`2 ≤ d`, zero `d`-dependence)
- `tSpectralSolve_mixedBallSphere_nested_degPow_approx_thm` &
  `tSpectralSolve_mixedBallSphere_nested_degPow_thm`: `tSpectralSolve` degree-power (exact or
  factor-2 rational) dual lengths and unified separators for ALL `L`-nested mixed ball–sphere
  graphs in `ℝ^d` (`2 ≤ d`, `1 ≤ L`, zero `d`-dependence)
- `tSpectralSolve_kSubdivInducedMinorFree_optimal_thm`: `tSpectralSolve` optimal cut-or-cluster
  separator for `K_h^{(1)}`-induced-minor-free graphs with hereditary line average-distortion
- `tDualCostSpectralCut` (& `tDualCostSpectralCut_expanded`): near-linear `Õ(n + m)` dual-cost
  spectral cut solving `γ_κ` at arbitrary vertex costs and rounding at uniform vertex capacities
- `tDualCostSpectralCut_kSubdivInducedMinorFree_thm`: `Õ(n + m)` dual-cost vertex cut for
  `K_h^{(1)}`-induced-minor-free graphs with hereditary line average-distortion
- `tDualCostSpectralCut_ballGraph_degPow_approx_thm`: `Õ(n + m)` dual-cost vertex cut for ALL
  `2 ≤ d` ball graphs at factor-2 rational degree-power costs (zero `d`-dependence)
- `tDualCostSpectralCut_mixedBallSphere_nested_degPow_approx_thm`: `Õ(n + m)` dual-cost vertex
  cut for ALL `2 ≤ d`, `1 ≤ L` mixed ball–sphere graphs at factor-2 rational costs
- `tDualCostSpectralCut_lineAvgDistortion_thm`: `Õ(n + m)` dual-cost vertex cut for generic
  hereditary average-distortion-`D` line-embeddable classes
- `tUnifiedVertexCut` (& `tUnifiedVertexCut_expanded`): single parameter-free `Õ(n + m)`
  algorithm taking ONLY `(n, m, U, delta, tail, head)` and simultaneously matching both uniform
  and inverse-degree dual-cost spectral cuts
- `tUnifiedVertexCut_simultaneous_thm`: parameter-free simultaneous master theorem covering all
  fifteen structural & geometric graph classes with one compiled `Õ(n + m)` Word-RAM algorithm
- `tUnifiedVertexCut_kSubdivInducedMinorFree_thm`: parameter-free `K_h^{(1)}`-induced-minor-free
  specialization of `tUnifiedVertexCut`
- `tUnifiedVertexCut_lineAvgDistortion_thm`: parameter-free generic hereditary
  average-distortion-`D` line-embeddable specialization of `tUnifiedVertexCut`
- `tKCommodityPair` (& `tKCommodityPair_expanded`): directed `(s_i, t_i)`-pair `k`-commodity
  flow (`Õ(k(n + m) / ε)`)
- `tSquareOverLinearDual` (& `tSquareOverLinearDual_expanded`): dual-certifying perspective
  flow (`Õ((n + m k²(k² + 1) + K) / √ε)`)
- `tMinCostDual` (& `tMinCostDual_expanded`): dual-certifying signed min-cost flow
  (`Õ((n + m) / √ε)`)
-/

set_option autoImplicit false

namespace Formalgo.Algorithms.DirectedSpectralCuts.Word

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Generic upper bounds on the ball-entropy profile `Ξ_π(Γ)`

Re-exported from `Formalgo.Algorithms.DirectedSpectralCuts.Math.BallEntropy` and
`Formalgo.Algorithms.DirectedSpectralCuts.Math.SpecialClasses`:

- **Edgeless shadow graph / directed edge conductance** (`ballEntropyProfile_edgeless`):
  `Γ = ⊥ → ballEntropyProfile π Γ = 1 / 2 + Real.log 2`.
- **Weighted average degree** (`ballEntropyProfile_le_log_avgDeg`):
  `ballEntropyProfile π Γ ≤ (1 / 2 + Real.log 2) + Real.log (1 + ∑ v, π v * deg Γ v)`.
- **Uniform edge-density bound** (`ballEntropyProfile_uniform_le_of_edgeBound`):
  `∑ v, deg Γ v ≤ 2 d n → Ξ_π(Γ) ≤ 1 / 2 + Real.log 2 + Real.log (1 + 2 d)`.
- **Shannon entropy bound** (`ballEntropyProfile_le_entropy`):
  `ballEntropyProfile π Γ ≤ 3 * (1 + shannonEntropy π) / Real.log (2 + shannonEntropy π)`.
- **Universal uniform bound** (`ballEntropyProfile_uniform_logLog`):
  `ballEntropyProfile π Γ ≤ 3 * (1 + Real.log n) / Real.log (2 + Real.log n)`.
- **Polynomial ball growth** (`ballEntropyProfile_le_polyGrowth`):
  `(∀ v, π.measure (ball Γ v D) ≤ C * D ^ D * π v) → Ξ_π(Γ) ≤ Real.log C + 3 * D`.
-/

export Formalgo.Algorithms.DirectedSpectralCuts.Math (
  ballEntropyProfile_edgeless
  ballEntropyProfile_le_log_avgDeg
  ballEntropyProfile_uniform_le_of_edgeBound
  ballEntropyProfile_le_entropy
  ballEntropyProfile_uniform_logLog
  ballEntropyProfile_le_polyGrowth
)

-- Kernel-checked signature confirmations for the re-exported `ballEntropyProfile` bounds.
example {n : ℕ} (π : ProbMeasure n) {Γ : SimpleGraph (Fin n)} (hΓ : Γ = ⊥) :
    ballEntropyProfile π Γ = 1 / 2 + Real.log 2 :=
  ballEntropyProfile_edgeless π hΓ

example {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile π Γ ≤
      (1 / 2 + Real.log 2) + Real.log (1 + ∑ v : Fin n, π v * (deg Γ v : ℝ)) :=
  ballEntropyProfile_le_log_avgDeg π Γ

example {n : ℕ} {π : ProbMeasure n} (hn : 2 ≤ n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    (Γ : SimpleGraph (Fin n)) {d : ℝ} (hd : 0 ≤ d)
    (hedge : (∑ v : Fin n, (deg Γ v : ℝ)) ≤ 2 * d * (n : ℝ)) :
    ballEntropyProfile π Γ ≤ 1 / 2 + Real.log 2 + Real.log (1 + 2 * d) :=
  ballEntropyProfile_uniform_le_of_edgeBound hn hπ Γ hd hedge

example {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile π Γ ≤
      3 * (1 + shannonEntropy π) / Real.log (2 + shannonEntropy π) :=
  ballEntropyProfile_le_entropy π Γ

example {n : ℕ} {π : ProbMeasure n} (hn : 2 ≤ n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ))
    (Γ : SimpleGraph (Fin n)) :
    ballEntropyProfile π Γ ≤ 3 * (1 + Real.log (n : ℝ)) / Real.log (2 + Real.log (n : ℝ)) :=
  ballEntropyProfile_uniform_logLog hn hπ Γ

example {n : ℕ} (π : ProbMeasure n) (Γ : SimpleGraph (Fin n)) {C : ℝ} {D : ℕ}
    (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hgrow : ∀ v : Fin n, π.measure (ball Γ v D) ≤ C * (D : ℝ) ^ D * π v) :
    ballEntropyProfile π Γ ≤ Real.log C + 3 * (D : ℝ) :=
  ballEntropyProfile_le_polyGrowth π Γ hC hD hgrow

/-! ## Core directed spectral cut word-RAM theorems -/

/-- **Spectral rounding (`tSpectralRound`):** rounds any centred nonzero `k`-dimensional
rational embedding into a balanced directed cut with
`min(π(S), π(Sᶜ)) ≥ 1 / (65536 κ_eff)` and
`expansion G π c S ≤ 896 √(embedCost G c (normalize f) · M_{c/π} · Ξ_π(Γ_c)) + 64 δ`
in `Õ((n + m) · k)` Monte Carlo word-RAM time. -/
theorem tSpectralRound (a : ℕ) : TSpectralRound a :=
  BlockFlow.Word.DirectedSpectral.tSpectralRound a

/-- **Spectral optimization (`tSpectralSolve`):** computes a rational estimate `γHat` and a
centred nonzero rational embedding `fTilde` whose normalization `f` is
`(8 κ_eff / (ε / 32))`-balanced and satisfies
`embedCost G c f ≤ γHat ≤ (1 + ε) · γ_κ(G, π, c) + δ`
in `Õ((n + m) / ε⁷)` Monte Carlo word-RAM time. -/
theorem tSpectralSolve (a : ℕ) : TSpectralSolve a :=
  BlockFlow.Word.DirectedSpectral.tSpectralSolve a

/-- **Near-linear directed spectral cut (`tDirectedSpectralCut`):** finds a balanced
directed cut `S` with `min(π(S), π(Sᶜ)) ≥ 1 / (cutBalanceConst · κ_eff)` and
`expansion G π c S ≤ cutExpansionConst · √(γ_κ(G, π, c) · M_{c/π} · Ξ_π(Γ_c)) +
cutExpansionConst · δ` in genuine near-linear `Õ(n + m)` Monte Carlo word-RAM time. -/
theorem tDirectedSpectralCut (a : ℕ) : TDirectedSpectralCut a :=
  BlockFlow.Word.DirectedSpectral.tDirectedSpectralCut a

/-- **Balanced expansion comparison (`tDirectedSpectralCut_vs_balancedExpansion_thm`):**
at `κ = 1 / α`, `tDirectedSpectralCut` produces a cut of balance `≥ α / cutBalanceConst`
and expansion `≤ 2 · cutExpansionConst · √(balancedExpansion α · M_{c/π} · Ξ_π(Γ_c)) +
cutExpansionConst · δ` in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_vs_balancedExpansion_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {α : ℝ}, 0 < α → x.1.kappaNum ≠ 0 → x.1.κ = 1 / α →
        (∃ S₀ : Finset (Fin x.1.n),
          α ≤ (x.1.toMeasure x.2).measure S₀ ∧
          α ≤ (x.1.toMeasure x.2).measure S₀ᶜ) →
        α / cutBalanceConst ≤
            min ((x.1.toMeasure x.2).measure (Output.cutSet y))
              ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
          expansion x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) (Output.cutSet y) ≤
            2 * cutExpansionConst *
              Real.sqrt (balancedExpansion α x.1.toDigraph (x.1.toMeasure x.2)
                (x.1.toCapacities x.2) *
                capRatioMax x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) *
                ballEntropyProfile (x.1.toMeasure x.2)
                  (shadowGraph x.1.toDigraph (x.1.toCapacities x.2))) +
              cutExpansionConst * x.1.δ) a :=
  tDirectedSpectralCut_vs_balancedExpansion a (tDirectedSpectralCut a)

/-- **Directed edge conductance (`tDirectedSpectralCut_edgeConductance_thm`):** for directed
edge conductance instances (`c_V = ∞`, `c_E = ω / vol_ω`, `π = d_ω / vol_ω`),
`tDirectedSpectralCut` finds a balanced cut of conductance
`≤ 2 · cutExpansionConst · √(balancedExpansion α · (1/2 + ln 2)) + cutExpansionConst · δ`
(constant factor, no `log(1 / φ⃗)` loss) in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_edgeConductance_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {ω : Fin x.1.m → ℝ} (hω : ∀ e, 0 < ω e)
        (hdeg : ∀ v, 0 < weightedDeg x.1.toDigraph ω v),
        x.1.toMeasure x.2 =
          edgeMeasure x.1.toDigraph ω (by have := x.2.n_ge_two; omega) hdeg →
        x.1.toCapacities x.2 =
          edgeCapacities x.1.toDigraph ω (by have := x.2.n_ge_two; omega) hω hdeg →
        ∀ {α : ℝ}, 0 < α → x.1.kappaNum ≠ 0 → x.1.κ = 1 / α →
          (∃ S₀ : Finset (Fin x.1.n),
            α ≤ (x.1.toMeasure x.2).measure S₀ ∧
            α ≤ (x.1.toMeasure x.2).measure S₀ᶜ) →
          α / cutBalanceConst ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedEdgeConductance x.1.toDigraph ω (Output.cutSet y) ≤
              2 * cutExpansionConst *
                Real.sqrt (balancedExpansion α x.1.toDigraph (x.1.toMeasure x.2)
                  (x.1.toCapacities x.2) * (1 / 2 + Real.log 2)) +
                cutExpansionConst * x.1.δ) a :=
  tDirectedSpectralCut_edgeConductance a (tDirectedSpectralCut a)

/-- **Directed vertex expansion (`tDirectedSpectralCut_vertexExpansion_thm`):**
for directed vertex expansion instances (`c = vertexCapacities G π`) at `κ = 1 / α`,
cancels `M_{c/π} ≤ 1` to produce a cut of balance `≥ α / cutBalanceConst` and directed vertex
expansion `≤ 2 · cutExpansionConst · √(balancedExpansion α · Ξ_π(Γ)) + cutExpansionConst · δ`
in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_vertexExpansion_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        ∀ {α : ℝ}, 0 < α → x.1.kappaNum ≠ 0 → x.1.κ = 1 / α →
          (∃ S₀ : Finset (Fin x.1.n),
            α ≤ (x.1.toMeasure x.2).measure S₀ ∧
            α ≤ (x.1.toMeasure x.2).measure S₀ᶜ) →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          α / cutBalanceConst ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              2 * cutExpansionConst *
                Real.sqrt (balancedExpansion α G π (vertexCapacities G π) *
                  ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
                cutExpansionConst * x.1.δ)) a :=
  BlockFlow.Word.DirectedSpectral.tDirectedSpectralCut_vertexExpansion a

/-- **Single-separator comparison (`tDirectedSpectralCut_vs_optSeparator_thm`):**
with NO hereditary hypothesis, compares `tDirectedSpectralCut` at `κ = 6` against ANY single
`(2 / 3)`-component separator `Z` (`max_v π(v) ≤ 1 / 6`), achieving directed vertex expansion
`O(√(π(Z) · Ξ(Γ)) + δ)` and uniform out-boundary cardinality `O(√(|Z| · n · Ξ(Γ)) + n δ)` in
`Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_vs_optSeparator_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 6) →
        x.1.kappaNum ≠ 0 → x.1.κ = 6 →
        ∀ (Z : Finset (Fin x.1.n)),
          (∀ c : (Γ.induce {v : Fin x.1.n | v ∉ Z}).ConnectedComponent,
            (x.1.toMeasure x.2).measure (compVerts Γ Z c) ≤ 2 / 3) →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          1 / (6 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              12 * cutExpansionConst *
                Real.sqrt (π.measure Z *
                  ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
                cutExpansionConst * x.1.δ ∧
            ((∀ v : Fin x.1.n, π v = 1 / (x.1.n : ℝ)) →
              min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
                12 * cutExpansionConst *
                  Real.sqrt ((Z.card : ℝ) * (x.1.n : ℝ) *
                    ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
                  cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  BlockFlow.Word.DirectedSpectral.tDirectedSpectralCut_vs_optSeparator a

/-- **Undirected hereditary `λ₂*` transfer
(`tDirectedSpectralCut_undirected_of_hereditary_lambda2Star_thm`):**
for any bidirected simple graph `Γ` with vertex capacities `c_V = π, c_E = ∞`,
`max_v π(v) ≤ 1/2`, `κ = 5/3`, and hereditary reweighted-eigenvalue upper bound
`λ₂*(Γ[U], μ) ≤ lam`, `tDirectedSpectralCut` finds a constant-fraction balanced vertex
separator with expansion
`≤ 2 · cutExpansionConst · √(lam · Ξ_π(Γ_c)) + cutExpansionConst · δ`
in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_undirected_of_hereditary_lambda2Star_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {lam : ℝ}, 0 ≤ lam →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
            lambda2Star (Γ.comap ι) μ ≤ lam) →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              2 * cutExpansionConst *
                Real.sqrt (lam * ballEntropyProfile (x.1.toMeasure x.2)
                  (shadowGraph x.1.toDigraph
                    (vertexCapacities x.1.toDigraph (x.1.toMeasure x.2)))) +
                cutExpansionConst * x.1.δ) a :=
  tDirectedSpectralCut_undirected_of_hereditary_lambda2Star a (tDirectedSpectralCut a)

/-! ## Special graph class word-RAM theorems -/

/-- **General uniform-measure graphs (`tDirectedSpectralCut_uniform_logLog_thm`):**
on any mixed-capacity directed graph with uniform vertex measure `π(v) = 1 / n`,
`tDirectedSpectralCut` achieves a `√(3 (1 + ln n) / ln(2 + ln n))` ball-entropy factor
in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_uniform_logLog_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ((∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        1 / (cutBalanceConst * x.1.effKappa) ≤
            min ((x.1.toMeasure x.2).measure (Output.cutSet y))
              ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
          expansion x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) (Output.cutSet y) ≤
            cutExpansionConst *
              Real.sqrt (x.1.targetGamma x.2 *
                capRatioMax x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) *
                (3 * (1 + Real.log (x.1.n : ℝ)) / Real.log (2 + Real.log (x.1.n : ℝ)))) +
              cutExpansionConst * x.1.δ)) a :=
  (tDirectedSpectralCut a).mono (fun x y hacc =>
    ⟨hacc, fun hπ => accepts_uniform_logLog x y hacc hπ⟩)

/-- **Polynomial ball-growth graphs (`tDirectedSpectralCut_polyBallGrowth_thm`):**
whenever the shadow graph `Γ_c` satisfies `π(B_{Γ_c}(v, r)) ≤ C r^D π(v)` for all `r ≥ 1`
(`C ≥ 1`, `D ≥ 1`), `tDirectedSpectralCut` achieves a `√(ln C + 3 D)` ball-entropy factor
in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_polyBallGrowth_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {C : ℝ} {D : ℕ}, 1 ≤ C → 1 ≤ D →
        (∀ r : ℕ, 1 ≤ r → ∀ v : Fin x.1.n,
          (x.1.toMeasure x.2).measure
            (ball (shadowGraph x.1.toDigraph (x.1.toCapacities x.2)) v r) ≤
            C * (r : ℝ) ^ D * (x.1.toMeasure x.2) v) →
        1 / (cutBalanceConst * x.1.effKappa) ≤
            min ((x.1.toMeasure x.2).measure (Output.cutSet y))
              ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
          expansion x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) (Output.cutSet y) ≤
            cutExpansionConst *
              Real.sqrt (x.1.targetGamma x.2 *
                capRatioMax x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) *
                (Real.log C + 3 * (D : ℝ))) +
              cutExpansionConst * x.1.δ) a :=
  (tDirectedSpectralCut a).mono (fun x y hacc =>
    ⟨hacc, fun {_C _D} hC hD hgrow => accepts_polyBallGrowth x y hacc hC hD hgrow⟩)

/-- **Forests and trees (`tDirectedSpectralCut_forest_thm`):** self-contained from
`Γ.IsAcyclic` with zero external graph-theoretic hypotheses; on any bidirected forest with
uniform vertex measure and vertex capacities at `κ = 5/3`, `tDirectedSpectralCut` returns a
constant-fraction balanced vertex cut with directed vertex expansion `O(1 / √n + δ)` and
out-boundary size `O(√n + n δ)` in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_forest_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → Γ.IsAcyclic →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        3 / (5 * cutBalanceConst) ≤
            min ((x.1.toMeasure x.2).measure (Output.cutSet y))
              ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
          directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
            16 * cutExpansionConst / Real.sqrt (x.1.n : ℝ) + cutExpansionConst * x.1.δ ∧
          min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
              ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
            16 * cutExpansionConst * Real.sqrt (x.1.n : ℝ) +
              cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  tDirectedSpectralCut_forest_separator a (tDirectedSpectralCut a)

/-- **Hereditary-small-separator sparse graphs
(`tDirectedSpectralCut_hereditarySeparator_sparse_thm`):**
covering bounded-treewidth, outerplanar, and series-parallel graphs with zero external
eigenvalue hypotheses; if `∑ deg ≤ 2 d n` and every induced subgraph has a size-`s`
`2/3`-component separator under any measure, `tDirectedSpectralCut` produces a constant-fraction
balanced vertex cut with expansion `≤ 14 · cutExpansionConst · √(s (1 + ln(1 + 2 d)) / n) +
cutExpansionConst · δ` in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_hereditarySeparator_sparse_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {d s : ℝ}, 0 ≤ d → 0 ≤ s →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * d * (x.1.n : ℝ) →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            HasComponentSeparator (Γ.comap ι) μ s (2 / 3)) →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              14 * cutExpansionConst *
                Real.sqrt (s * (1 + Real.log (1 + 2 * d)) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ) a :=
  (tDirectedSpectralCut a).mono (fun x y hacc =>
    ⟨hacc, fun {_Γ} hbi hπ hc hk hκ {_d _s} hd hs hedge hsep =>
      accepts_hereditarySeparator_sparse x y hacc hbi hπ hc hk hκ hd hs hedge hsep⟩)

/-- **Bounded orientable genus `g` graphs (`tDirectedSpectralCut_boundedGenus_thm`):**
combining Euler's edge bound `∑ deg ≤ 6 n + 12 g` (`1 ≤ g ≤ n`) with a hereditary
reweighted-eigenvalue bound `λ₂*(Γ[U], μ) ≤ C_g g (2 / n)`, `tDirectedSpectralCut` yields
a constant-fraction balanced vertex cut of expansion `O(√(C_g g / n) + δ)` and boundary size
`O(√(C_g g n) + n δ)` in `Õ(n + m)` word-RAM time (no `log n` factor, parameter-free). -/
theorem tDirectedSpectralCut_boundedGenus_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {g C_g : ℝ}, 1 ≤ g → g ≤ (x.1.n : ℝ) → 0 ≤ C_g →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) + 12 * g →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
            lambda2Star (Γ.comap ι) μ ≤ C_g * g * (2 / (x.1.n : ℝ))) →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              7 * cutExpansionConst * Real.sqrt (C_g * g / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              7 * cutExpansionConst * Real.sqrt (C_g * g * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  tDirectedSpectralCut_boundedGenus_separator a (tDirectedSpectralCut a)

/-- **Planar graphs (`tDirectedSpectralCut_planar_thm`):** genus-`1` specialization with
Euler edge bound `∑ deg ≤ 6 n` and hereditary `λ₂*(Γ[U], μ) ≤ C_p (2 / n)`, yielding a
constant-fraction balanced `O(√(C_p n) + n δ)` vertex separator in `Õ(n + m)` word-RAM time
with no `log n` factor. -/
theorem tDirectedSpectralCut_planar_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {C_p : ℝ}, 0 ≤ C_p →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
            lambda2Star (Γ.comap ι) μ ≤ C_p * (2 / (x.1.n : ℝ))) →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              7 * cutExpansionConst * Real.sqrt (C_p / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              7 * cutExpansionConst * Real.sqrt (C_p * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  (tDirectedSpectralCut a).mono (fun x y hacc =>
    ⟨hacc, fun hn4 {_Γ} hbi hπ hc hk hκ {_Cp} hCp heuler hhered =>
      accepts_planar_separator x y hacc hn4 hbi hπ hc hk hκ hCp heuler hhered⟩)

/-- **`K_h`-minor-free graphs (`tDirectedSpectralCut_minorFree_thm`):** combining the
Kostochka–Thomason edge-density bound `∑ deg ≤ 2 C_e h √(ln h) n` (`1 ≤ C_e`, `3 ≤ h`)
with a hereditary reweighted-eigenvalue bound `λ₂*(Γ[U], μ) ≤ C_lam h² ln h (2 / n)`,
`tDirectedSpectralCut` yields a constant-fraction balanced vertex cut of expansion
`O(h log h / √n + δ)` and boundary size `O(h log h √n + n δ)` in `Õ(n + m)` word-RAM time
(parameter-free). -/
theorem tDirectedSpectralCut_minorFree_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h_cl C_e C_lam : ℝ}, 3 ≤ h_cl → 1 ≤ C_e → 0 ≤ C_lam →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
            2 * C_e * h_cl * Real.sqrt (Real.log h_cl) * (x.1.n : ℝ) →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
            lambda2Star (Γ.comap ι) μ ≤
              C_lam * h_cl ^ 2 * Real.log h_cl * (2 / (x.1.n : ℝ))) →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
                (h_cl * Real.log h_cl / Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
                (h_cl * Real.log h_cl * Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  tDirectedSpectralCut_minorFree_separator a (tDirectedSpectralCut a)

/-- **`K_h`-minor-free graphs from minor-closed cost-weighted separators
(`tDirectedSpectralCut_minorFree_of_costWeightedSeparator_thm`):**
self-contained `λ₂*` transfer (no external eigenvalue hypothesis!) combining the
Kostochka–Thomason edge-density bound `∑ deg ≤ 2 C_e h √(ln h) n` with a minor-closed
cost-weighted separator of constant `C₁ · h`, yielding a constant-fraction balanced vertex
separator of size `O(h log h √n + n δ)` in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_minorFree_of_costWeightedSeparator_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h_cl C_e C₁ : ℝ}, 3 ≤ h_cl → 1 ≤ C_e → 1 ≤ C₁ →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
            2 * C_e * h_cl * Real.sqrt (Real.log h_cl) * (x.1.n : ℝ) →
          HasMinorClosedCostWeightedSeparator Γ (C₁ * h_cl) →
          let C_lam : ℝ := 3 * minorFreeEigenConst * C₁ ^ 2 * (1 + Real.log C₁)
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
                (h_cl * Real.log h_cl / Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
                (h_cl * Real.log h_cl * Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  tDirectedSpectralCut_minorFree_of_costWeightedSeparator a (tDirectedSpectralCut a)

/-- **Planar graphs from minor-closed cost-weighted separators
(`tDirectedSpectralCut_planar_of_costWeightedSeparator_thm`):**
self-contained `λ₂*` transfer (no external eigenvalue hypothesis!) combining Euler's bound
`∑ deg ≤ 6 n` with `HasMinorClosedCostWeightedSeparator Γ C_p` (`1 ≤ C_p`), yielding a
constant-fraction balanced `O(√(C_p² log(2 + C_p) · n) + n δ)` vertex separator in `Õ(n + m)`
word-RAM time. -/
theorem tDirectedSpectralCut_planar_of_costWeightedSeparator_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {C_p : ℝ}, 1 ≤ C_p →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) →
          HasMinorClosedCostWeightedSeparator Γ C_p →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              7 * cutExpansionConst *
                Real.sqrt (minorFreeEigenConst * C_p ^ 2 * Real.log (2 + C_p) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              7 * cutExpansionConst *
                Real.sqrt (minorFreeEigenConst * C_p ^ 2 * Real.log (2 + C_p) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  tDirectedSpectralCut_planar_of_costWeightedSeparator a (tDirectedSpectralCut a)

/-- **Bounded-genus graphs from minor-closed cost-weighted separators
(`tDirectedSpectralCut_boundedGenus_of_costWeightedSeparator_thm`):**
self-contained `λ₂*` transfer (no external eigenvalue hypothesis!) combining Euler's bound
`∑ deg ≤ 6 n + 12 g` (`1 ≤ g ≤ n`) with `HasMinorClosedCostWeightedSeparator Γ (C_g √g)`
(`1 ≤ C_g`), yielding a constant-fraction balanced
`O(C_g √(g log(2 + C_g √g) · n) + n δ)` vertex separator in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_boundedGenus_of_costWeightedSeparator_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {g C_g : ℝ}, 1 ≤ g → g ≤ (x.1.n : ℝ) → 1 ≤ C_g →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) + 12 * g →
          HasMinorClosedCostWeightedSeparator Γ (C_g * Real.sqrt g) →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              7 * cutExpansionConst * C_g *
                Real.sqrt (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) /
                  (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              7 * cutExpansionConst * C_g *
                Real.sqrt (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) *
                  (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  tDirectedSpectralCut_boundedGenus_of_costWeightedSeparator a (tDirectedSpectralCut a)

/-- **Unconditional `K_h`-minor-free graphs (`tDirectedSpectralCut_minorFree_unconditional_thm`,
ZERO external separator/eigenvalue/edge-density hypotheses!):**
from `IsKhMinorFree Γ h` (`3 ≤ h`) ALONE, `tDirectedSpectralCut` yields a constant-fraction
balanced `O(h log h √n + n δ)` vertex separator in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_minorFree_unconditional_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h : ℕ}, 3 ≤ h → IsKhMinorFree Γ h →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
                ((h : ℝ) * Real.log (h : ℝ) / Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
                ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  tDirectedSpectralCut_minorFree_unconditional a (tDirectedSpectralCut a)

/-- **Unconditional planar graphs (`tDirectedSpectralCut_planar_unconditional_thm`,
ZERO external Euler/separator/eigenvalue hypotheses!):**
from `IsPlanar Γ` (`OrientableGenusAtMost Γ 0`) ALONE, `tDirectedSpectralCut` yields a
constant-fraction balanced exact `O(√n + n δ)` vertex separator in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_planar_unconditional_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        IsPlanar Γ →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              7 * cutExpansionConst * Real.sqrt (4032 * Real.pi / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              7 * cutExpansionConst * Real.sqrt (4032 * Real.pi * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  tDirectedSpectralCut_planar_unconditional a (tDirectedSpectralCut a)

/-- **Unconditional exact zero-log bounded-orientable-genus graphs
(`tDirectedSpectralCut_boundedGenus_unconditional_thm`, ZERO external hypotheses!):**
from `OrientableGenusAtMost Γ g` (`g ≤ n`, ALL `g : ℕ`!) ALONE, `tDirectedSpectralCut` yields a
constant-fraction balanced exact `O(√((g + 1) n) + n δ)` vertex separator in `Õ(n + m)` word-RAM
time with ZERO `log g` factor. -/
theorem tDirectedSpectralCut_boundedGenus_unconditional_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {g : ℕ}, g ≤ x.1.n → OrientableGenusAtMost Γ g →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              7 * cutExpansionConst *
                Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              7 * cutExpansionConst *
                Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ)) a :=
  tDirectedSpectralCut_boundedGenus_unconditional a (tDirectedSpectralCut a)

/-! ## Geometric graph class word-RAM theorems (explicit constants, zero hidden `d`-dependence) -/

/-- **`p`-ply ball graphs in `ℝ^d` (`tDirectedSpectralCut_plyBallGraph_thm`, `2 ≤ d`):**
without being given the geometric embedding, ply `p`, or dimension `d`, `tDirectedSpectralCut`
produces a constant-fraction balanced vertex cut with directed vertex expansion
`≤ 2048 · cutExpansionConst · √(2 + ln(1 + 2 p) + d ln 3) · (p / n)^{1/d}`
`+ cutExpansionConst · δ` and matching vertex out-boundary size in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_plyBallGraph_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d p : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsPlyBallGraph d p Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        3 / (5 * cutBalanceConst) ≤
            min ((x.1.toMeasure x.2).measure (Output.cutSet y))
              ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
          directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
            2048 * cutExpansionConst *
              Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
              ((p : ℝ) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) +
              cutExpansionConst * x.1.δ ∧
          min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
              ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
            (x.1.n : ℝ) *
              (2048 * cutExpansionConst *
                Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
                ((p : ℝ) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) +
                cutExpansionConst * x.1.δ)) a :=
  (tDirectedSpectralCut_plyBallGraph_separator a (tDirectedSpectralCut a)).mono
    (fun x y ⟨hacc, hspec⟩ => ⟨hacc, fun {_ _} hd2 {_} hbi hply hπ hc hk hκ => by
      obtain ⟨hbal, hexp⟩ := hspec hd2 hbi hply hπ hc hk hκ
      have hbal_pos : 0 < min ((x.1.toMeasure x.2).measure (Output.cutSet y))
          ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) :=
        lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
      exact ⟨hbal, hexp,
        min_outBoundary_card_le_of_directedVertexExpansion hπ _ hexp hbal_pos⟩⟩)

/-- **Kissing sphere graphs in `ℝ^d` (`tDirectedSpectralCut_kissingSphereGraph_thm`, `2 ≤ d`):**
ply-`1` specialization of `tDirectedSpectralCut_plyBallGraph_thm` yielding directed vertex
expansion `≤ 2048 · cutExpansionConst · √(4 + d ln 3) / n^{1/d} + cutExpansionConst · δ`
and matching vertex out-boundary size in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_kissingSphereGraph_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsKissingSphereGraph d Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        3 / (5 * cutBalanceConst) ≤
            min ((x.1.toMeasure x.2).measure (Output.cutSet y))
              ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
          directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
            2048 * cutExpansionConst * Real.sqrt (4 + (d : ℝ) * Real.log 3) /
              (x.1.n : ℝ) ^ ((1 : ℝ) / d) +
              cutExpansionConst * x.1.δ ∧
          min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
              ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
            (x.1.n : ℝ) *
              (2048 * cutExpansionConst * Real.sqrt (4 + (d : ℝ) * Real.log 3) /
                (x.1.n : ℝ) ^ ((1 : ℝ) / d) +
                cutExpansionConst * x.1.δ)) a :=
  (tDirectedSpectralCut_kissingSphereGraph_separator a (tDirectedSpectralCut a)).mono
    (fun x y ⟨hacc, hspec⟩ => ⟨hacc, fun {_} hd2 {_} hbi hkiss hπ hc hk hκ => by
      obtain ⟨hbal, hexp⟩ := hspec hd2 hbi hkiss hπ hc hk hκ
      have hbal_pos : 0 < min ((x.1.toMeasure x.2).measure (Output.cutSet y))
          ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) :=
        lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
      exact ⟨hbal, hexp,
        min_outBoundary_card_le_of_directedVertexExpansion hπ _ hexp hbal_pos⟩⟩)

/-- **General ball graphs in `ℝ^d` (`tDirectedSpectralCut_ballGraph_thm`, `4 ≤ d`,
no ply bound):**
with pure absolute constant `2048` (zero `d`-dependence!), on any bidirected ball-intersection
graph with `∑ deg ≤ 2 m_undir`, `tDirectedSpectralCut` finds a constant-fraction balanced vertex
cut with directed vertex expansion
`≤ 2048 · cutExpansionConst · √(2 + ln(1 + 2 m_undir / n)) · ((2 m_undir + n) / n²)^{1/d} +
cutExpansionConst · δ` and matching vertex out-boundary size in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_ballGraph_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 4 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsBallGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              2048 * cutExpansionConst *
                Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
                ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              (x.1.n : ℝ) *
                (2048 * cutExpansionConst *
                  Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
                  ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
                  cutExpansionConst * x.1.δ)) a :=
  (tDirectedSpectralCut_ballGraph_separator a (tDirectedSpectralCut a)).mono
    (fun x y ⟨hacc, hspec⟩ => ⟨hacc, fun {_} hd4 {_} hbi hball {_} hm_nn hedge hπ hc hk hκ => by
      obtain ⟨hbal, hexp⟩ := hspec hd4 hbi hball hm_nn hedge hπ hc hk hκ
      have hbal_pos : 0 < min ((x.1.toMeasure x.2).measure (Output.cutSet y))
          ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) :=
        lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
      exact ⟨hbal, hexp,
        min_outBoundary_card_le_of_directedVertexExpansion hπ _ hexp hbal_pos⟩⟩)

/-- **General ball graphs in ALL dimensions (`tDirectedSpectralCut_ballGraph_allDim_thm`,
`2 ≤ d`, no ply bound):**
covers `d = 2` (disk graphs), `d = 3`, and all `d ≥ 2` with explicit `√d`-factor separator
bounds (zero hidden `d`-dependent constants) in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_ballGraph_allDim_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        IsBallGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          let s_ball := 6144 * Real.sqrt (d : ℝ) *
            (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              10 * cutExpansionConst *
                Real.sqrt (s_ball *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
              10 * cutExpansionConst *
                Real.sqrt (s_ball *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  tDirectedSpectralCut_ballGraph_allDim_separator a (tDirectedSpectralCut a)

/-- **`k`-nearest-neighbor graphs in `ℝ^d` (`tDirectedSpectralCut_knnGraph_thm`, `2 ≤ d`):**
with pure absolute constant `2560` (zero `d`-dependence!), without being given the geometric
embedding, `k`, or `d`, `tDirectedSpectralCut` finds a constant-fraction balanced vertex cut with
expansion `≤ 2560 · cutExpansionConst · √(2 + ln(1 + 2 k)) · ((k + 1) / n)^{1/d} +
cutExpansionConst · δ` and boundary size
`O(√(1 + ln(1 + 2 k)) · (k + 1)^{1/d} · n^{1 - 1/d} + n δ)` in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_knnGraph_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d k : ℕ}, 2 ≤ d →
        ∀ {Γ : SimpleGraph (Fin x.1.n)},
          IsBidirectedOf x.1.toDigraph Γ → IsKNNGraph d k Γ →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
                (((k : ℝ) + 1) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
                ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (1 : ℝ) / d) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  tDirectedSpectralCut_knnGraph_separator a (tDirectedSpectralCut a)

/-- **`L`-nested mixed ball–sphere graphs in `ℝ^d`
(`tDirectedSpectralCut_mixedBallSphere_nested_thm`, `4 ≤ d`, no ply bound):**
with pure absolute constant `2048` (zero `d`-dependence!), on any bidirected `L`-nested mixed
ball–sphere graph with `∑ deg ≤ 2 m_undir`, `tDirectedSpectralCut` finds a constant-fraction
balanced vertex cut with directed vertex expansion
`≤ 2048 · cutExpansionConst · L^{1/d} · √(2 + ln(1 + 2 m_undir / n)) ·
((2 m_undir + n) / n²)^{1/d} + cutExpansionConst · δ` and matching vertex out-boundary size in
`Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_mixedBallSphere_nested_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d L : ℕ}, 4 ≤ d → 1 ≤ L → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
          {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
          (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
            (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
          HasNestingHeight isBall c r L →
          ∀ {m_undir : ℝ}, 0 ≤ m_undir →
            (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
            (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
            x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
            x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
            3 / (5 * cutBalanceConst) ≤
                min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                  ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
              directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
                2048 * cutExpansionConst * (L : ℝ) ^ ((1 : ℝ) / d) *
                  Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
                  ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
                  cutExpansionConst * x.1.δ ∧
              min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                  ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
                (x.1.n : ℝ) *
                  (2048 * cutExpansionConst * (L : ℝ) ^ ((1 : ℝ) / d) *
                    Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
                    ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
                    cutExpansionConst * x.1.δ)) a :=
  (tDirectedSpectralCut_mixedBallSphere_nested_separator a (tDirectedSpectralCut a)).mono
    (fun x y ⟨hacc, hspec⟩ =>
      ⟨hacc, fun {_ _} hd4 hL {_} hbi {_ _ _} hr hadj hh {_} hm_nn hedge hπ hc hk hκ => by
        obtain ⟨hbal, hexp⟩ := hspec hd4 hL hbi hr hadj hh hm_nn hedge hπ hc hk hκ
        have hbal_pos : 0 < min ((x.1.toMeasure x.2).measure (Output.cutSet y))
            ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) :=
          lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
        exact ⟨hbal, hexp,
          min_outBoundary_card_le_of_directedVertexExpansion hπ _ hexp hbal_pos⟩⟩)

/-- **`L`-nested mixed ball–sphere graphs in ALL dimensions
(`tDirectedSpectralCut_mixedBallSphere_nested_allDim_thm`, `2 ≤ d`, `1 ≤ L`, no ply bound):**
covers `d = 2, 3` as well as `d ≥ 4` with explicit `√d · L^{1/d}` separator bounds (zero hidden
`d`-dependent constants) in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_mixedBallSphere_nested_allDim_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d L : ℕ}, 2 ≤ d → 1 ≤ L → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
          {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
          (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
            (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
          HasNestingHeight isBall c r L →
          ∀ {m_undir : ℝ}, 0 ≤ m_undir →
            (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
            (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
            x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
            x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
            let G := x.1.toDigraph
            let π := x.1.toMeasure x.2
            let S : Finset (Fin x.1.n) := Output.cutSet y
            let s_nest := 6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
              (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
              (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
            3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
              directedVertexExpansion G π S ≤
                10 * cutExpansionConst *
                  Real.sqrt (s_nest *
                    (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
                  cutExpansionConst * x.1.δ ∧
              min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
                10 * cutExpansionConst *
                  Real.sqrt (s_nest *
                    (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
                  cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  tDirectedSpectralCut_mixedBallSphere_nested_allDim_separator a (tDirectedSpectralCut a)

/-- **Unconditional mixed ball–sphere graphs in ALL dimensions
(`tDirectedSpectralCut_mixedBallSphere_unconditional_thm`, `2 ≤ d`, NO nesting bound,
NO ply bound):**
with completely explicit constants (zero hidden `d`-dependence), `tDirectedSpectralCut` yields
a constant-fraction balanced vertex cut on ANY bidirected mixed ball–sphere graph in `ℝ^d`
(`2 ≤ d`) in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_mixedBallSphere_unconditional_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          let D := 2 * m_undir + (x.1.n : ℝ)
          let s_uncond := 12296 *
            ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
              D ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
              (x.1.n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
              (Real.log D + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
            Real.sqrt (d : ℝ) *
              D ^ ((1 : ℝ) / (d : ℝ)) *
              (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              10 * cutExpansionConst *
                Real.sqrt (s_uncond *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
              10 * cutExpansionConst *
                Real.sqrt (s_uncond *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  tDirectedSpectralCut_mixedBallSphere_unconditional_separator a (tDirectedSpectralCut a)

/-- **Unconditional `d ≥ 4` mixed ball–sphere graphs
(`tDirectedSpectralCut_mixedBallSphere_unconditional_d4_thm`, ZERO nesting height `L`, ZERO ply,
ZERO `d`-dependence!):**
on ANY bidirected mixed ball–sphere graph in `ℝ^d` (`4 ≤ d`, `4 ≤ n`) with `∑ deg ≤ 2 m_undir`,
`tDirectedSpectralCut` finds a constant-fraction balanced vertex cut with directed vertex expansion
`≤ 4096 · cutExpansionConst · √(2 + ln(1 + 2 m_undir / n)) · ((2 m_undir + n) / n²)^{1/d}`
`+ cutExpansionConst · δ`
and matching out-boundary size in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_mixedBallSphere_unconditional_d4_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (4 ≤ x.1.n → ∀ {d : ℕ}, 4 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          3 / (5 * cutBalanceConst) ≤
              min ((x.1.toMeasure x.2).measure (Output.cutSet y))
                ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) ∧
            directedVertexExpansion x.1.toDigraph (x.1.toMeasure x.2) (Output.cutSet y) ≤
              4096 * cutExpansionConst *
                Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
                ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
                cutExpansionConst * x.1.δ ∧
            min ((x.1.toDigraph.outBoundary (Output.cutSet y)).card : ℝ)
                ((x.1.toDigraph.outBoundary (Output.cutSet y)ᶜ).card : ℝ) ≤
              (x.1.n : ℝ) *
                (4096 * cutExpansionConst *
                  Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
                  ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
                  cutExpansionConst * x.1.δ))) a :=
  (tDirectedSpectralCut_mixedBallSphere_unconditional_d4_separator a (tDirectedSpectralCut a)).mono
    (fun x y ⟨hacc, hspec⟩ =>
      ⟨hacc, fun hn4 {_} hd4 {_} hbi hmix {_} hm_nn hedge hπ hc hk hκ => by
        obtain ⟨hbal, hexp⟩ := hspec hn4 hd4 hbi hmix hm_nn hedge hπ hc hk hκ
        have hbal_pos : 0 < min ((x.1.toMeasure x.2).measure (Output.cutSet y))
            ((x.1.toMeasure x.2).measure (Output.cutSet y)ᶜ) :=
          lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
        exact ⟨hbal, hexp,
          min_outBoundary_card_le_of_directedVertexExpansion hπ _ hexp hbal_pos⟩⟩)

/-- **Unconditional OPTIMAL mixed ball–sphere graphs in ALL dimensions
(`tDirectedSpectralCut_mixedBallSphere_unconditional_allDim_optimal_thm`, `2 ≤ d`, ZERO `L`,
ZERO ply, ZERO hidden `d`-constants!):**
eliminates nesting height `L` completely from the optimal all-dimension Gaussian great-sphere
separator bound (`s_mix = 49152 √d (2 m + n)^{1/d} n^{1 - 2/d}`) in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_mixedBallSphere_unconditional_allDim_optimal_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          let s_mix := 49152 * Real.sqrt (d : ℝ) *
            (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              10 * cutExpansionConst *
                Real.sqrt (s_mix *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
              10 * cutExpansionConst *
                Real.sqrt (s_mix *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  tDirectedSpectralCut_mixedBallSphere_unconditional_allDim_optimal_separator a
    (tDirectedSpectralCut a)

/-- **Unconditional hollow sphere graphs in ALL dimensions
(`tDirectedSpectralCut_sphereGraph_unconditional_thm`, `2 ≤ d`, NO nesting bound,
NO ply bound):**
specialization of `tDirectedSpectralCut_mixedBallSphere_unconditional_thm` to `IsSphereGraph d Γ`
in `Õ(n + m)` word-RAM time. -/
theorem tDirectedSpectralCut_sphereGraph_unconditional_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        IsSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          let D := 2 * m_undir + (x.1.n : ℝ)
          let s_uncond := 12296 *
            ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
              D ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
              (x.1.n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
              (Real.log D + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
            Real.sqrt (d : ℝ) *
              D ^ ((1 : ℝ) / (d : ℝ)) *
              (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              10 * cutExpansionConst *
                Real.sqrt (s_uncond *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
                cutExpansionConst * x.1.δ ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
              10 * cutExpansionConst *
                Real.sqrt (s_uncond *
                  (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
                cutExpansionConst * (x.1.n : ℝ) * x.1.δ) a :=
  tDirectedSpectralCut_sphereGraph_unconditional_separator a (tDirectedSpectralCut a)

/-! ## Unified metric-rounding & degree-weighted `tSpectralSolve` word-RAM theorems -/

/-- **Hereditary line average-distortion separators via inverse-degree `tSpectralSolve`
(`tSpectralSolve_invDeg_lineAvgDistortion_thm`):**
at exact inverse-degree vertex costs `invDegCost n Γ` and `κ = 5/3`, the embedding returned by
`tSpectralSolve` admits dual vertex lengths `ℓ` with `∑ ℓ ≤ L_ub` together with the unified,
`O(log n)` ball-growing, Rademacher, and padded-decomposition balanced component separators. -/
theorem tSpectralSolve_invDeg_lineAvgDistortion_thm (a : ℕ) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 2) →
        x.1.toCapacities x.2 =
          vertexCostCapacities x.1.toDigraph (invDegCost x.1.n Γ)
            (invDegCost_pos Γ (x.1.toMeasure x.2).pos_n) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {c₀ h_param D : ℝ}, 0 < c₀ → 0 < h_param → 0 < D →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            (∀ i : Fin k, μ i ≤ 2 * (x.1.toMeasure x.2) (ι i)) →
            (Γ.comap ι).Connected →
            let c' : Fin k → ℝ :=
              fun i => invDegCost x.1.n Γ (ι i) * μ i / (x.1.toMeasure x.2) (ι i)
            (∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 2 * (x.1.n : ℝ)) →
            ∃ (ℓ g : Fin k → ℝ),
              (∀ i : Fin k, 0 ≤ ℓ i) ∧
              ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧
              c₀ / (h_param * Real.sqrt (2 * (x.1.n : ℝ))) ≤
                avgVertexDist (Γ.comap ι) μ ℓ ∧
              IsEdgeVertexLip (Γ.comap ι) ℓ g ∧
              avgVertexDist (Γ.comap ι) μ ℓ / D ≤ lineSpread μ g) →
          let π := x.1.toMeasure x.2
          let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
            normalizeEmbed π (Output.embedding y)
          let κ_out : ℝ := 1280 / (3 * x.1.ε)
          let L_ub : ℝ :=
            (6 * D * h_param / c₀ + 2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
              Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
          ∃ ℓ : Fin x.1.n → ℝ,
            (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
            (∀ u v : Fin x.1.n, Γ.Adj u v →
              Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
            (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
            HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
              (1 - 1 / (33554432 * κ_out)) ∧
            HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
              (1 - 1 / (33554432 * κ_out)) ∧
            HasComponentSeparator Γ π
              (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
              (1 - 1 / (33554432 * κ_out)) ∧
            (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
              HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out)))) a :=
  tSpectralSolve_invDeg_lineAvgDistortion_sep a (tSpectralSolve a)

/-- **Ball-graph degree-power separators via `tSpectralSolve` with factor-2 rational
capacities (`tSpectralSolve_ballGraph_degPow_approx_thm`, ALL `2 ≤ d`, `4 ≤ n`,
ZERO `d`-dependence!):**
for ANY factor-2 rational approximation
`cV(v) ∈ [(deg_Γ(v) + 1)^{-2/d}, 2 (deg_Γ(v) + 1)^{-2/d}]`
(covering `d = 2` disk graphs, `d = 3` 3D ball graphs, and all `d ≥ 2`), `tSpectralSolve` yields
dual vertex lengths `ℓ` with
`∑ ℓ ≤ (4096 n^{1 - 2/d} + 2 √δ n^{1/2 - 1/d}) · (∑ (deg + 1))^{1/d}` and the unified,
ball-growing, Rademacher, and padded-decomposition balanced component separators. -/
theorem tSpectralSolve_ballGraph_degPow_approx_thm (a : ℕ) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {d : ℕ}, 4 ≤ x.1.n → 2 ≤ d →
        ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
          IsBallGraph d Γ →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          ∀ {cV : Fin x.1.n → ℝ} (hcV : ∀ v : Fin x.1.n, 0 < cV v),
            (∀ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ cV v) →
            (∀ v : Fin x.1.n, cV v ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)) →
            x.1.toCapacities x.2 = vertexCostCapacities x.1.toDigraph cV hcV →
            x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
            let π := x.1.toMeasure x.2
            let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
              normalizeEmbed π (Output.embedding y)
            let κ_out : ℝ := 1280 / (3 * x.1.ε)
            let L_ub : ℝ :=
              (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
                2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
                (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
            ∃ ℓ : Fin x.1.n → ℝ,
              (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
              (∀ u v : Fin x.1.n, Γ.Adj u v →
              Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
              (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
              HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
                (1 - 1 / (33554432 * κ_out)) ∧
              HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
                (1 - 1 / (33554432 * κ_out)) ∧
              HasComponentSeparator Γ π
                (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
                (1 - 1 / (33554432 * κ_out)) ∧
              (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
                HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out)))) a :=
  tSpectralSolve_ballGraph_degPow_approx_sep a (tSpectralSolve a)

/-- **Ball-graph degree-power separators via `tSpectralSolve` at exact capacities
(`tSpectralSolve_ballGraph_degPow_thm`, ALL `2 ≤ d`, `4 ≤ n`, ZERO `d`-dependence!):**
exact `(deg_Γ(v) + 1)^{-2/d}` specialization of `tSpectralSolve_ballGraph_degPow_approx_thm`. -/
theorem tSpectralSolve_ballGraph_degPow_thm (a : ℕ) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {d : ℕ}, 4 ≤ x.1.n → 2 ≤ d →
        ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
          IsBallGraph d Γ →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.toCapacities x.2 =
            vertexCostCapacities x.1.toDigraph
              (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d))
              (fun v => Real.rpow_pos_of_pos (by positivity) _) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          let π := x.1.toMeasure x.2
          let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
            normalizeEmbed π (Output.embedding y)
          let κ_out : ℝ := 1280 / (3 * x.1.ε)
          let L_ub : ℝ :=
            (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
              2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
          ∃ ℓ : Fin x.1.n → ℝ,
            (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
            (∀ u v : Fin x.1.n, Γ.Adj u v →
              Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
            (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
            HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
              (1 - 1 / (33554432 * κ_out)) ∧
            HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
              (1 - 1 / (33554432 * κ_out)) ∧
            HasComponentSeparator Γ π
              (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
              (1 - 1 / (33554432 * κ_out)) ∧
            (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
              HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out)))) a :=
  tSpectralSolve_ballGraph_degPow_sep a (tSpectralSolve a)

/-- **`L`-nested mixed ball–sphere degree-power separators via `tSpectralSolve` with factor-2
rational capacities (`tSpectralSolve_mixedBallSphere_nested_degPow_approx_thm`, ALL `2 ≤ d`,
`4 ≤ n`, `1 ≤ L`, ZERO `d`-dependence!):**
for ANY factor-2 rational approximation
`cV(v) ∈ [(deg_Γ(v) + 1)^{-2/d}, 2 (deg_Γ(v) + 1)^{-2/d}]`, `tSpectralSolve` yields dual vertex
lengths `ℓ` with
`∑ ℓ ≤ (4096 L^{1/d} n^{1 - 2/d} + 2 √δ n^{1/2 - 1/d}) · (∑ (deg + 1))^{1/d}` together with
the unified, ball-growing, Rademacher, and padded-decomposition balanced component separators. -/
theorem tSpectralSolve_mixedBallSphere_nested_degPow_approx_thm (a : ℕ) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {d L : ℕ}, 4 ≤ x.1.n → 2 ≤ d → 1 ≤ L →
        ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
          ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
            {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
            (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
              (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
            HasNestingHeight isBall c r L →
            (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
            ∀ {cV : Fin x.1.n → ℝ} (hcV : ∀ v : Fin x.1.n, 0 < cV v),
              (∀ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ cV v) →
              (∀ v : Fin x.1.n, cV v ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)) →
              x.1.toCapacities x.2 = vertexCostCapacities x.1.toDigraph cV hcV →
              x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
              let π := x.1.toMeasure x.2
              let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
                normalizeEmbed π (Output.embedding y)
              let κ_out : ℝ := 1280 / (3 * x.1.ε)
              let L_ub : ℝ :=
                (4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
                  2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
                  (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
              ∃ ℓ : Fin x.1.n → ℝ,
                (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
                (∀ u v : Fin x.1.n, Γ.Adj u v →
                  Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
                (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
                HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
                  (1 - 1 / (33554432 * κ_out)) ∧
                HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
                  (1 - 1 / (33554432 * κ_out)) ∧
                HasComponentSeparator Γ π
                  (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
                  (1 - 1 / (33554432 * κ_out)) ∧
                (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
                  HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out)))) a :=
  tSpectralSolve_mixedBallSphere_nested_degPow_approx_sep a (tSpectralSolve a)

/-- **`L`-nested mixed ball–sphere degree-power separators via `tSpectralSolve` at exact
capacities (`tSpectralSolve_mixedBallSphere_nested_degPow_thm`, ALL `2 ≤ d`, `4 ≤ n`,
`1 ≤ L`, ZERO `d`-dependence!):**
exact `(deg_Γ(v) + 1)^{-2/d}` specialization of
`tSpectralSolve_mixedBallSphere_nested_degPow_approx_thm`. -/
theorem tSpectralSolve_mixedBallSphere_nested_degPow_thm (a : ℕ) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {d L : ℕ}, 4 ≤ x.1.n → 2 ≤ d → 1 ≤ L →
        ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
          ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
            {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
            (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
              (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
            HasNestingHeight isBall c r L →
            (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
            x.1.toCapacities x.2 =
              vertexCostCapacities x.1.toDigraph
                (fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d))
                (fun v => Real.rpow_pos_of_pos (by positivity) _) →
            x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
            let π := x.1.toMeasure x.2
            let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
              normalizeEmbed π (Output.embedding y)
            let κ_out : ℝ := 1280 / (3 * x.1.ε)
            let L_ub : ℝ :=
              (4096 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
                2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
                (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
            ∃ ℓ : Fin x.1.n → ℝ,
              (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
              (∀ u v : Fin x.1.n, Γ.Adj u v →
                Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
              (∑ v : Fin x.1.n, ℓ v ≤ L_ub) ∧
              HasComponentSeparator Γ π (unifiedRoundingParam Γ π ℓ κ_out)
                (1 - 1 / (33554432 * κ_out)) ∧
              HasComponentSeparator Γ π (16 * Real.log ((x.1.n : ℝ) + 1) * L_ub)
                (1 - 1 / (33554432 * κ_out)) ∧
              HasComponentSeparator Γ π
                (196608 * (Real.sqrt (Real.log (2 + (x.1.n : ℝ))) + Real.sqrt κ_out) * L_ub)
                (1 - 1 / (33554432 * κ_out)) ∧
              (∀ β : ℝ, HasPaddedVertexDecomp Γ ℓ (1 / 8) β →
                HasComponentSeparator Γ π (8 * max 1 β * L_ub) (1 - 1 / (8 * κ_out)))) a :=
  tSpectralSolve_mixedBallSphere_nested_degPow_sep a (tSpectralSolve a)

/-- **Optimal cut-or-cluster separator for `K_h^{(1)}`-induced-minor-free graphs via
`tSpectralSolve` (`tSpectralSolve_kSubdivInducedMinorFree_optimal_thm`):**
at inverse-degree vertex costs `invDegCost n Γ` and `κ = 5/3`, assuming hereditary
average-distortion-`D` line embeddings and a cut-or-cluster oracle `HasCutOrCluster Γ h C_cc`,
`tSpectralSolve` witnesses a balanced component separator of size
`max 4 C_cc · (ln(h + 1) + 1) · L_ub` with
`L_ub = (1200 D h + 2 √(δ / n)) √(∑ (deg + 1))`. -/
theorem tSpectralSolve_kSubdivInducedMinorFree_optimal_thm (a : ℕ) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 4) →
        x.1.toCapacities x.2 =
          vertexCostCapacities x.1.toDigraph (invDegCost x.1.n Γ)
            (invDegCost_pos Γ (x.1.toMeasure x.2).pos_n) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h_minor : ℕ}, 2 ≤ h_minor → IsKSubdivInducedMinorFree h_minor Γ →
        ∀ {D : ℝ}, 0 < D → HasHereditaryLineAvgDistortion Γ D →
        ∀ {C_cc : ℝ}, HasCutOrCluster Γ h_minor C_cc →
        let π := x.1.toMeasure x.2
        let κ_out : ℝ := 1280 / (3 * x.1.ε)
        let L_ub : ℝ :=
          (1200 * D * (h_minor : ℝ) + 2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
            Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
        HasComponentSeparator Γ π
          (max 4 C_cc * (Real.log ((h_minor : ℝ) + 1) + 1) * L_ub)
          (1 - 1 / (8 * κ_out))) a :=
  tSpectralSolve_kSubdivInducedMinorFree_optimal_sep a (tSpectralSolve a)

/-- **Unconditional dual vertex lengths for ARBITRARY `H`-induced-minor-free graphs via
`tSpectralSolve` (`tSpectralSolve_inducedMinorFree_dualLengths_thm`, ZERO line-embedding
assumption!):**
from `IsInducedMinorFree H Γ` ALONE (for ANY finite graph `H : SimpleGraph (Fin h_minor)`),
`tSpectralSolve` at inverse-degree costs returns a `(5 / 3)`-balanced embedding admitting
edge-Lipschitz dual lengths `ℓ` of total weight
`O(√(|V(H)| + |E(H)| + 1) · log(|V(H)| + |E(H)| + 2) · √(2 m + n))` in `Õ(n + m)` time. -/
theorem tSpectralSolve_inducedMinorFree_dualLengths_thm (a : ℕ) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 4) →
        x.1.toCapacities x.2 =
          vertexCostCapacities x.1.toDigraph (invDegCost x.1.n Γ)
            (invDegCost_pos Γ (x.1.toMeasure x.2).pos_n) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h_minor : ℕ} {H : SimpleGraph (Fin h_minor)} [DecidableRel H.Adj],
          IsInducedMinorFree H Γ →
          let π := x.1.toMeasure x.2
          let f : Fin x.1.n → Fin (Output.embedDim y) → ℝ :=
            normalizeEmbed π (Output.embedding y)
          let D : ℝ :=
            1536 * Real.log (4 * max (h_minor : ℝ) (max (H.edgeFinset.card : ℝ) 2))
          let L_ub : ℝ :=
            (600 * D * Real.sqrt ((h_minor : ℝ) + (H.edgeFinset.card : ℝ) + 1) +
                2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
              Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
          ∃ ℓ : Fin x.1.n → ℝ,
            (∀ v : Fin x.1.n, 0 ≤ ℓ v) ∧
            (∀ u v : Fin x.1.n, Γ.Adj u v → Real.sqrt (sqDist f u v) ≤ (ℓ u + ℓ v) / 2) ∧
            ∑ v : Fin x.1.n, ℓ v ≤ L_ub) a :=
  tSpectralSolve_inducedMinorFree_dualLengths a (tSpectralSolve a)

/-- **Unconditional optimal separator for connected ARBITRARY `H`-induced-minor-free graphs
via `tSpectralSolve` (`tSpectralSolve_inducedMinorFree_unconditional_sep_thm`, ZERO
`HasCutOrCluster`, ZERO `HasHereditaryLineAvgDistortion`!):**
from `IsInducedMinorFree H Γ` ALONE, `tSpectralSolve` witnesses a
`(1 - 1 / (8 * κ_out))`-component separator of exact size
`O(√(|V(H)| + |E(H)| + 1) · log²(|V(H)| + |E(H)| + 2) · √(2 m + n))` in `Õ(n + m)` time. -/
theorem tSpectralSolve_inducedMinorFree_unconditional_sep_thm (a : ℕ) :
    SolvesNearLinearMC SpectralSolveInput (fun x y =>
      SpectralSolveInput.accepts x y ∧
      ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf x.1.toDigraph Γ →
        Γ.Connected →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 4) →
        x.1.toCapacities x.2 =
          vertexCostCapacities x.1.toDigraph (invDegCost x.1.n Γ)
            (invDegCost_pos Γ (x.1.toMeasure x.2).pos_n) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        ∀ {h_minor : ℕ} {H : SimpleGraph (Fin h_minor)} [DecidableRel H.Adj],
          IsInducedMinorFree H Γ →
          let π := x.1.toMeasure x.2
          let κ_out : ℝ := 1280 / (3 * x.1.ε)
          let logM : ℝ := Real.log (4 * max (h_minor : ℝ) (max (H.edgeFinset.card : ℝ) 2))
          let L_ub : ℝ :=
            (921600 * logM * Real.sqrt ((h_minor : ℝ) + (H.edgeFinset.card : ℝ) + 1) +
                2 * Real.sqrt (x.1.δ / (x.1.n : ℝ))) *
              Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))
          HasComponentSeparator Γ π (192 * logM * L_ub) (1 - 1 / (8 * κ_out))) a :=
  tSpectralSolve_inducedMinorFree_unconditional_sep a (tSpectralSolve a)

/-! ## Dual-cost, degree-sign rounding, `T_a` potential & unified near-linear word-RAM theorems -/

export BlockFlow.Word.DirectedSpectral (
  UnifiedVertexCutData
  UnifiedVertexCutInput
  DegreeSignRoundData
  DegreeSignRoundInput
  gammaInfty_le_four_minExpansion
  directed_cheeger_vertex_twoSided
  directed_cheeger_edge_twoSided
)

/-- **Degree-sign near-linear vertex-separator rounding (`tDegreeSignRound_thm`):**
rounds any valid `k`-dimensional embedding with rational vertex lengths `ℓ` on a bidirected
simple graph `Γ` into a balanced vertex separator `(A, B, S)` of size
`≤ 1536 * ∑_u min(1, √(ln(2 deg_≤(u) + 2)) * ℓ(u))` in genuine `Õ((n + m) · k)` Word-RAM time. -/
theorem tDegreeSignRound_thm (a : ℕ) :
    SolvesNearLinearMC DegreeSignRoundInput
      BlockFlow.Word.DirectedSpectral.DegreeSignRoundInput.accepts a :=
  BlockFlow.Word.DirectedSpectral.tDegreeSignRound a

/-- **Genuine `Õ(n + m)` Word-RAM solver for the `T_a(g)` potential functional
(`tMinCostDual_Ta_potential_nearLinear_thm`):**
running `tMinCostDual` on any grounded `MinCostInput` instance for `(Γ, π, ℓ, a, g)` computes
a flow and clipped dual potential `h ∈ [-1, 1]^n` approximating `TaFunc Γ π ℓ a g` with
controlled edge violations in Las Vegas `Õ(n + m)` Word-RAM time. -/
theorem tMinCostDual_Ta_potential_nearLinear_thm (a_param : ℕ) :
    SolvesNearLinear MinCostInput (fun x y =>
      MinCostInput.acceptsDual x y ∧
      ∀ {n : ℕ} {Γ : SimpleGraph (Fin n)} (π : ProbMeasure n) {ℓ : Fin n → ℝ}
        (_hℓ : ∀ v, 0 ≤ ℓ v) {a : ℝ} (_ha : 0 < a) (g : Fin n → ℝ)
        {U_cap : ℝ} (_hU_pos : 0 < U_cap) (_hU_ge : ∑ v : Fin n, π v * |g v| ≤ U_cap)
        (hx : IsGroundedTaMinCost Γ π ℓ a g U_cap x),
        let idxLast : Fin x.1.n := ⟨n, by have := hx.hn; omega⟩
        let idxV : Fin n → Fin x.1.n := fun v => ⟨v.val, by have := hx.hn; omega⟩
        let p0 : ℝ := y.price idxLast
        let h : Fin n → ℝ := fun v => max (-1) (min 1 (y.price (idxV v) - p0))
        let viol : Fin x.1.m → ℝ := fun e =>
          max 0 (y.price (x.1.head e) - y.price (x.1.tail e) - (x.1.cost e : ℝ) / x.1.U)
        TaFunc Γ π ℓ a g ≤ x.1.shiftedCost y.flow ∧
        (∀ v : Fin n, -1 ≤ h v ∧ h v ≤ 1) ∧
        (TaFunc Γ π ℓ a g - x.1.δ) / (1 + x.1.ε) ≤ ∑ v : Fin n, π v * g v * h v ∧
        (∀ u w : Fin n, Γ.Adj u w →
          ∃ e : Fin x.1.m, |h w - h u| ≤ (ℓ u + ℓ w) / (2 * a) + viol e ∧
            ((x.1.tail e = idxV u ∧ x.1.head e = idxV w) ∨
              (x.1.tail e = idxV w ∧ x.1.head e = idxV u))) ∧
        (0 ≤ minCostDual x y.price →
          (U_cap - ∑ v : Fin n, π v * |g v|) * ∑ e : Fin x.1.m, viol e ≤
            ∑ v : Fin n, π v * |g v|)) a_param :=
  tMinCostDual_Ta_potential_nearLinear a_param

/-- **Dual-cost near-linear spectral cut (`tDualCostSpectralCut`):**
genuine `Õ(n + m)` Monte Carlo word-RAM algorithm solving `γ_κ` at arbitrary caller-supplied
vertex costs `c_V` and rounding at exact uniform vertex capacities `vertexCapacities G π`,
yielding explicit uniform directed vertex expansion controlled by `√((γ_κ + δ) ∑ (U / cVNum))`. -/
theorem tDualCostSpectralCut (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput
      BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual a :=
  BlockFlow.Word.DirectedSpectral.tDualCostSpectralCut a

/-- **Dual-cost `Õ(n + m)` vertex cut for `K_h^{(1)}`-induced-minor-free graphs
(`tDualCostSpectralCut_kSubdivInducedMinorFree_thm`):**
at any factor-2 rational inverse-degree vertex costs, returns a constant-fraction balanced
vertex cut with out-boundary size `O(D h √(log(m + 2)) √(2 m + n) + n δ)` in `Õ(n + m)`
word-RAM time. -/
theorem tDualCostSpectralCut_kSubdivInducedMinorFree_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        (∀ v : Fin x.1.n, 0 < x.1.cVNum v) →
        (∀ e : Fin x.1.m, x.1.cENum e = 0) →
        (∀ v : Fin x.1.n,
          1 / (2 * ((deg Γ v : ℝ) + 1)) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ)) →
        (∀ v : Fin x.1.n,
          (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1)) →
        ∀ {h : ℕ}, 2 ≤ h → IsKSubdivInducedMinorFree h Γ →
        ∀ {D : ℝ}, 0 < D → HasHereditaryLineAvgDistortion Γ D →
        let G := x.1.toDigraph
        let π := x.1.toMeasure x.2
        let S : Finset (Fin x.1.n) := Output.cutSet y
        3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
          directedVertexExpansion G π S ≤
            64 * (dualSignEdgeFactor x.1.m (2560 / 3) *
              Real.sqrt (6 * (640000 * D ^ 2 * (h : ℝ) ^ 2 + x.1.δ) *
                ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) / (x.1.n : ℝ)) + 64 * x.1.δ ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            64 * dualSignEdgeFactor x.1.m (2560 / 3) *
              Real.sqrt (6 * (640000 * D ^ 2 * (h : ℝ) ^ 2 + x.1.δ) *
                ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) + 64 * (x.1.n : ℝ) * x.1.δ)) a :=
  BlockFlow.Word.DirectedSpectral.tDualCostSpectralCut_kSubdivInducedMinorFree a

/-- **Dual-cost `Õ(n + m)` vertex cut for ALL `d ≥ 2` ball graphs
(`tDualCostSpectralCut_ballGraph_degPow_approx_thm`, NO ply bound, ZERO `d`-dependence!):**
at any factor-2 rational approximation to `(deg_Γ(v) + 1)^{-2/d}`, returns a constant-fraction
balanced vertex cut with out-boundary size
`O(√(log(m + 2)) · n^{1 - 2/d} (2 m + n)^{1/d} + n δ)` in `Õ(n + m)` word-RAM time. -/
theorem tDualCostSpectralCut_ballGraph_degPow_approx_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      (4 ≤ x.1.n → ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsBallGraph d Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        (∀ v : Fin x.1.n, 0 < x.1.cVNum v) →
        (∀ e : Fin x.1.m, x.1.cENum e = 0) →
        (∀ v : Fin x.1.n,
          ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ)) →
        (∀ v : Fin x.1.n,
          (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)) →
        let G := x.1.toDigraph
        let π := x.1.toMeasure x.2
        let S : Finset (Fin x.1.n) := Output.cutSet y
        let M_ball : ℝ :=
          (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
            2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
            (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
        3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
          directedVertexExpansion G π S ≤
            64 * (dualSignEdgeFactor x.1.m (2560 / 3) * M_ball / (x.1.n : ℝ)) + 64 * x.1.δ ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            64 * dualSignEdgeFactor x.1.m (2560 / 3) * M_ball + 64 * (x.1.n : ℝ) * x.1.δ)) a :=
  BlockFlow.Word.DirectedSpectral.tDualCostSpectralCut_ballGraph_degPow_approx a

/-- **Dual-cost `Õ(n + m)` vertex cut for ALL `d ≥ 2`, `L`-nested mixed ball–sphere graphs
(`tDualCostSpectralCut_mixedBallSphere_nested_degPow_approx_thm`, NO ply, ZERO `d`-dep!):**
at any factor-2 rational approximation to `(deg_Γ(v) + 1)^{-2/d}`, returns a constant-fraction
balanced vertex cut with out-boundary size
`O(√(log(m + 2)) · L^{1/d} n^{1 - 2/d} (2 m + n)^{1/d} + n δ)` in `Õ(n + m)` word-RAM time. -/
theorem tDualCostSpectralCut_mixedBallSphere_nested_degPow_approx_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      (4 ≤ x.1.n → ∀ {d L : ℕ}, 2 ≤ d → 1 ≤ L → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
          {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
          (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
            (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
          HasNestingHeight isBall c r L →
          (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
          x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
          (∀ v : Fin x.1.n, 0 < x.1.cVNum v) →
          (∀ e : Fin x.1.m, x.1.cENum e = 0) →
          (∀ v : Fin x.1.n,
            ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ)) →
          (∀ v : Fin x.1.n,
            (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)) →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          let M_mix : ℝ :=
            (3072 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
              2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              64 * (dualSignEdgeFactor x.1.m (2560 / 3) * M_mix / (x.1.n : ℝ)) +
                64 * x.1.δ ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
              64 * dualSignEdgeFactor x.1.m (2560 / 3) * M_mix +
                64 * (x.1.n : ℝ) * x.1.δ)) a :=
  BlockFlow.Word.DirectedSpectral.tDualCostSpectralCut_mixedBallSphere_nested_degPow_approx a

/-- **Dual-cost `Õ(n + m)` vertex cut for generic hereditary line-average-distortion classes
(`tDualCostSpectralCut_lineAvgDistortion_thm`):**
not restricted to induced-minor-free graphs; at any factor-2 rational inverse-degree costs,
returns a constant-fraction balanced vertex cut with out-boundary size
`O((D / Δ₀) √(log(m + 2)) √(2 m + n) + n δ)` in `Õ(n + m)` word-RAM time. -/
theorem tDualCostSpectralCut_lineAvgDistortion_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        (∀ v : Fin x.1.n, 0 < x.1.cVNum v) →
        (∀ e : Fin x.1.m, x.1.cENum e = 0) →
        (∀ v : Fin x.1.n,
          1 / (2 * ((deg Γ v : ℝ) + 1)) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ)) →
        (∀ v : Fin x.1.n,
          (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1)) →
        ∀ {Δ₀ D : ℝ}, 0 < Δ₀ → 0 < D →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k) (c' : Fin k → ℝ),
            2 ≤ k → (Γ.comap ι).Connected → (∀ i : Fin k, μ i ≤ 1 / 2) →
            (∀ i : Fin k, 0 < c' i) → (∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 4) →
            ∃ ℓ : Fin k → ℝ, (∀ i : Fin k, 0 ≤ ℓ i) ∧
              ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧ Δ₀ ≤ avgVertexDist (Γ.comap ι) μ ℓ) →
          HasHereditaryLineAvgDistortion Γ D →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              64 * (dualSignEdgeFactor x.1.m (2560 / 3) *
                Real.sqrt (6 * (4 * D ^ 2 / Δ₀ ^ 2 + x.1.δ) *
                  ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) / (x.1.n : ℝ)) + 64 * x.1.δ ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
              64 * dualSignEdgeFactor x.1.m (2560 / 3) *
                Real.sqrt (6 * (4 * D ^ 2 / Δ₀ ^ 2 + x.1.δ) *
                  ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) + 64 * (x.1.n : ℝ) * x.1.δ)) a :=
  BlockFlow.Word.DirectedSpectral.tDualCostSpectralCut_lineAvgDistortion a

/-- **Dual-cost `Õ(n + m)` vertex cut for arbitrary 3D mixed ball–sphere graphs at inverse-degree
costs (`tDualCostSpectralCut_mixedBallSphere3_unconditional_invDeg_thm`, ZERO `L`, ZERO ply!):**
achieves `Õ((2 m + n)^{2/3})` = optimal `Õ(n^{2/3})` on sparse 3D mixed ball–sphere graphs. -/
theorem tDualCostSpectralCut_mixedBallSphere3_unconditional_invDeg_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsMixedBallSphereGraph 3 Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        (∀ v : Fin x.1.n, 0 < x.1.cVNum v) →
        (∀ e : Fin x.1.m, x.1.cENum e = 0) →
        (∀ v : Fin x.1.n, 1 / ((deg Γ v : ℝ) + 1) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ)) →
        (∀ v : Fin x.1.n, (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1)) →
        let G := x.1.toDigraph
        let π := x.1.toMeasure x.2
        let S : Finset (Fin x.1.n) := Output.cutSet y
        let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
        let M3 : ℝ := 16384 * D ^ ((2 : ℝ) / 3) + 2 * Real.sqrt x.1.δ * Real.sqrt D
        3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
          directedVertexExpansion G π S ≤
            64 * (dualSignEdgeFactor x.1.m (2560 / 3) * M3 / (x.1.n : ℝ)) + 64 * x.1.δ ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            64 * dualSignEdgeFactor x.1.m (2560 / 3) * M3 + 64 * (x.1.n : ℝ) * x.1.δ)) a :=
  BlockFlow.Word.DirectedSpectral.tDualCostSpectralCut_mixedBallSphere3_unconditional_invDeg a

/-- **Dual-cost `Õ(n + m)` vertex cut for arbitrary 3D mixed ball–sphere graphs at
`(deg + 1)^{-2/3}` costs (`tDualCostSpectralCut_mixedBallSphere3_unconditional_twoThirds_thm`,
ZERO `L`, ZERO ply!):**
achieves `Õ((2 m + n)^{25/48} n^{1/6})`. -/
theorem tDualCostSpectralCut_mixedBallSphere3_unconditional_twoThirds_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsMixedBallSphereGraph 3 Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        (∀ v : Fin x.1.n, 0 < x.1.cVNum v) →
        (∀ e : Fin x.1.m, x.1.cENum e = 0) →
        (∀ v : Fin x.1.n,
          ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ)) →
        (∀ v : Fin x.1.n,
          (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3)) →
        let G := x.1.toDigraph
        let π := x.1.toMeasure x.2
        let S : Finset (Fin x.1.n) := Output.cutSet y
        let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
        let M3' : ℝ :=
          (16384 * D ^ ((25 : ℝ) / 48) + 2 * Real.sqrt x.1.δ * D ^ ((1 : ℝ) / 3)) *
            (x.1.n : ℝ) ^ ((1 : ℝ) / 6)
        3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
          directedVertexExpansion G π S ≤
            64 * (dualSignEdgeFactor x.1.m (2560 / 3) * M3' / (x.1.n : ℝ)) + 64 * x.1.δ ∧
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            64 * dualSignEdgeFactor x.1.m (2560 / 3) * M3' + 64 * (x.1.n : ℝ) * x.1.δ)) a :=
  BlockFlow.Word.DirectedSpectral.tDualCostSpectralCut_mixedBallSphere3_unconditional_twoThirds a

/-- **Unconditional dual-cost `Õ(n + m)` vertex cut for ARBITRARY `H`-induced-minor-free graphs
(`tDualCostSpectralCut_inducedMinorFree_unconditional_thm`, ZERO line-embedding assumption!):**
at factor-2 rational inverse-degree costs, achieves
`O(√(|V(H)| + |E(H)| + 1) · log(|V(H)| + |E(H)| + 2) · √(log(m + 2)) · √(2 m + n) + n δ)`
in genuine `Õ(n + m)` word-RAM time. -/
theorem tDualCostSpectralCut_inducedMinorFree_unconditional_thm (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        (∀ v : Fin x.1.n, 0 < x.1.cVNum v) →
        (∀ e : Fin x.1.m, x.1.cENum e = 0) →
        (∀ v : Fin x.1.n,
          1 / (2 * ((deg Γ v : ℝ) + 1)) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ)) →
        (∀ v : Fin x.1.n,
          (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1)) →
        ∀ {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj],
          IsInducedMinorFree H Γ →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          let D_H : ℝ := 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              64 * (dualSignEdgeFactor x.1.m (2560 / 3) *
                Real.sqrt (6 * (160000 * D_H ^ 2 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) +
                  x.1.δ) * ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) / (x.1.n : ℝ)) + 64 * x.1.δ ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
              64 * dualSignEdgeFactor x.1.m (2560 / 3) *
                Real.sqrt (6 * (160000 * D_H ^ 2 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) +
                  x.1.δ) * ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) + 64 * (x.1.n : ℝ) * x.1.δ)) a :=
  BlockFlow.Word.DirectedSpectral.tDualCostSpectralCut_inducedMinorFree_unconditional a

/-- **Parameter-free unified near-linear vertex cut (`tUnifiedVertexCut`):**
genuine `Õ(n + m)` Monte Carlo word-RAM algorithm taking ONLY `(n, m, U, delta, tail, head)`
(no capacities and no graph parameters), running both uniform-capacity and inverse-degree
dual-cost spectral cuts internally and returning a balanced vertex cut whose out-boundary size
is simultaneously `≤` both. -/
theorem tUnifiedVertexCut (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut a

/-- **Parameter-free simultaneous balanced vertex cut master theorem
(`tUnifiedVertexCut_simultaneous_thm`):**
ONE compiled `Õ(n + m)` Monte Carlo word-RAM algorithm (`tUnifiedVertexCut a`) taking ONLY
`(n, m, U, delta, tail, head)` simultaneously achieves explicit balanced vertex out-boundary
bounds across ALL fifteen structural and geometric graph classes: forests, planar graphs,
bounded genus `g`, `K_h`-minor-free graphs, `p`-ply ball graphs, `k`-NN graphs, general sparse
ball graphs (`4 ≤ d`), `L`-nested mixed ball–sphere graphs (`4 ≤ d`), unconditional arbitrary
mixed ball–sphere / hollow sphere graphs (`2 ≤ d`), `K_h^{(1)}`-induced-minor-free graphs with
hereditary average-distortion-`D` line embeddings, hereditary-`s`-separable sparse graphs,
kissing sphere graphs (`2 ≤ d`), general ball graphs in ALL `2 ≤ d`, `L`-nested mixed
ball–sphere graphs in ALL `2 ≤ d`, and generic hereditary average-distortion-`D`
line-embeddable classes. -/
theorem tUnifiedVertexCut_simultaneous_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      let δ : ℝ := x.1.δEff
      let bdry : ℝ := min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ)
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf G Γ → Γ.IsAcyclic →
        bdry ≤ 16 * cutExpansionConst * Real.sqrt (x.1.n : ℝ) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf G Γ →
        ∀ {C_p : ℝ}, 1 ≤ C_p →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) →
          HasMinorClosedCostWeightedSeparator Γ C_p →
          bdry ≤ 7 * cutExpansionConst *
            Real.sqrt (minorFreeEigenConst * C_p ^ 2 * Real.log (2 + C_p) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf G Γ →
        ∀ {g C_g : ℝ}, 1 ≤ g → g ≤ (x.1.n : ℝ) → 1 ≤ C_g →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) + 12 * g →
          HasMinorClosedCostWeightedSeparator Γ (C_g * Real.sqrt g) →
          bdry ≤ 7 * cutExpansionConst * C_g *
            Real.sqrt (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf G Γ →
        ∀ {h_cl C_e C₁ : ℝ}, 3 ≤ h_cl → 1 ≤ C_e → 1 ≤ C₁ →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
            2 * C_e * h_cl * Real.sqrt (Real.log h_cl) * (x.1.n : ℝ) →
          HasMinorClosedCostWeightedSeparator Γ (C₁ * h_cl) →
          let C_lam : ℝ := 3 * minorFreeEigenConst * C₁ ^ 2 * (1 + Real.log C₁)
          bdry ≤ 4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
            (h_cl * Real.log h_cl * Real.sqrt (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (∀ {d p : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsPlyBallGraph d p Γ →
        bdry ≤ 2048 * cutExpansionConst *
          Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
          ((p : ℝ) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (∀ {d k : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsKNNGraph d k Γ →
        bdry ≤ 2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
          ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (1 : ℝ) / d) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (∀ {d : ℕ}, 4 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsBallGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          bdry ≤ 2048 * cutExpansionConst *
            Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
            ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (∀ {d L : ℕ}, 4 ≤ d → 1 ≤ L → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ →
        ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
          {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
          (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
            (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
          HasNestingHeight isBall c r L →
          ∀ {m_undir : ℝ}, 0 ≤ m_undir →
            (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
            bdry ≤ 2048 * cutExpansionConst * (L : ℝ) ^ ((1 : ℝ) / d) *
              Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
              ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
              cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          let D_m := 2 * m_undir + (x.1.n : ℝ)
          let s_uncond := 12296 *
            ((d : ℝ) ^ ((d : ℝ) / (2 * ((d : ℝ) + 1))) *
              D_m ^ ((2 : ℝ) / ((d : ℝ) + 1)) *
              (x.1.n : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) + 1)) *
              (Real.log D_m + 1) ^ ((1 : ℝ) / ((d : ℝ) + 1)) +
            Real.sqrt (d : ℝ) *
              D_m ^ ((1 : ℝ) / (d : ℝ)) *
              (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ)))
          bdry ≤ 10 * cutExpansionConst *
            Real.sqrt (s_uncond *
              (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {h_minor : ℕ}, 2 ≤ h_minor → IsKSubdivInducedMinorFree h_minor Γ →
        ∀ {D : ℝ}, 0 < D → HasHereditaryLineAvgDistortion Γ D →
        bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          Real.sqrt (6 * (640000 * D ^ 2 * (h_minor : ℝ) ^ 2 + δ) *
            ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) + 64 * (x.1.n : ℝ) * δ) ∧
      (∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf G Γ →
        ∀ {d_avg s : ℝ}, 0 ≤ d_avg → 0 ≤ s →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * d_avg * (x.1.n : ℝ) →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            HasComponentSeparator (Γ.comap ι) μ s (2 / 3)) →
          bdry ≤ 14 * cutExpansionConst *
            Real.sqrt (s * (1 + Real.log (1 + 2 * d_avg)) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsKissingSphereGraph d Γ →
        bdry ≤ 2048 * cutExpansionConst * Real.sqrt (4 + (d : ℝ) * Real.log 3) *
          (x.1.n : ℝ) / (x.1.n : ℝ) ^ ((1 : ℝ) / d) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsBallGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          let s_ball := 6144 * Real.sqrt (d : ℝ) *
            (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
          bdry ≤ 10 * cutExpansionConst *
            Real.sqrt (s_ball *
              (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (∀ {d L : ℕ}, 2 ≤ d → 1 ≤ L → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ →
        ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
          {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
          (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
            (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
          HasNestingHeight isBall c r L →
          ∀ {m_undir : ℝ}, 0 ≤ m_undir →
            (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
            let s_nest := 6144 * Real.sqrt (d : ℝ) * (L : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
              (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
              (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
            bdry ≤ 10 * cutExpansionConst *
              Real.sqrt (s_nest *
                (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
              cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {Δ₀ D : ℝ}, 0 < Δ₀ → 0 < D →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k) (c' : Fin k → ℝ),
            2 ≤ k → (Γ.comap ι).Connected → (∀ i : Fin k, μ i ≤ 1 / 2) →
            (∀ i : Fin k, 0 < c' i) → (∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 4) →
            ∃ ℓ : Fin k → ℝ, (∀ i : Fin k, 0 ≤ ℓ i) ∧
              ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧ Δ₀ ≤ avgVertexDist (Γ.comap ι) μ ℓ) →
          HasHereditaryLineAvgDistortion Γ D →
          bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
            Real.sqrt (6 * (4 * D ^ 2 / Δ₀ ^ 2 + δ) *
              ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) + 64 * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsBallGraph 2 Γ →
        bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          ((4096 + 2 * Real.sqrt δ) *
            Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))) +
          64 * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsBallGraph 3 Γ →
        bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          ((4096 * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) +
            2 * Real.sqrt δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
            (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / 3)) +
          64 * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {L : ℕ}, 1 ≤ L → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin 2)}
          {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
          (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
            (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
          HasNestingHeight isBall c r L →
          bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
            ((3072 * Real.sqrt (L : ℝ) + 2 * Real.sqrt δ) *
              Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))) +
            64 * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {L : ℕ}, 1 ≤ L → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin 3)}
          {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
          (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
            (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
          HasNestingHeight isBall c r L →
          bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
            ((3072 * (L : ℝ) ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) +
              2 * Real.sqrt δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / 3)) +
            64 * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {d : ℕ}, 4 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          bdry ≤ 4096 * cutExpansionConst *
            Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
            ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsMixedBallSphereGraph 3 Γ →
        let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
        bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          (16384 * D ^ ((2 : ℝ) / 3) + 2 * Real.sqrt δ * Real.sqrt D) +
          64 * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsMixedBallSphereGraph 3 Γ →
        let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
        bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          ((16384 * D ^ ((25 : ℝ) / 48) + 2 * Real.sqrt δ * D ^ ((1 : ℝ) / 3)) *
            (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) +
          64 * (x.1.n : ℝ) * δ) ∧
      (∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          let s_mix := 49152 * Real.sqrt (d : ℝ) *
            (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
          bdry ≤ 10 * cutExpansionConst *
            Real.sqrt (s_mix * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → ∀ {h : ℕ}, 3 ≤ h → IsKhMinorFree Γ h →
        bdry ≤ 2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
          ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsPlanar Γ →
        bdry ≤ 7 * cutExpansionConst * Real.sqrt (4032 * Real.pi * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → ∀ {g : ℕ}, g ≤ x.1.n → OrientableGenusAtMost Γ g →
        bdry ≤ 7 * cutExpansionConst *
          Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj],
          IsInducedMinorFree H Γ →
          let D_H : ℝ := 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
          bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
            Real.sqrt (6 * (160000 * D_H ^ 2 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) + δ) *
              ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) +
            64 * (x.1.n : ℝ) * δ)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_simultaneous a

/-- **Parameter-free `K_h^{(1)}`-induced-minor-free vertex cut
(`tUnifiedVertexCut_kSubdivInducedMinorFree_thm`):**
direct projection of `tUnifiedVertexCut_simultaneous_thm` giving balanced out-boundary size
`O(D h √(log(m + 2)) √(2 m + n) + n δ)` in `Õ(n + m)` word-RAM time with no input capacities
or structural parameters. -/
theorem tUnifiedVertexCut_kSubdivInducedMinorFree_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {h_minor : ℕ}, 2 ≤ h_minor → IsKSubdivInducedMinorFree h_minor Γ →
        ∀ {D : ℝ}, 0 < D → HasHereditaryLineAvgDistortion Γ D →
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          64 * dualSignEdgeFactor x.1.m (2560 / 3) *
            Real.sqrt (6 * (640000 * D ^ 2 * (h_minor : ℝ) ^ 2 + x.1.δEff) *
              ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) +
            64 * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_kSubdivInducedMinorFree a

/-- **Parameter-free generic hereditary line-average-distortion vertex cut
(`tUnifiedVertexCut_lineAvgDistortion_thm`):**
direct projection of `tUnifiedVertexCut_simultaneous_thm` for arbitrary hereditary
average-distortion-`D` line-embeddable classes (not restricted to induced-minor-free graphs),
giving balanced out-boundary size `O((D / Δ₀) √(log(m + 2)) √(2 m + n) + n δ)` in `Õ(n + m)`
word-RAM time with no input capacities or structural parameters. -/
theorem tUnifiedVertexCut_lineAvgDistortion_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {Δ₀ D : ℝ}, 0 < Δ₀ → 0 < D →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k) (c' : Fin k → ℝ),
            2 ≤ k → (Γ.comap ι).Connected → (∀ i : Fin k, μ i ≤ 1 / 2) →
            (∀ i : Fin k, 0 < c' i) → (∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 4) →
            ∃ ℓ : Fin k → ℝ, (∀ i : Fin k, 0 ≤ ℓ i) ∧
              ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧ Δ₀ ≤ avgVertexDist (Γ.comap ι) μ ℓ) →
          HasHereditaryLineAvgDistortion Γ D →
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            64 * dualSignEdgeFactor x.1.m (2560 / 3) *
              Real.sqrt (6 * (4 * D ^ 2 / Δ₀ ^ 2 + x.1.δEff) *
                ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) +
              64 * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_lineAvgDistortion a

/-- **Parameter-free optimal `d = 2` sparse disk-graph vertex cut
(`tUnifiedVertexCut_diskGraph_optimal_thm`):**
eliminates `n^{3/4}` completely via Branch 2 (`p = 1`) of `tUnifiedVertexCut`, giving balanced
out-boundary size `O(√(log(m + 2)) · √(2 m + n) + n δ) = Õ(√(m + n))` in parameter-free
`Õ(n + m)` word-RAM time. -/
theorem tUnifiedVertexCut_diskGraph_optimal_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsBallGraph 2 Γ →
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          64 * dualSignEdgeFactor x.1.m (2560 / 3) *
            ((4096 + 2 * Real.sqrt x.1.δEff) *
              Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))) +
            64 * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_diskGraph_optimal a

/-- **Parameter-free optimal `d = 3` sparse ball-graph vertex cut
(`tUnifiedVertexCut_ballGraph3_optimal_thm`):**
eliminates `n^{5/6}` completely via Branch 3 (`p = 2/3`) of `tUnifiedVertexCut`, giving balanced
out-boundary size `O(√(log(m + 2)) · (2 m + n)^{1/3} n^{1/3} + n δ) = Õ((m + n)^{1/3} n^{1/3})`
in parameter-free `Õ(n + m)` word-RAM time. -/
theorem tUnifiedVertexCut_ballGraph3_optimal_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsBallGraph 3 Γ →
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          64 * dualSignEdgeFactor x.1.m (2560 / 3) *
            ((4096 * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) +
              2 * Real.sqrt x.1.δEff * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
              (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / 3)) +
            64 * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_ballGraph3_optimal a

/-- **Parameter-free optimal `d = 2` `L`-nested mixed disk–circle vertex cut
(`tUnifiedVertexCut_mixedDiskCircle_nested_optimal_thm`):**
eliminates `n^{3/4}` via Branch 2 (`p = 1`), giving balanced out-boundary size
`O(√L · √(log(m + 2)) · √(2 m + n) + n δ) = Õ(√L √(m + n))`. -/
theorem tUnifiedVertexCut_mixedDiskCircle_nested_optimal_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {L : ℕ}, 1 ≤ L → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin 2)}
          {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
          (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
            (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
          HasNestingHeight isBall c r L →
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            64 * dualSignEdgeFactor x.1.m (2560 / 3) *
              ((3072 * Real.sqrt (L : ℝ) + 2 * Real.sqrt x.1.δEff) *
                Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))) +
              64 * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_mixedDiskCircle_nested_optimal a

/-- **Parameter-free optimal `d = 3` `L`-nested mixed ball–sphere vertex cut
(`tUnifiedVertexCut_mixedBallSphere3_nested_optimal_thm`):**
eliminates `n^{5/6}` via Branch 3 (`p = 2/3`), giving balanced out-boundary size
`O(L^{1/3} · √(log(m + 2)) · (2 m + n)^{1/3} n^{1/3} + n δ) = Õ(L^{1/3} (m + n)^{1/3} n^{1/3})`. -/
theorem tUnifiedVertexCut_mixedBallSphere3_nested_optimal_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {L : ℕ}, 1 ≤ L → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin 3)}
          {r : Fin x.1.n → ℝ}, (∀ v, 0 < r v) →
          (∀ u v, Γ.Adj u v ↔ u ≠ v ∧
            (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty) →
          HasNestingHeight isBall c r L →
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            64 * dualSignEdgeFactor x.1.m (2560 / 3) *
              ((3072 * (L : ℝ) ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) +
                2 * Real.sqrt x.1.δEff * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
                (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / 3)) +
              64 * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_mixedBallSphere3_nested_optimal a

/-- **Parameter-free unconditional `d ≥ 4` mixed ball–sphere vertex cut
(`tUnifiedVertexCut_mixedBallSphere_unconditional_d4_thm`, ZERO `L`, ZERO `d`-dep!):**
via Branch 1 of `tUnifiedVertexCut`, achieves
`O(√(2 + ln(1 + 2 m / n)) · ((2 m + n) / n²)^{1/d} · n + n δ)` in parameter-free `Õ(n + m)` time. -/
theorem tUnifiedVertexCut_mixedBallSphere_unconditional_d4_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {d : ℕ}, 4 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            4096 * cutExpansionConst *
              Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
              ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
              cutExpansionConst * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_mixedBallSphere_unconditional_d4 a

/-- **Parameter-free unconditional `d = 3` mixed ball–sphere vertex cut
(`tUnifiedVertexCut_mixedBallSphere3_unconditional_invDeg_thm`, ZERO `L`!, Branch 2):**
gives optimal `Õ((2 m + n)^{2/3})` = `Õ(n^{2/3})` on sparse 3D mixed ball–sphere graphs. -/
theorem tUnifiedVertexCut_mixedBallSphere3_unconditional_invDeg_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsMixedBallSphereGraph 3 Γ →
        let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          64 * dualSignEdgeFactor x.1.m (2560 / 3) *
            (16384 * D ^ ((2 : ℝ) / 3) + 2 * Real.sqrt x.1.δEff * Real.sqrt D) +
            64 * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_mixedBallSphere3_unconditional_invDeg a

/-- **Parameter-free unconditional `d = 3` mixed ball–sphere vertex cut
(`tUnifiedVertexCut_mixedBallSphere3_unconditional_twoThirds_thm`, ZERO `L`!, Branch 3):**
gives `Õ((2 m + n)^{25/48} n^{1/6})`. -/
theorem tUnifiedVertexCut_mixedBallSphere3_unconditional_twoThirds_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsMixedBallSphereGraph 3 Γ →
        let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          64 * dualSignEdgeFactor x.1.m (2560 / 3) *
            ((16384 * D ^ ((25 : ℝ) / 48) + 2 * Real.sqrt x.1.δEff * D ^ ((1 : ℝ) / 3)) *
              (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) +
            64 * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_mixedBallSphere3_unconditional_twoThirds a

/-- **Parameter-free unconditional OPTIMAL all-dimension `2 ≤ d` mixed ball–sphere vertex cut
(`tUnifiedVertexCut_mixedBallSphere_unconditional_allDim_optimal_thm`, ZERO `L`!, Branch 1).** -/
theorem tUnifiedVertexCut_mixedBallSphere_unconditional_allDim_optimal_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          let s_mix := 49152 * Real.sqrt (d : ℝ) *
            (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            10 * cutExpansionConst *
              Real.sqrt (s_mix * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
              cutExpansionConst * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_mixedBallSphere_unconditional_allDim_optimal a

/-- **Parameter-free unconditional `K_h`-minor-free vertex cut
(`tUnifiedVertexCut_minorFree_unconditional_thm`, ZERO external hypotheses!):**
from `IsKhMinorFree Γ h` (`3 ≤ h`) alone, yields `O(h log h √n + n δ)` in parameter-free
`Õ(n + m)` word-RAM time. -/
theorem tUnifiedVertexCut_minorFree_unconditional_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → ∀ {h : ℕ}, 3 ≤ h → IsKhMinorFree Γ h →
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
            ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_minorFree_unconditional a

/-- **Parameter-free unconditional planar vertex cut
(`tUnifiedVertexCut_planar_unconditional_thm`, ZERO external hypotheses!):**
from `IsPlanar Γ` alone, yields exact `O(√n + n δ)` in parameter-free `Õ(n + m)` word-RAM time. -/
theorem tUnifiedVertexCut_planar_unconditional_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsPlanar Γ →
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          7 * cutExpansionConst * Real.sqrt (4032 * Real.pi * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_planar_unconditional a

/-- **Parameter-free unconditional exact zero-log bounded-orientable-genus vertex cut
(`tUnifiedVertexCut_boundedGenus_unconditional_thm`, ZERO external hypotheses!):**
from `OrientableGenusAtMost Γ g` (`g ≤ n`, ALL `g : ℕ`!) alone, yields exact
`O(√((g + 1) n) + n δ)` in parameter-free `Õ(n + m)` word-RAM time with ZERO `log g` factor. -/
theorem tUnifiedVertexCut_boundedGenus_unconditional_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → ∀ {g : ℕ}, g ≤ x.1.n → OrientableGenusAtMost Γ g →
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          7 * cutExpansionConst *
            Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_boundedGenus_unconditional a

/-- **Parameter-free unconditional ARBITRARY `H`-induced-minor-free vertex cut
(`tUnifiedVertexCut_inducedMinorFree_unconditional_thm`, ZERO line-embedding assumption!):**
from `IsInducedMinorFree H Γ` alone, yields
`O(√(|V(H)| + |E(H)| + 1) · log(|V(H)| + |E(H)| + 2) · √(log(m + 2)) · √(2 m + n) + n δ)`
in parameter-free `Õ(n + m)` word-RAM time. -/
theorem tUnifiedVertexCut_inducedMinorFree_unconditional_thm (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      BlockFlow.Word.DirectedSpectral.UnifiedVertexCutInput.accepts
        BlockFlow.Word.DirectedSpectral.DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj],
          IsInducedMinorFree H Γ →
          let D_H : ℝ := 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
          min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
            64 * dualSignEdgeFactor x.1.m (2560 / 3) *
              Real.sqrt (6 * (160000 * D_H ^ 2 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) +
                x.1.δEff) * ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) +
              64 * (x.1.n : ℝ) * x.1.δEff)) a :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_inducedMinorFree_unconditional a

/-! ## Re-exported pure-math spectral, geometric, metric-rounding, and obstruction theorems

All parameter dependencies below are completely explicit (zero hidden dimension-dependent
constants):

- **Directed Cheeger inequalities** (`Rounding`, `UnifiedCutCorollaries`):
  `directed_cheeger_general`, `directed_cheeger_vertex`, `directed_cheeger_edge`,
  `gammaInfty_le_four_minExpansion`, `directed_cheeger_vertex_twoSided`, and
  `directed_cheeger_edge_twoSided`.
- **Minor-closed & `K_h`-minor-free reweighted eigenvalues** (`MinorFreeEigen`):
  `lambda2Star_le_of_minorClosed_costWeightedSeparator` and
  `lambda2Star_le_minorFree_of_costWeightedSeparator`
  (`λ₂* ≲ C_sep² log C_sep · ‖μ‖_∞`).
- **Geometric ball, sphere, mixed ball–sphere, and `k`-NN bounds** (`BallGraphs`, `KNNGraphs`,
  `BallGraphGaussianSep`, `MixedSphereGraphs`, `MixedSphereSeparators`):
  `plyBallGraph_lambda2Star_le` (`262144 (p M)^{2/d}`),
  `ballGraph_lambda2Star_le` (`262144 (M ∑ μ (deg + 1))^{2/d}`, `d ≥ 4`),
  `ballGraph_gammaInfty_degWeighted_le` (`524288 n^{1 - 2/d}`, `d ≥ 2`),
  `knnGraph_lambda2Star_le` (`(k + 1)^{2/d} M^{2/d}`, `d ≥ 2`),
  `fractionalPly_hasComponentSeparator_optimal` & `ballGraph_hasComponentSeparator_optimal`
  (Gaussian great-sphere separators of size `O(√d · L^{1/d} (2 m + n)^{1/d} n^{1 - 2/d})`,
  specializing to `O(√d · n^{1 - 1/d})` when `m = O(n)`, all `d ≥ 2`),
  `mixedBallSphere_nested_lambda2Star_le` (`262144 L^{2/d} (M ∑ μ (deg + 1))^{2/d}`, `d ≥ 4`),
  `mixedBallSphere_nested_gamma_balanced_le` (`1048576 L^{2/d} n^{1 - 2/d}`, `d ≥ 2`),
  `ballGraph_gamma_balanced_degWeighted_le` (`1048576 n^{1 - 2/d}`, `d ≥ 2`),
  `mixedBallSphere_nested_hasComponentSeparator_optimal`,
  `mixedBallSphere_unconditional_peeling_sep`,
  `mixedBallSphere_unconditional_hasComponentSeparator`, and
  `sphereGraph_unconditional_hasComponentSeparator` (unconditional balanced separators of size
  `O(d^{d/(2(d+1))} (2 m + n)^{2/(d+1)} n^{(d-2)/(d+1)} (ln(2 m + n) + 1)^{1/(d+1)} +`
  `√d (2 m + n)^{1/d} n^{1 - 2/d})` for ALL mixed ball–sphere and sphere graphs in `ℝ^d`,
  `d ≥ 2`).
- **Unified metric rounding & average-distortion separators** (`MetricRounding`,
  `InducedMinorSeparators`):
  `unifiedRoundingParam`, `unified_rounding_exists`, `unified_rounding_with_paddedDecomp`,
  `heavyBall_singleSource_dijkstra_sep`, `ballGrowing_vertexWeighted_sep`,
  `paddedDecomp_plus_heavyBall_sep`, `gamma_balanced_invDeg_of_lineAvgDistortion`,
  `invDeg_balanced_sep_exists_of_lineAvgDistortion`, `ballGraph_balanced_sep_exists`, and
  `mixedBallSphere_nested_balanced_sep_exists`.
- **Induced minors, Lovász Local Lemma, and dual-sign rounding** (`InducedMinors`,
  `DualSignRounding`):
  `IsInducedMinorOf`, `IsInducedMinorFree`, `subdiv1Clique`, `IsKSubdivInducedMinorFree`,
  `symmetric_lovasz_local_lemma`, `symmetric_lovasz_local_lemma_exists`,
  `kSubdivInducedMinorFree_exists_dualLengths_spread`,
  `kSubdivInducedMinorFree_hasComponentSeparator_unconditional`,
  `HasHereditaryLineAvgDistortion`, `kSubdivInducedMinorFree_gamma_balanced_le`,
  `HasCutOrCluster`, `cutOrCluster_round_sep`, `dualSignEdgeFactor`,
  `rademacher_all_edges_lip_prob`, and `round_dualLen_trial_success_prob`.
- **Trees & star-graph rounding obstructions** (`RoundingObstructions`):
  `tree_lineAvgDistortion_le_three`, `star_infConv_collapse`, and
  `star_rademacher_dualCost_lowerBound`.
-/

export Formalgo.Algorithms.DirectedSpectralCuts.Math (
  directed_cheeger_general
  directed_cheeger_vertex
  directed_cheeger_edge
  lambda2Star_le_of_minorClosed_costWeightedSeparator
  lambda2Star_le_minorFree_of_costWeightedSeparator
  plyBallGraph_lambda2Star_le
  ballGraph_lambda2Star_le
  ballGraph_gammaInfty_degWeighted_le
  knnGraph_lambda2Star_le
  fractionalPly_hasComponentSeparator_optimal
  ballGraph_hasComponentSeparator_optimal
  mixedBallSphere_nested_lambda2Star_le
  mixedBallSphere_nested_gamma_balanced_le
  ballGraph_gamma_balanced_degWeighted_le
  mixedBallSphere_nested_hasComponentSeparator_optimal
  mixedBallSphere_unconditional_peeling_sep
  mixedBallSphere_unconditional_hasComponentSeparator
  sphereGraph_unconditional_hasComponentSeparator
  poset_greedy_antichain_downward_exp_le_three
  mixedBallSphere_unconditional_lambda2Star_sub_le
  mixedBallSphere_unconditional_gamma3_degPow_le
  mixedBallSphere_unconditional_gamma3_invDeg_le
  mixedBallSphere_unconditional_gamma3_twoThirds_le
  mixedBallSphere_unconditional_hasComponentSeparator_optimal
  sphereGraph_unconditional_hasComponentSeparator_optimal
  unifiedRoundingParam
  unified_rounding_exists
  unified_rounding_with_paddedDecomp
  heavyBall_singleSource_dijkstra_sep
  ballGrowing_vertexWeighted_sep
  paddedDecomp_plus_heavyBall_sep
  gamma_balanced_invDeg_of_lineAvgDistortion
  invDeg_balanced_sep_exists_of_lineAvgDistortion
  ballGraph_balanced_sep_exists
  mixedBallSphere_nested_balanced_sep_exists
  IsInducedMinorOf
  IsInducedMinorFree
  subdiv1Clique
  IsKSubdivInducedMinorFree
  symmetric_lovasz_local_lemma
  symmetric_lovasz_local_lemma_exists
  kSubdivInducedMinorFree_exists_dualLengths_spread
  kSubdivInducedMinorFree_hasComponentSeparator_unconditional
  HasHereditaryLineAvgDistortion
  kSubdivInducedMinorFree_gamma_balanced_le
  HasCutOrCluster
  cutOrCluster_round_sep
  dualSignEdgeFactor
  rademacher_all_edges_lip_prob
  round_dualLen_trial_success_prob
  tree_lineAvgDistortion_le_three
  star_infConv_collapse
  star_rademacher_dualCost_lowerBound
  IsKhMinorFree
  isKhMinorFree_hasMinorClosedCostWeightedSeparator
  isKhMinorFree_sum_deg_le
  minorFreeUncondLamConst
  isKhMinorFree_lambda2Star_le
  isKhMinorFree_ballEntropy_le
  OrientableGenusAtMost
  IsPlanar
  isPlanar_isK5MinorFree
  orientableGenusAtMost_isKhMinorFree
  isPlanar_hasMinorClosedCostWeightedSeparator
  orientableGenusAtMost_hasMinorClosedCostWeightedSeparator
  isPlanar_lambda2Star_le
  isPlanar_ballEntropy_le
  orientableGenusAtMost_lambda2Star_le
  orientableGenusAtMost_ballEntropy_le
  inducedMinorFree_hasHereditaryLineAvgDistortion
  inducedMinorFree_gamma_balanced_le
  inducedMinorFree_farSets_round_sep
  HasSparseCover
  sparseCover_to_paddedDecomp
  sparseCover_to_separatingDecomp
  TaFunc
  IsGroundedTaMinCost
  sparseCover_Ta_rounding
  sparseCover_Ta_rounding_logForm
  mixedBallSphere_2D_Ta_rounding
  IsRegionIntersectionGraph
  regionIntersection_Ta_rounding
  HasHereditaryL1AvgDistortion
  L1AvgDistortion_farSets_round_sep
  lineAvgDistortion_farSets_round_sep
  L1AvgDistortion_farSets_round_sep_kappaSq
)

/-! ## Supporting dual-certifying and multi-commodity flow word-RAM theorems -/

/-- **General directed `(s_i, t_i)`-pair `k`-commodity flow (`tKCommodityPair`):**
`(1 + ε)`-approximate minimum-congestion `k`-commodity flow on arbitrary directed graphs
(with infeasibility detection and no `start_pos` assumption) in `Õ(k(n + m) / ε)`
Las Vegas word-RAM time. -/
theorem tKCommodityPair (a : ℕ) : BlockFlow.Word.Applications.Multi.TKCommodityPair a :=
  BlockFlow.Word.Applications.Multi.tKCommodityPair a

/-- **Dual-certifying square-over-linear flow (`tSquareOverLinearDual`):**
returns both a feasible flow `y.flow` and vertex potentials `y.price` satisfying
`energy y.flow ≤ (1 + ε) · sqOverLinDual x y.price + δ` in
`Õ((n + m k²(k² + 1) + K) / √ε)` Las Vegas word-RAM time. -/
theorem tSquareOverLinearDual (a : ℕ) :
    SolvesNearLinear SqOverLinInput SqOverLinInput.acceptsDual a :=
  BlockFlow.Word.Applications.Direct.tSquareOverLinearDual a

/-- **Dual-certifying minimum-cost flow (`tMinCostDual`):**
returns both a feasible flow `y.flow` and vertex potentials `y.price` satisfying
`shiftedCost y.flow ≤ (1 + ε) · minCostDual x y.price + δ` in `Õ((n + m) / √ε)`
Las Vegas word-RAM time. -/
theorem tMinCostDual (a : ℕ) :
    SolvesNearLinear MinCostInput MinCostInput.acceptsDual a :=
  BlockFlow.Word.Applications.Direct.tMinCostDual a

/-! ## Unified Zero-`√(log m)` Rounding Engines (`T_a`, `FarSets`, Degree-Sensitive) &
Master Parameter-Free Separator Algorithms (`Õ(n + m)` and Unrestricted `m^{1 + o(1)}`) -/

/-- Unconditional optimal hollow-sphere corollary of `tDirectedSpectralCut` (`2 ≤ d`, ZERO `L`,
ZERO ply, ZERO hidden `d`-constants). -/
abbrev tDirectedSpectralCut_sphereGraph_unconditional_optimal_thm (a : ℕ) :=
  BlockFlow.Word.DirectedSpectral.tDirectedSpectralCut_sphereGraph_unconditional_optimal a
    (tDirectedSpectralCut a)

/-- Unconditional `d ≥ 4` zero-`d`-dependence hollow-sphere corollary of `tDirectedSpectralCut`. -/
abbrev tDirectedSpectralCut_sphereGraph_unconditional_d4_thm (a : ℕ) :=
  BlockFlow.Word.DirectedSpectral.tDirectedSpectralCut_sphereGraph_unconditional_d4 a
    (tDirectedSpectralCut a)

/-- Unconditional optimal hollow-sphere corollary of `tUnifiedVertexCut` (`2 ≤ d`). -/
abbrev tUnifiedVertexCut_sphereGraph_unconditional_optimal_thm :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_sphereGraph_unconditional_optimal

/-- Unconditional `d ≥ 4` zero-`d`-dependence hollow-sphere corollary of `tUnifiedVertexCut`. -/
abbrev tUnifiedVertexCut_sphereGraph_unconditional_d4_thm :=
  BlockFlow.Word.DirectedSpectral.tUnifiedVertexCut_sphereGraph_unconditional_d4

/-- Compiled genuine `Õ((n + m) · k)` Word-RAM `T_a`-rounding for weak-diameter `β`-separating
decompositions (`tTaRound_separatingDecomp`, ZERO `√(log m)`). -/
abbrev tTaRound_separatingDecomp_thm :=
  BlockFlow.Word.DirectedSpectral.tTaRound_separatingDecomp

/-- Compiled genuine `Õ((n + m) · k)` Word-RAM `T_a`-rounding for `(σ, τ)`-sparse covers
(`tTaRound_sparseCover`, ZERO `√(log m)`). -/
abbrev tTaRound_sparseCover_thm :=
  BlockFlow.Word.DirectedSpectral.tTaRound_sparseCover

/-- Compiled genuine `Õ((n + m) · k)` Word-RAM `T_a`-rounding for `(α, δ)`-padded decompositions
(`tTaRound_paddedDecomp`, ZERO `√(log m)`). -/
abbrev tTaRound_paddedDecomp_thm :=
  BlockFlow.Word.DirectedSpectral.tTaRound_paddedDecomp

/-- Compiled parameter-free genuine `Õ(n + m)` Word-RAM `T_a`-rounded spectral vertex cut
(`tSpectralTaCut`, ZERO `√(log m)`). -/
abbrev tSpectralTaCut_thm := BlockFlow.Word.DirectedSpectral.tSpectralTaCut
abbrev tSpectralTaCut_separatingDecomp_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralTaCut_separatingDecomp
abbrev tSpectralTaCut_sparseCover_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralTaCut_sparseCover
abbrev tSpectralTaCut_paddedDecomp_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralTaCut_paddedDecomp
abbrev tSpectralTaCut_k3SubdivInducedMinorFree_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralTaCut_k3SubdivInducedMinorFree
abbrev tSpectralTaCut_k4SubdivInducedMinorFree_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralTaCut_k4SubdivInducedMinorFree
abbrev tSpectralTaCut_diskGraph_2D_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralTaCut_diskGraph_2D
abbrev tSpectralTaCut_mixedDiskCircle_2D_nested_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralTaCut_mixedDiskCircle_2D_nested
abbrev tSpectralTaCut_mixedDiskCircle_2D_k5Free_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralTaCut_mixedDiskCircle_2D_k5Free
abbrev tSpectralTaCut_regionIntersection_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralTaCut_regionIntersection
abbrev tSpectralTaCut_regionIntersection_h2_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralTaCut_regionIntersection_h2

/-- Compiled deterministic genuine `Õ(n + m)` Word-RAM `FarSets` rounding (`tFarSetsRound`,
zero random bits, ZERO `√(log m)`). -/
abbrev tFarSetsRound_thm := BlockFlow.Word.DirectedSpectral.tFarSetsRound
abbrev tFarSetsRound_inducedMinorFree_thm :=
  BlockFlow.Word.DirectedSpectral.tFarSetsRound_inducedMinorFree
abbrev tFarSetsRound_L1AvgDistortion_thm :=
  BlockFlow.Word.DirectedSpectral.tFarSetsRound_L1AvgDistortion
abbrev tFarSetsRound_lineAvgDistortion_thm :=
  BlockFlow.Word.DirectedSpectral.tFarSetsRound_lineAvgDistortion

/-- Compiled deterministic almost-linear `m^{1 + o(1)}` Word-RAM `FarSets` rounding
(`tFarSetsRoundAlmostLinear`, zero random bits, `M' ≤ max 4 (2^{√(log n) + 1})`). -/
abbrev tFarSetsRoundAlmostLinear_thm :=
  BlockFlow.Word.DirectedSpectral.tFarSetsRoundAlmostLinear

/-- Compiled parameter-free genuine `Õ(n + m)` Word-RAM `FarSets` spectral vertex cut
(`tSpectralFarSetsCut`, ZERO `Γ.Connected`, ZERO `√(log m)`). -/
abbrev tSpectralFarSetsCut_thm := BlockFlow.Word.DirectedSpectral.tSpectralFarSetsCut
abbrev tSpectralFarSetsCut_inducedMinorFree_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralFarSetsCut_inducedMinorFree
abbrev tSpectralFarSetsCut_L1AvgDistortion_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralFarSetsCut_L1AvgDistortion
abbrev tSpectralFarSetsCut_lineAvgDistortion_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralFarSetsCut_lineAvgDistortion
abbrev tSpectralFarSetsCut_lineAvgDistortion_spread_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralFarSetsCut_lineAvgDistortion_spread

/-- Compiled parameter-free almost-linear `m^{1 + o(1)}` Word-RAM `FarSets` + dual-length
spectral vertex cut (`tSpectralFarSetsCutAlmostLinear`, UNRESTRICTED ALL `H` and ALL `D ≥ 1`,
ZERO `Γ.Connected`, ZERO `√(log m)`). -/
abbrev tSpectralFarSetsCutAlmostLinear_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralFarSetsCutAlmostLinear
abbrev tSpectralFarSetsCutAlmostLinear_inducedMinorFree_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralFarSetsCutAlmostLinear_inducedMinorFree
abbrev tSpectralFarSetsCutAlmostLinear_L1AvgDistortion_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralFarSetsCutAlmostLinear_L1AvgDistortion
abbrev tSpectralFarSetsCutAlmostLinear_lineAvgDistortion_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralFarSetsCutAlmostLinear_lineAvgDistortion
abbrev tSpectralFarSetsCutAlmostLinear_lineAvgDistortion_spread_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralFarSetsCutAlmostLinear_lineAvgDistortion_spread

/-- Zero-`√(log m)` geometric corollaries of `tDegreeSignRound` (Jensen concavity for `d ≥ 3`
ball graphs & exact deterministic 4-lemma bound for 3D mixed ball–sphere graphs) and compiled
parameter-free genuine `Õ(n + m)` `tSpectralDegreeSignCut`. -/
abbrev tDegreeSignRound_geometric_zeroLogM_thm :=
  Formalgo.Algorithms.DirectedSpectralCuts.Math.tDegreeSignRound_geometric_zeroLogM
abbrev tDegreeSignRound_mixedBallSphere3_exact_thm :=
  Formalgo.Algorithms.DirectedSpectralCuts.Math.tDegreeSignRound_mixedBallSphere3_exact
abbrev tSpectralDegreeSignCut_thm :=
  BlockFlow.Word.DirectedSpectral.tSpectralDegreeSignCut

/-- **Master Unified Parameter-Free Genuine `Õ(n + m)` Word-RAM Separator Algorithm
(`tMasterUnifiedVertexCut_thm`)** and ALL simultaneous corollaries (including SINGLE UNIFIED
`∀ d ≥ 2` ball, hollow-sphere, and mixed ball–sphere bounds `O(m^{1/d} n^{1 - 2/d} √(log(m/n)))`,
unconditional 2D `O(√m)`, exact 3D `O(m^{1/3} n^{1/3} √(log(m/n)))`, planar `O(√n)`, exact
zero-log genus-`g` `O(√(g n))`, `K_h`-minor-free `O(h log h √n)`, `k`-NN, `p`-ply, kissing sphere,
generic `β`-separating / sparse-cover / padded, `K_h`-minor-free region-intersection, polylog-`H`
and bounded-degree arbitrary-`H` induced-minor-free, and hereditary `L₁` / line average
distortion). -/
abbrev tMasterUnifiedVertexCut_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut
abbrev tMasterUnifiedVertexCut_2D_mixedDiskCircle_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_2D_mixedDiskCircle
abbrev tMasterUnifiedVertexCut_2D_diskGraph_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_2D_diskGraph
abbrev tMasterUnifiedVertexCut_2D_sphereGraph_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_2D_sphereGraph
abbrev tMasterUnifiedVertexCut_3D_mixedBallSphere_exact_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_3D_mixedBallSphere_exact
abbrev tMasterUnifiedVertexCut_3D_sphereGraph_exact_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_3D_sphereGraph_exact
abbrev tMasterUnifiedVertexCut_allDim_mixedBallSphere_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_allDim_mixedBallSphere
abbrev tMasterUnifiedVertexCut_allDim_ballGraph_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_allDim_ballGraph
abbrev tMasterUnifiedVertexCut_allDim_sphereGraph_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_allDim_sphereGraph
abbrev tMasterUnifiedVertexCut_planar_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_planar
abbrev tMasterUnifiedVertexCut_boundedGenus_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_boundedGenus
abbrev tMasterUnifiedVertexCut_minorFree_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_minorFree
abbrev tMasterUnifiedVertexCut_knnGraph_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_knnGraph
abbrev tMasterUnifiedVertexCut_plyBallGraph_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_plyBallGraph
abbrev tMasterUnifiedVertexCut_kissingSphereGraph_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_kissingSphereGraph
abbrev tMasterUnifiedVertexCut_separatingDecomp_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_separatingDecomp
abbrev tMasterUnifiedVertexCut_sparseCover_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_sparseCover
abbrev tMasterUnifiedVertexCut_paddedDecomp_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_paddedDecomp
abbrev tMasterUnifiedVertexCut_regionIntersection_h2_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_regionIntersection_h2
abbrev tMasterUnifiedVertexCut_inducedMinorFree_polylog_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_inducedMinorFree_polylog
abbrev tMasterUnifiedVertexCut_inducedMinorFree_degSens_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_inducedMinorFree_degSens
abbrev tMasterUnifiedVertexCut_L1AvgDistortion_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_L1AvgDistortion
abbrev tMasterUnifiedVertexCut_lineAvgDistortion_spread_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCut_lineAvgDistortion_spread

/-- **Master Unified Parameter-Free Almost-Linear `m^{1 + o(1)}` Word-RAM Separator Algorithm
(`tMasterUnifiedVertexCutAlmostLinear_thm`)** and ALL unrestricted corollaries (inheriting EVERY
bound of `tMasterUnifiedVertexCut_thm` PLUS completely unrestricted ALL-`H` induced-minor-free
`O(√(|V(H)| + |E(H)|) log²(|V(H)| + |E(H)|) √m)` and unrestricted ALL-`D` hereditary `L₁` / line
average distortion with ZERO `√(log m)` and ZERO `Γ.Connected`). -/
abbrev tMasterUnifiedVertexCutAlmostLinear_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCutAlmostLinear
abbrev tMasterUnifiedVertexCutAlmostLinear_inducedMinorFree_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCutAlmostLinear_inducedMinorFree
abbrev tMasterUnifiedVertexCutAlmostLinear_L1AvgDistortion_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCutAlmostLinear_L1AvgDistortion
abbrev tMasterUnifiedVertexCutAlmostLinear_lineAvgDistortion_spread_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCutAlmostLinear_lineAvgDistortion_spread
abbrev tMasterUnifiedVertexCutAlmostLinear_allDim_mixedBallSphere_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCutAlmostLinear_allDim_mixedBallSphere
abbrev tMasterUnifiedVertexCutAlmostLinear_allDim_ballGraph_thm :=
  BlockFlow.Word.DirectedSpectral.tMasterUnifiedVertexCutAlmostLinear_allDim_ballGraph

section UnrestrictedAvgDistortion

open BlockFlow.Word.DirectedSpectral

private theorem wa_minOutBnd_to_componentSep {n m : ℕ} (hn2 : 2 ≤ n)
    {G : DSDigraph n m} {Γ : SimpleGraph (Fin n)} (hbi : IsBidirectedOf G Γ)
    (S : Finset (Fin n)) (hbal : 3 * n ≤ 838860800 * min S.card Sᶜ.card)
    {B : ℝ} (hcut : min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B) :
    HasComponentSeparator Γ (unifProbMeasure n (by omega)) B (1 - 3 / 838860800) := by
  rcases le_total ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) with hle | hle
  · exact outBoundary_to_componentSep hn2 (by decide : 1 ≤ 838860800) hbi S hbal
      (by rwa [min_eq_left hle] at hcut)
  · have hbal' : 3 * n ≤ 838860800 * min (Sᶜ).card (Sᶜ)ᶜ.card := by
      simpa [compl_compl, min_comm] using hbal
    exact outBoundary_to_componentSep hn2 (by decide : 1 ≤ 838860800) hbi Sᶜ hbal'
      (by rwa [min_eq_right hle] at hcut)

private theorem wa_deltaEff_nonneg (x : UnifiedVertexCutInput) : 0 ≤ x.1.δEff := by
  unfold UnifiedVertexCutData.δEff; positivity

private theorem wa_deltaEff_le_one (x : UnifiedVertexCutInput) : x.1.δEff ≤ 1 := by
  unfold UnifiedVertexCutData.δEff UnifiedVertexCutData.K
  have hd : x.1.delta ≤ x.1.U := x.2.delta_le
  have hK : 1 ≤ max 3 x.1.U := by omega
  rw [div_le_one (by exact_mod_cast hK)]
  exact_mod_cast (le_trans hd (le_max_right 3 x.1.U))

private theorem wa_targetGamma_le_two_invDeg (x : UnifiedVertexCutInput) (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ) :
    x.1.toInvDegCutData.targetGamma (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤
      2 * gammaKappa x.1.toDigraph (unifProbMeasure x.1.n (by have := x.2.n_ge_two; omega))
        (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
          (fun _ => by positivity)) (5 / 3) := by
  rw [stInvDeg_targetGamma_eq_vertexCost x.1 x.2]
  exact stGammaKappa_vertexCost_le_mul x.1.toDigraph
    (unifProbMeasure x.1.n (by have := x.2.n_ge_two; omega))
    (stInvDeg_cV_pos x.1 x.2) (fun _ => by positivity) (by norm_num : (0 : ℝ) < 2)
    (stInvDeg_cV_bounds x.1 x.2 hbi).2.1 (stExists_balanced_five_thirds hn4 _ (fun _ => rfl))

private theorem wa_master_ta_cut_le (x : UnifiedVertexCutInput) (y : Output)
    (hacc : MasterCutAccepts x y) {Γ : SimpleGraph (Fin x.1.n)}
    (hbi : IsBidirectedOf x.1.toDigraph Γ) {β γ_ub : ℝ} (hβ : 0 < β) (hγ_ub : 1 ≤ γ_ub)
    (hgam : x.1.toInvDegCutData.targetGamma (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤ γ_ub)
    (hsep : ∀ (ℓ : Fin x.1.n → ℝ), (∀ v, 0 ≤ ℓ v) →
      HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      2100000 * max β 1 * Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        600000 * max β 1 * (x.1.n : ℝ) * x.1.δEff := by
  obtain ⟨_, _, _, _, ⟨y3, hy3, hle3⟩, _⟩ := hacc
  obtain ⟨hl3, hbal3, hcut3, _⟩ := hy3 Γ hbi β hβ hsep
  have hcast : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card : ℝ) := by
    have h1 := hle3 ⟨hl3, hbal3⟩
    have h2 : min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
          (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card ≤
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card :=
      h1.trans (Nat.min_le_left _ _)
    rw [← Nat.cast_min]; exact_mod_cast h2
  have hδ1 : x.1.δEff ≤ 1 := wa_deltaEff_le_one x
  have hδ0 : 0 ≤ x.1.δEff := wa_deltaEff_nonneg x
  have hn1 : (1 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast (by have := x.2.n_ge_two; omega : 1 ≤ x.1.n)
  have hmb : 0 ≤ max β 1 := le_trans zero_le_one (le_max_right _ _)
  have hrad : Real.sqrt ((x.1.toInvDegCutData.targetGamma
        (UnifiedVertexCutData.toInvDegCutData_valid x.2) + x.1.δEff) *
        ((x.1.m : ℝ) + (x.1.n : ℝ))) ≤
      (3 / 2 : ℝ) * Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
    have h1 : (x.1.toInvDegCutData.targetGamma
          (UnifiedVertexCutData.toInvDegCutData_valid x.2) + x.1.δEff) *
          ((x.1.m : ℝ) + (x.1.n : ℝ)) ≤
        (2 * γ_ub) * (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) :=
      mul_le_mul (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) x.1.m])
        (by positivity) (by positivity)
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    calc Real.sqrt _
        ≤ Real.sqrt ((2 * γ_ub) * (2 * (x.1.m : ℝ) + (x.1.n : ℝ))) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 2 * Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      _ ≤ (3 / 2 : ℝ) * Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hrad (by positivity : (0 : ℝ) ≤ 1400000 * max β 1)
  have h2 : 600000 * max β 1 * x.1.δEff ≤ 600000 * max β 1 * (x.1.n : ℝ) * x.1.δEff := by
    have hle : x.1.δEff ≤ (x.1.n : ℝ) * x.1.δEff := le_mul_of_one_le_left hδ0 hn1
    nlinarith
  linarith

private theorem wa_master_farSets_L_ub_le (x : UnifiedVertexCutInput) {γ_ub : ℝ} (hγ_ub : 1 ≤ γ_ub)
    (hgam : x.1.toInvDegCutData.targetGamma
      (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤ γ_ub) :
    Real.sqrt (6 * (x.1.toInvDegCutData.targetGamma
      (UnifiedVertexCutData.toInvDegCutData_valid x.2) + x.1.δEff)) *
      Real.sqrt ((x.1.m : ℝ) + (x.1.n : ℝ)) + x.1.δEff ≤
      4 * Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        (x.1.n : ℝ) * x.1.δEff := by
  have hδ1 : x.1.δEff ≤ 1 := wa_deltaEff_le_one x
  have hδ0 : 0 ≤ x.1.δEff := wa_deltaEff_nonneg x
  have hn1 : (1 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast (by have := x.2.n_ge_two; omega : 1 ≤ x.1.n)
  have hrad1 : Real.sqrt (6 * (x.1.toInvDegCutData.targetGamma
        (UnifiedVertexCutData.toInvDegCutData_valid x.2) + x.1.δEff)) ≤ 4 * Real.sqrt γ_ub := by
    calc Real.sqrt _
        ≤ Real.sqrt (16 * γ_ub) := Real.sqrt_le_sqrt (by linarith)
      _ = 4 * Real.sqrt γ_ub := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (16 : ℝ) = 4 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hrad2 : Real.sqrt ((x.1.m : ℝ) + (x.1.n : ℝ)) ≤
      Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) x.1.m])
  have hmul := mul_le_mul hrad1 hrad2 (Real.sqrt_nonneg _) (by positivity)
  have hdel : x.1.δEff ≤ (x.1.n : ℝ) * x.1.δEff := le_mul_of_one_le_left hδ0 hn1
  linarith

private theorem wa_log_max_n_add_two_le_clog_sq {n : ℕ} (hn4 : 4 ≤ n) :
    Real.log (max (n : ℝ) 2) + 2 ≤ (max 4 ((Nat.clog 2 n) ^ 2) : ℝ) := by
  have hmax : max (n : ℝ) 2 = (n : ℝ) := max_eq_left (by exact_mod_cast (by omega : 2 ≤ n))
  rw [hmax]
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by
    exact_mod_cast Nat.le_pow_clog (by decide) n
  have hlog_le : Real.log (n : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n)]
  have hnat : Nat.clog 2 n + 2 ≤ max 4 ((Nat.clog 2 n) ^ 2) := by
    set c := Nat.clog 2 n
    by_cases hc : c ≤ 2
    · omega
    · have h3 : 3 ≤ c := by omega
      have hsq : c + 2 ≤ c ^ 2 := by rw [sq]; nlinarith
      exact le_trans hsq (le_max_right _ _)
  have hnatR : (Nat.clog 2 n : ℝ) + 2 ≤ (max 4 ((Nat.clog 2 n) ^ 2) : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Unrestricted Hereditary `L₁` Average Distortion (`Õ(m)`, ALL `D ≥ 1`):**
Supporting corollary of `tMasterUnifiedVertexCut` with ZERO cap on `D`, ZERO `4 ≤ n`,
ZERO `Γ.Connected`, and ZERO `√(log m)`: `O(D · √(max γ 1 · m) + D · n δ)` in genuine `Õ(m)`
time via `subdiv1_inducedMinor_contradicts_L1AvgDistortion` +
`inducedMinorFree_separatingDecomp_logLog` (Branch 3) and `FarSets` (Branch 4). -/
theorem tMasterUnifiedVertexCut_L1AvgDistortion_unrestricted (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D : ℝ}, 1 ≤ D → HasHereditaryL1AvgDistortion Γ D →
            let γ := gammaKappa G π
              (vertexCostCapacities G (fun v => ((deg Γ v : ℝ) + 1)⁻¹) (fun _ => by positivity))
              (5 / 3)
            let B := (4 : ℝ) * 10 ^ 15 * D * Real.sqrt (max γ 1) *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              (1 : ℝ) * 10 ^ 15 * D * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi D hD hL1
  set π := unifProbMeasure x.1.n (by have := x.2.n_ge_two; omega)
  set γ := gammaKappa x.1.toDigraph π
    (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
      (fun _ => by positivity)) (5 / 3)
  have hsqG1 : (1 : ℝ) ≤ Real.sqrt (max γ 1) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_max_right γ 1))
  have hsqMN : (1 : ℝ) ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by
      have h2 : (2 : ℝ) ≤ (x.1.n : ℝ) := by exact_mod_cast x.2.n_ge_two
      linarith [Nat.cast_nonneg (α := ℝ) x.1.m])
  have hB : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      (4 : ℝ) * 10 ^ 15 * D * Real.sqrt (max γ 1) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
      (1 : ℝ) * 10 ^ 15 * D * (x.1.n : ℝ) * x.1.δEff := by
    by_cases hn4 : 4 ≤ x.1.n
    · have hgam : x.1.toInvDegCutData.targetGamma
          (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤ 2 * max γ 1 :=
        (wa_targetGamma_le_two_invDeg x hn4 hbi).trans
          (mul_le_mul_of_nonneg_left (le_max_left γ 1) (by norm_num))
      have hγ_ge1 : (1 : ℝ) ≤ 2 * max γ 1 := by linarith [le_max_right γ 1]
      have hsq2 : Real.sqrt (2 * max γ 1) ≤ (3 / 2 : ℝ) * Real.sqrt (max γ 1) := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2 : Real.sqrt 2 ≤ 3 / 2 :=
          (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq
            (Real.sqrt_sq (by norm_num))
        exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      by_cases hD_cap : 2 * Real.exp (2065 * D) < (max 4 ((Nat.clog 2 x.1.n) ^ 2) : ℝ) / 32
      · obtain ⟨_, _, _, _, _, ⟨y4, hy4, hle4⟩⟩ := hacc
        obtain ⟨hl4, _, hcl2⟩ := hy4 Γ hbi
        obtain ⟨hbal4, hcut4, _⟩ := hcl2 hD hL1 hD_cap
        have hcast : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
              ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
            ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y4)).card : ℝ) := by
          have h1 := hle4 ⟨hl4, by omega⟩
          have h2 : min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
                (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card ≤
              (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y4)).card :=
            h1.trans (Nat.min_le_left _ _)
          rw [← Nat.cast_min]; exact_mod_cast h2
        have hLub := wa_master_farSets_L_ub_le x hγ_ge1 hgam
        have hLub' : Real.sqrt (6 * (x.1.toInvDegCutData.targetGamma
            (UnifiedVertexCutData.toInvDegCutData_valid x.2) + x.1.δEff)) *
            Real.sqrt ((x.1.m : ℝ) + (x.1.n : ℝ)) + x.1.δEff ≤
            6 * Real.sqrt (max γ 1) * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
              (x.1.n : ℝ) * x.1.δEff := by
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq2 (by norm_num : (0 : ℝ) ≤ 4))
            (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
          linarith
        have hmul := mul_le_mul_of_nonneg_left hLub' (by positivity : (0 : ℝ) ≤ 400000000000 * D)
        have hnn1 : 0 ≤ D * Real.sqrt (max γ 1) * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
          positivity
        have hnn2 : 0 ≤ D * (x.1.n : ℝ) * x.1.δEff :=
          mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (wa_deltaEff_nonneg x)
        nlinarith
      · push Not at hD_cap
        let N₀ : ℕ := Nat.ceil (2 * Real.exp (2065 * D)) + 2
        have hN₀_ge2 : 2 ≤ N₀ := by omega
        have hN₀_big : 2 * Real.exp (2065 * D) < (N₀ : ℝ) := by
          dsimp only [N₀]; push_cast
          linarith [Nat.le_ceil (2 * Real.exp (2065 * D))]
        have hN₀_le : (N₀ : ℝ) ≤ 5 * Real.exp (2065 * D) := by
          dsimp only [N₀]; push_cast
          have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.exp (2065 * D))
          have hexp1 : (1 : ℝ) ≤ Real.exp (2065 * D) := Real.one_le_exp (by linarith)
          linarith
        obtain ⟨F, _, hconnF, hdegF, hEF, _, hexpF⟩ := exists_boundedDeg_expander N₀ hN₀_ge2
        have hfreeF : IsInducedMinorFree (subdiv1Graph F) Γ :=
          subdiv1_inducedMinor_contradicts_L1AvgDistortion hD hL1 hN₀_ge2 hN₀_big hconnF hdegF hexpF
        have h85_le : (85 : ℝ) ≤ Real.exp 5 := by
          have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (85 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
            _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        have hlogh'_le : Real.log (max ((N₀ + F.edgeFinset.card : ℕ) : ℝ) 2) ≤ 2070 * D := by
          have hcard_le : ((N₀ + F.edgeFinset.card : ℕ) : ℝ) ≤ 85 * Real.exp (2065 * D) := by
            have h1 : (N₀ + F.edgeFinset.card : ℕ) ≤ 17 * N₀ := by omega
            have h2 : ((N₀ + F.edgeFinset.card : ℕ) : ℝ) ≤ 17 * (N₀ : ℝ) := by exact_mod_cast h1
            linarith
          have hmax_le : max ((N₀ + F.edgeFinset.card : ℕ) : ℝ) 2 ≤ Real.exp (2070 * D) := by
            have h1 : 85 * Real.exp (2065 * D) ≤ Real.exp (2070 * D) := by
              calc 85 * Real.exp (2065 * D)
                  ≤ Real.exp 5 * Real.exp (2065 * D) :=
                    mul_le_mul_of_nonneg_right h85_le (le_of_lt (Real.exp_pos _))
                _ = Real.exp (5 + 2065 * D) := (Real.exp_add _ _).symm
                _ ≤ Real.exp (2070 * D) := Real.exp_le_exp.mpr (by linarith)
            exact max_le (hcard_le.trans h1)
              (by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2065 * D)])
          exact (Real.log_le_log (by positivity) hmax_le).trans_eq (Real.log_exp _)
        have hloglog_le : Real.log (Real.log (max (x.1.n : ℝ) 2) + 2) ≤ 2070 * D := by
          have hpos : (0 : ℝ) < Real.log (max (x.1.n : ℝ) 2) + 2 := by
            have := Real.log_nonneg
              (le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_right (x.1.n : ℝ) 2))
            linarith
          have hle_exp : Real.log (max (x.1.n : ℝ) 2) + 2 ≤ Real.exp (2070 * D) := by
            have h1 := wa_log_max_n_add_two_le_clog_sq hn4
            have h2 : (max 4 ((Nat.clog 2 x.1.n) ^ 2) : ℝ) ≤ 64 * Real.exp (2065 * D) := by linarith
            have h3 : 64 * Real.exp (2065 * D) ≤ Real.exp 5 * Real.exp (2065 * D) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
            have h4 : Real.exp 5 * Real.exp (2065 * D) ≤ Real.exp (2070 * D) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
            linarith
          exact (Real.log_le_log hpos hle_exp).trans_eq (Real.log_exp _)
        set β : ℝ := 250000 * (Real.log (max ((N₀ + F.edgeFinset.card : ℕ) : ℝ) 2) +
          Real.log (Real.log (max (x.1.n : ℝ) 2) + 2) + 1)
        have hβ_ge1 : (1 : ℝ) ≤ β := by
          dsimp only [β]
          have h1 := Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2)
            (le_max_right ((N₀ + F.edgeFinset.card : ℕ) : ℝ) 2))
          have h2 := Real.log_nonneg (by
            have := Real.log_nonneg
              (le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_right (x.1.n : ℝ) 2))
            linarith : (1 : ℝ) ≤ Real.log (max (x.1.n : ℝ) 2) + 2)
          linarith
        have hβ_le : β ≤ (1.1 : ℝ) * 10 ^ 9 * D := by dsimp only [β]; linarith
        have hsep : ∀ (ℓ : Fin x.1.n → ℝ), (∀ v, 0 ≤ ℓ v) →
            HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β :=
          fun ℓ hℓ => inducedMinorFree_separatingDecomp_logLog hfreeF hℓ (by norm_num)
        have hta := wa_master_ta_cut_le x y hacc hbi (by linarith) hγ_ge1 hgam hsep
        rw [max_eq_left hβ_ge1] at hta
        have hterm1 : 2100000 * β * Real.sqrt (2 * max γ 1) *
            Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) ≤
            (4 : ℝ) * 10 ^ 15 * D * Real.sqrt (max γ 1) *
              Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
          have h1 : 2100000 * β * Real.sqrt (2 * max γ 1) ≤
              2100000 * ((1.1 : ℝ) * 10 ^ 9 * D) * ((3 / 2 : ℝ) * Real.sqrt (max γ 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hβ_le (by norm_num)) hsq2
              (Real.sqrt_nonneg _) (by positivity)
          have h2 : 2100000 * ((1.1 : ℝ) * 10 ^ 9 * D) * ((3 / 2 : ℝ) * Real.sqrt (max γ 1)) ≤
              (4 : ℝ) * 10 ^ 15 * D * Real.sqrt (max γ 1) := by
            have hnn : 0 ≤ D * Real.sqrt (max γ 1) := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.sqrt_nonneg _)
        have hterm2 : 600000 * β * (x.1.n : ℝ) * x.1.δEff ≤
            (1 : ℝ) * 10 ^ 15 * D * (x.1.n : ℝ) * x.1.δEff := by
          have hnn : 0 ≤ (x.1.n : ℝ) * x.1.δEff :=
            mul_nonneg (Nat.cast_nonneg _) (wa_deltaEff_nonneg x)
          have h1 : 600000 * β ≤ (1 : ℝ) * 10 ^ 15 * D := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hnn
          linarith
        linarith
    · have hcard : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
            ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤ 3 := by
        have h1 : (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card ≤ x.1.n :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin x.1.n)
        have h2 : ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ) ≤ 3 := by
          exact_mod_cast (by omega : (x.1.toDigraph.outBoundary _).card ≤ 3)
        exact (min_le_left _ _).trans h2
      have hprod : (1 : ℝ) ≤ D * Real.sqrt (max γ 1) *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
        have h1 : (1 : ℝ) ≤ D * Real.sqrt (max γ 1) := by nlinarith
        nlinarith
      have hdel_nn : 0 ≤ (1 : ℝ) * 10 ^ 15 * D * (x.1.n : ℝ) * x.1.δEff :=
        mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (wa_deltaEff_nonneg x)
      nlinarith
  exact ⟨hacc.1, hacc.2.1, hB, wa_minOutBnd_to_componentSep x.2.n_ge_two hbi _ hacc.2.1 hB⟩

/-- **Unrestricted Hereditary Line Average Distortion + Spread `Δ₀` (`Õ(m)`, ALL `D ≥ 1`):**
Supporting corollary of `tMasterUnifiedVertexCut` with ZERO cap on `D`. -/
theorem tMasterUnifiedVertexCut_lineAvgDistortion_spread_unrestricted (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ {D Δ₀ : ℝ}, 1 ≤ D → 0 < Δ₀ → HasHereditaryLineAvgDistortion Γ D →
            (∀ (k : ℕ) (ι : Fin k ↪ Fin u.n) (μ : ProbMeasure k),
              (∀ i : Fin k, μ i ≤ 2 * π (ι i)) →
              (Γ.comap ι).Connected →
              let c' : Fin k → ℝ := fun i => ((deg Γ (ι i) : ℝ) + 1)⁻¹ * μ i / π (ι i)
              ∃ ℓ : Fin k → ℝ, (∀ i, 0 ≤ ℓ i) ∧
                (∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1) ∧
                Δ₀ ≤ avgVertexDist (Γ.comap ι) μ ℓ) →
            let B := (8 : ℝ) * 10 ^ 15 * D * max (D / Δ₀) 1 *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              (1 : ℝ) * 10 ^ 15 * D * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tMasterUnifiedVertexCut_L1AvgDistortion_unrestricted a).mono fun x y hacc => ?_
  dsimp only; intro Γ hbi D Δ₀ hD hΔ₀ hline hspread
  obtain ⟨hl, hbal, hcut, _⟩ := hacc Γ hbi hD hline.toL1
  have hn2 : 2 ≤ x.1.n := x.2.n_ge_two
  set π := unifProbMeasure x.1.n (by omega)
  have hpi2 : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by
    unfold π unifProbMeasure; dsimp only
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
  have hγ_le : gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3) ≤ 4 * D ^ 2 / Δ₀ ^ 2 := by
    refine gamma_balanced_le_of_lineAvgDistortion hbi π hpi2 (fun _ => by positivity)
      hΔ₀ (by linarith) fun k ι μ hμ hconn => ?_
    obtain ⟨ℓ, hℓ, hbud, havg⟩ := hspread k ι μ hμ hconn
    obtain ⟨g, hLip, hspr⟩ := hline k ι μ ℓ hconn hℓ
    exact ⟨ℓ, g, hℓ, hbud, havg, hLip, hspr⟩
  have hmax_le : max (gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3)) 1 ≤ (2 * max (D / Δ₀) 1) ^ 2 := by
    refine max_le (hγ_le.trans ?_) ?_
    · rw [show 4 * D ^ 2 / Δ₀ ^ 2 = (2 * (D / Δ₀)) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) 2
    · have : (1 : ℝ) ≤ 2 * max (D / Δ₀) 1 := by linarith [le_max_right (D / Δ₀) 1]
      nlinarith
  have hsq_le : Real.sqrt (max (gammaKappa x.1.toDigraph π
      (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
        (fun _ => by positivity)) (5 / 3)) 1) ≤ 2 * max (D / Δ₀) 1 :=
    (Real.sqrt_le_sqrt hmax_le).trans_eq (Real.sqrt_sq (by linarith [le_max_right (D / Δ₀) 1]))
  have hB : min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      (8 : ℝ) * 10 ^ 15 * D * max (D / Δ₀) 1 *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
      (1 : ℝ) * 10 ^ 15 * D * (x.1.n : ℝ) * x.1.δEff := by
    have hmul : (4 : ℝ) * 10 ^ 15 * D *
        Real.sqrt (max (gammaKappa x.1.toDigraph π
          (vertexCostCapacities x.1.toDigraph (fun v => ((deg Γ v : ℝ) + 1)⁻¹)
            (fun _ => by positivity)) (5 / 3)) 1) *
        Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) ≤
        (8 : ℝ) * 10 ^ 15 * D * max (D / Δ₀) 1 *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ (4 : ℝ) * 10 ^ 15 * D))
        (Real.sqrt_nonneg (2 * (x.1.m : ℝ) + (x.1.n : ℝ)))
      linarith
    linarith
  exact ⟨hl, hbal, hB, wa_minOutBnd_to_componentSep x.2.n_ge_two hbi _ hbal hB⟩

end UnrestrictedAvgDistortion

end Formalgo.Algorithms.DirectedSpectralCuts.Word
