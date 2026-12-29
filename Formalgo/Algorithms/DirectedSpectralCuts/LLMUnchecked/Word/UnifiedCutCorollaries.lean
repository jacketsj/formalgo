import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DualCostCutRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DegreeSignRoundRisk
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.ArbitraryH
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.PaddedTaRounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.AvgDistortionGeneric
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MinorFreeEigen
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.UnconditionalMinorFree
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.UnconditionalGenus
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.BallGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.KNNGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereGraphs
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereSeparators
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SpecialClasses

set_option linter.all false

/-!
# Compiled Word-RAM Dual-Cost & Parameter-Free Unified Vertex-Cut Corollaries

Clean corollary bridge lifting the unconditional `Õ(n + m)` Monte Carlo Word-RAM solvers
`tDirectedSpectralCut`, `tDualCostSpectralCut`, and `tUnifiedVertexCut` to explicit balanced
vertex-cut bounds and two-sided Cheeger inequalities across all structural and geometric graph
families:

1. **Dual-Cost Vertex-Cut Corollaries (`tDualCostSpectralCut`)**:
   - `tDualCostSpectralCut_kSubdivInducedMinorFree`:
     `K_h^{(1)}`-induced-minor-free graphs with hereditary average-distortion-`D` line embeddings
     at factor-2 rational approximations to `1 / (deg_Γ(v) + 1)`, yielding out-boundary size
     `O(D h √(log(m + 2)) √(2 m + n) + n δ)`.
   - `tDualCostSpectralCut_lineAvgDistortion`:
     generic hereditary average-distortion-`D` line-embeddable classes (not restricted to
     induced-minor-free graphs!).
   - `tDualCostSpectralCut_ballGraph_degPow_approx`:
     arbitrary ball-intersection graphs in `ℝ^d` for ALL `2 ≤ d` (`4 ≤ n`, NO ply bound, ZERO
     `d`-dependence!) at factor-2 rational approximations to `(deg_Γ(v) + 1)^{-2/d}`.
   - `tDualCostSpectralCut_mixedBallSphere_nested_degPow_approx`:
     `L`-nested mixed ball–sphere graphs in `ℝ^d` for ALL `2 ≤ d`, `1 ≤ L` (`4 ≤ n`, NO ply
     bound, ZERO `d`-dependence!).

2. **Parameter-Free Simultaneous Corollaries (`tUnifiedVertexCut`)**:
   - `tUnifiedVertexCut_simultaneous`: ONE single compiled parameter-free `Õ(n + m)` Word-RAM
     algorithm taking ONLY `(n, m, U, delta, tail, head)` simultaneously achieves balanced
     out-boundary bounds across ALL 15 graph classes:
     (a) forests, (b) planar graphs, (c) bounded genus `g`, (d) `K_h`-minor-free graphs,
     (e) `p`-ply ball graphs, (f) `k`-NN graphs (zero `d`-dep), (g) general sparse ball graphs
     (`4 ≤ d`, zero `d`-dep), (h) `L`-nested mixed ball–sphere graphs (`4 ≤ d`, zero `d`-dep),
     (i) unconditional arbitrary mixed ball–sphere & hollow sphere graphs (`2 ≤ d`, sub-`√d`),
     (j) `K_h^{(1)}`-induced-minor-free graphs with hereditary average-distortion-`D` line
     embeddings, (k) hereditary-`s`-separable sparse graphs, (l) kissing sphere graphs (`2 ≤ d`),
     (m) general ball graphs in ALL `2 ≤ d` (no ply bound), (n) `L`-nested mixed ball–sphere
     graphs in ALL `2 ≤ d` (no ply bound), and (o) generic hereditary average-distortion-`D`
     line-embeddable classes.
   - `tUnifiedVertexCut_kSubdivInducedMinorFree` & `tUnifiedVertexCut_lineAvgDistortion`:
     standalone one-line projections.

3. **Two-Sided Directed Cheeger & Direct `tDirectedSpectralCut` Specializations**:
   - `gammaInfty_le_four_minExpansion`, `directed_cheeger_vertex_twoSided`,
     `directed_cheeger_edge_twoSided`: full two-sided Cheeger inequalities.
   - `tDirectedSpectralCut_vertexExpansion`: direct companion to
     `tDirectedSpectralCut_edgeConductance`.
   - `tDirectedSpectralCut_vs_optSeparator`: compares against ANY single `2/3`-component
     separator `Z` with NO hereditary hypothesis (`O(√(OPT_{2/3}(G) · n · Ξ(G)) + n δ)`).
-/

set_option autoImplicit false

namespace BlockFlow.Word.DirectedSpectral

open Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word

/-! ## Section 1: Dual-Cost Vertex-Cut Helpers -/

private theorem capacities_eq_of_fields' {n m : ℕ}
    {G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m}
    {c1 c2 : Capacities G} (hV : c1.cV = c2.cV) (hE : c1.cE = c2.cE) : c1 = c2 := by
  cases c1; cases c2; simp only at hV hE; subst hV; subst hE; rfl

private theorem directedCut_toCapacities_eq_vertexCost (d : DirectedCutData) (h : d.Valid)
    (hcV_pos : ∀ v : Fin d.n, 0 < d.cVNum v) (hcE_zero : ∀ e : Fin d.m, d.cENum e = 0) :
    let cV : Fin d.n → ℝ := fun v => (d.cVNum v : ℝ) / (d.U : ℝ)
    have hcV : ∀ v : Fin d.n, 0 < cV v := fun v =>
      div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast h.U_pos)
    d.toCapacities h = vertexCostCapacities d.toDigraph cV hcV := by
  intro cV hcV
  refine capacities_eq_of_fields' (funext fun v => ?_) (funext fun e => ?_)
  · unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
      DirectedCutData.toSpectralData vertexCostCapacities
    dsimp only [cV]
    rw [if_neg (Nat.ne_of_gt (hcV_pos v))]
  · unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
      DirectedCutData.toSpectralData vertexCostCapacities
    dsimp only
    rw [if_pos (hcE_zero e)]

private theorem directedCut_kappa_five_thirds (x : DirectedCutInput)
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    x.1.effKappa = 5 / 3 ∧
    512 * x.1.effKappa = 2560 / 3 ∧
    1 / (cutBalanceConst * x.1.effKappa) = 3 / (5 * cutBalanceConst) ∧
    x.1.targetGamma x.2 =
      gammaKappa x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) (5 / 3) := by
  have heff : x.1.effKappa = 5 / 3 := by
    unfold DirectedCutData.effKappa
    rw [if_neg hk, hκ]
  have h512 : 512 * x.1.effKappa = 2560 / 3 := by rw [heff]; norm_num
  have hbal : 1 / (cutBalanceConst * x.1.effKappa) = 3 / (5 * cutBalanceConst) := by
    rw [heff]; unfold cutBalanceConst; norm_num
  have htg : x.1.targetGamma x.2 =
      gammaKappa x.1.toDigraph (x.1.toMeasure x.2) (x.1.toCapacities x.2) (5 / 3) := by
    unfold DirectedCutData.targetGamma
    rw [if_neg hk, hκ]
  exact ⟨heff, h512, hbal, htg⟩

private theorem embedCost_vertexCost_le_mul {n m k : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m)
    {cV₁ cV₂ : Fin n → ℝ} (hcV₁ : ∀ v, 0 < cV₁ v) (hcV₂ : ∀ v, 0 < cV₂ v)
    {α : ℝ} (hα : 0 < α) (hle : ∀ v : Fin n, cV₁ v ≤ α * cV₂ v)
    (f : Fin n → Fin k → ℝ) :
    embedCost G (vertexCostCapacities G cV₁ hcV₁) f ≤
      α * embedCost G (vertexCostCapacities G cV₂ hcV₂) f := by
  apply embedCost_le
  intro z hz
  let z' : Fin m → ℝ := fun e => (1 / α) * z e
  have hz' : z' ∈ Circulations G (vertexCostCapacities G cV₂ hcV₂) :=
    { nonneg := fun e => mul_nonneg (by positivity) (hz.nonneg e)
      capE := fun _ => trivial
      balanced := fun v => by
        have hin : G.inFlow z' v = (1 / α) * G.inFlow z v := by
          unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inFlow z'
          rw [← Finset.mul_sum]
        have hout : G.outFlow z' v = (1 / α) * G.outFlow z v := by
          unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outFlow z'
          rw [← Finset.mul_sum]
        rw [hin, hout, hz.balanced v]
      capV := fun v => by
        change G.inFlow z' v ≤ cV₂ v
        have hin : G.inFlow z' v = (1 / α) * G.inFlow z v := by
          unfold Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.inFlow z'
          rw [← Finset.mul_sum]
        rw [hin]
        have h1 : (1 / α) * G.inFlow z v ≤ (1 / α) * (α * cV₂ v) :=
          mul_le_mul_of_nonneg_left ((hz.capV v).trans (hle v)) (by positivity)
        have h2 : (1 / α) * (α * cV₂ v) = cV₂ v := by field_simp [ne_of_gt hα]
        linarith }
  have hsum : ∑ e : Fin m, z e * sqDist f (G.tail e) (G.head e) =
      α * ∑ e : Fin m, z' e * sqDist f (G.tail e) (G.head e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _; dsimp only [z']
    field_simp [ne_of_gt hα]
  rw [hsum]
  exact mul_le_mul_of_nonneg_left
    (le_embedCost G (vertexCostCapacities G cV₂ hcV₂) f hz') (le_of_lt hα)

private theorem gammaKappa_vertexCost_le_mul {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m)
    (π : ProbMeasure n) {cV₁ cV₂ : Fin n → ℝ}
    (hcV₁ : ∀ v, 0 < cV₁ v) (hcV₂ : ∀ v, 0 < cV₂ v)
    {α κ : ℝ} (hα : 0 < α) (hle : ∀ v : Fin n, cV₁ v ≤ α * cV₂ v)
    (hne : ∃ f₀ : Fin n → Fin n → ℝ, IsBalanced π κ f₀) :
    gammaKappa G π (vertexCostCapacities G cV₁ hcV₁) κ ≤
      α * gammaKappa G π (vertexCostCapacities G cV₂ hcV₂) κ := by
  let c₁ := vertexCostCapacities G cV₁ hcV₁
  let c₂ := vertexCostCapacities G cV₂ hcV₂
  obtain ⟨f₀, hf₀⟩ := hne
  have hS₂_ne : { r : ℝ | ∃ f : Fin n → Fin n → ℝ,
      IsBalanced π κ f ∧ r = embedCost G c₂ f }.Nonempty :=
    ⟨embedCost G c₂ f₀, f₀, hf₀, rfl⟩
  have hdiv_le : gammaKappa G π c₁ κ / α ≤ gammaKappa G π c₂ κ := by
    refine le_csInf hS₂_ne ?_
    rintro r ⟨f, hf, rfl⟩
    rw [div_le_iff₀ hα]
    have h1 := gammaKappa_le_of_balanced G π c₁ hf
    have h2 := embedCost_vertexCost_le_mul G hcV₁ hcV₂ hα hle f
    linarith
  exact ((div_le_iff₀ hα).mp hdiv_le).trans_eq (mul_comm _ _)

private theorem exists_balanced_five_thirds_uniform' {n : ℕ} (hn : 4 ≤ n)
    {π : ProbMeasure n} (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    ∃ f₀ : Fin n → Fin n → ℝ, IsBalanced π (5 / 3) f₀ := by
  refine (exists_isBalanced_iff π (by norm_num : (1 : ℝ) ≤ 5 / 3)).mpr ⟨by omega, fun v => ?_⟩
  rw [hπ v]
  have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  linarith

private theorem sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Reusable bridge converting `DirectedCutInput.acceptsDual` plus upper bounds
`targetGamma ≤ G_ub` and `∑ U / cVNum ≤ S_ub` into explicit balance, uniform directed vertex
expansion, and out-boundary cardinality bounds (canceling `1 / n` cleanly!). -/
theorem acceptsDual_bound_of_gamma_le (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.acceptsDual x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    (hcV_pos : ∀ v : Fin x.1.n, 0 < x.1.cVNum v)
    (hcE_zero : ∀ e : Fin x.1.m, x.1.cENum e = 0)
    {G_ub S_ub : ℝ}
    (hgam : x.1.targetGamma x.2 ≤ G_ub)
    (hsum : ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ) ≤ S_ub) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        64 * (dualSignEdgeFactor x.1.m (2560 / 3) *
          Real.sqrt (3 * (G_ub + x.1.δ) * S_ub) / (x.1.n : ℝ)) + 64 * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          Real.sqrt (3 * (G_ub + x.1.δ) * S_ub) + 64 * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  obtain ⟨_, h512, hbal_eq, _⟩ := directedCut_kappa_five_thirds x hk hκ
  have hbal : 3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) := by
    have h := hacc.2.1; rwa [hbal_eq] at h
  have hexp0 := hacc.2.2 ⟨Γ, hbi⟩ hπ hcV_pos hcE_zero
  rw [h512] at hexp0
  have hgam_nn : 0 ≤ x.1.targetGamma x.2 :=
    (x.2.toSpectralData_valid x.2.U_pos le_rfl).targetGamma_nonneg
  have hdel_nn : 0 ≤ x.1.δ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsum_nn : 0 ≤ ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ) :=
    Finset.sum_nonneg fun v _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hprod : 3 * (x.1.targetGamma x.2 + x.1.δ) *
      (∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ)) ≤ 3 * (G_ub + x.1.δ) * S_ub :=
    mul_le_mul (by linarith) hsum hsum_nn (by linarith)
  have hsqrt := Real.sqrt_le_sqrt hprod
  have hfac_nn : 0 ≤ dualSignEdgeFactor x.1.m (2560 / 3) :=
    dualSignEdgeFactor_nonneg x.1.m (2560 / 3)
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by
    have := x.2.n_ge_two; exact_mod_cast (by omega : 0 < x.1.n)
  have hexp : directedVertexExpansion G π S ≤
      64 * (dualSignEdgeFactor x.1.m (2560 / 3) *
        Real.sqrt (3 * (G_ub + x.1.δ) * S_ub) / (x.1.n : ℝ)) + 64 * x.1.δ := by
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt hfac_nn) (le_of_lt hn_pos)
    linarith
  have hbal_pos : 0 < min (π.measure S) (π.measure Sᶜ) :=
    lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
  have hcard := min_outBoundary_card_le_of_directedVertexExpansion hπ S hexp hbal_pos
  have hcard_eq : (x.1.n : ℝ) *
      (64 * (dualSignEdgeFactor x.1.m (2560 / 3) *
        Real.sqrt (3 * (G_ub + x.1.δ) * S_ub) / (x.1.n : ℝ)) + 64 * x.1.δ) =
      64 * dualSignEdgeFactor x.1.m (2560 / 3) *
        Real.sqrt (3 * (G_ub + x.1.δ) * S_ub) + 64 * (x.1.n : ℝ) * x.1.δ := by
    field_simp [ne_of_gt hn_pos]
  exact ⟨hbal, hexp, hcard.trans_eq hcard_eq⟩

/-! ## Section 2: Compiled `tDualCostSpectralCut` Corollaries -/

/-- Acceptance-level dual-cost vertex-cut bound for `K_h^{(1)}`-induced-minor-free graphs with
hereditary average-distortion-`D` line embeddings at factor-2 rational inverse-degree costs. -/
theorem acceptsDual_kSubdivInducedMinorFree (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    (hcV_pos : ∀ v : Fin x.1.n, 0 < x.1.cVNum v)
    (hcE_zero : ∀ e : Fin x.1.m, x.1.cENum e = 0)
    (hcV_lo : ∀ v : Fin x.1.n,
      1 / (2 * ((deg Γ v : ℝ) + 1)) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ))
    (hcV_hi : ∀ v : Fin x.1.n,
      (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1))
    {h : ℕ} (hh : 2 ≤ h) (hfree : IsKSubdivInducedMinorFree h Γ)
    {D : ℝ} (hD : 0 < D) (hline : HasHereditaryLineAvgDistortion Γ D) :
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
            ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) + 64 * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  let cV : Fin x.1.n → ℝ := fun v => (x.1.cVNum v : ℝ) / (x.1.U : ℝ)
  have hcV : ∀ v : Fin x.1.n, 0 < cV v := fun v =>
    div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast x.2.U_pos)
  have hpi4 : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 4 := fun v => by
    rw [hπ v]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn4)
  have hdegC : ∀ v : Fin x.1.n, (deg Γ v : ℝ) * cV v ≤ 2 := fun v => by
    have hd_nn : (0 : ℝ) ≤ (deg Γ v : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left (hcV_hi v) hd_nn
    have h2 : (deg Γ v : ℝ) * (2 / ((deg Γ v : ℝ) + 1)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    exact h1.trans h2
  have hgam_le : x.1.targetGamma x.2 ≤ 640000 * D ^ 2 * (h : ℝ) ^ 2 := by
    rw [(directedCut_kappa_five_thirds x hk hκ).2.2.2,
      directedCut_toCapacities_eq_vertexCost x.1 x.2 hcV_pos hcE_zero]
    have h1 := kSubdivInducedMinorFree_gamma_balanced_le hh hbi hfree hD hline
      (x.1.toMeasure x.2) hpi4 hcV (by norm_num : (0 : ℝ) < 2) hdegC
    linarith
  have hsum_le : ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ) ≤
      2 * ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro v _
    have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / (2 * ((deg Γ v : ℝ) + 1)))
      (hcV_lo v)
    rw [one_div_div, one_div_one_div] at hinv
    exact hinv
  have hres := acceptsDual_bound_of_gamma_le x y hacc hbi hπ hk hκ hcV_pos hcE_zero
    hgam_le hsum_le
  have h6 : 3 * (640000 * D ^ 2 * (h : ℝ) ^ 2 + x.1.δ) *
      (2 * ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) =
      6 * (640000 * D ^ 2 * (h : ℝ) ^ 2 + x.1.δ) *
        ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) := by ring
  simpa only [h6] using hres

/-- **Compiled Word-RAM Dual-Cost Vertex Cut for `K_h^{(1)}`-Induced-Minor-Free Graphs**:
direct `.mono` lift of `tDualCostSpectralCut a` giving balanced cuts of out-boundary size
`O(D h √(log(m + 2)) √(2 m + n) + n δ)` at any factor-2 rational inverse-degree costs. -/
theorem tDualCostSpectralCut_kSubdivInducedMinorFree (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.acceptsDual x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        (∀ v : Fin x.1.n, 0 < x.1.cVNum v) →
        (∀ e : Fin x.1.m, x.1.cENum e = 0) →
        (∀ v : Fin x.1.n, 1 / (2 * ((deg Γ v : ℝ) + 1)) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ)) →
        (∀ v : Fin x.1.n, (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1)) →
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
  (tDualCostSpectralCut a).mono fun x y hacc =>
    ⟨hacc, fun hn4 {_Γ} hbi hπ hk hκ hcV_pos hcE_zero hcV_lo hcV_hi {_h} hh hfree {_D} hD hline =>
      acceptsDual_kSubdivInducedMinorFree x y hacc hn4 hbi hπ hk hκ hcV_pos hcE_zero
        hcV_lo hcV_hi hh hfree hD hline⟩

/-- Shared degree-power reciprocal sum and square-root simplification helper for `2 ≤ d`
ball and `L`-nested mixed ball–sphere graphs (ZERO `d`-dependence!). -/
private theorem degPow_sqrt_bound {n d : ℕ} (hn : 4 ≤ n) (_hd2 : 2 ≤ d)
    (Γ : SimpleGraph (Fin n)) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ) :
    Real.sqrt (3 * (A * (n : ℝ) ^ (1 - (2 : ℝ) / d) + δ) *
      ((n : ℝ) ^ (1 - (2 : ℝ) / d) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d))) ≤
      (Real.sqrt (3 * A) * (n : ℝ) ^ (1 - (2 : ℝ) / d) +
        2 * Real.sqrt δ * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS_nn : 0 ≤ ∑ v : Fin n, ((deg Γ v : ℝ) + 1) :=
    Finset.sum_nonneg fun v _ => by positivity
  have hn_pow_nn : 0 ≤ (n : ℝ) ^ (1 - (2 : ℝ) / d) := Real.rpow_nonneg (le_of_lt hn_pos) _
  have hS_rpow_sq :
      Real.sqrt ((∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d)) =
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS_nn]; congr 1; ring
  have hn_rpow_sq :
      Real.sqrt ((n : ℝ) ^ (1 - (2 : ℝ) / d)) = (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]; congr 1; ring
  have hrew :
      3 * (A * (n : ℝ) ^ (1 - (2 : ℝ) / d) + δ) *
        ((n : ℝ) ^ (1 - (2 : ℝ) / d) *
          (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d)) =
      (3 * A * ((n : ℝ) ^ (1 - (2 : ℝ) / d)) ^ 2 +
        3 * δ * (n : ℝ) ^ (1 - (2 : ℝ) / d)) *
        (∑ v : Fin n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d) := by ring
  rw [hrew, Real.sqrt_mul (by positivity), hS_rpow_sq]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hS_nn _)
  have hA_sq : Real.sqrt (3 * A * ((n : ℝ) ^ (1 - (2 : ℝ) / d)) ^ 2) =
      Real.sqrt (3 * A) * (n : ℝ) ^ (1 - (2 : ℝ) / d) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hn_pow_nn]
  have hδ_sq : Real.sqrt (3 * δ * (n : ℝ) ^ (1 - (2 : ℝ) / d)) =
      Real.sqrt 3 * Real.sqrt δ * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), hn_rpow_sq]
  calc
    Real.sqrt (3 * A * ((n : ℝ) ^ (1 - (2 : ℝ) / d)) ^ 2 +
        3 * δ * (n : ℝ) ^ (1 - (2 : ℝ) / d))
        ≤ Real.sqrt (3 * A * ((n : ℝ) ^ (1 - (2 : ℝ) / d)) ^ 2) +
            Real.sqrt (3 * δ * (n : ℝ) ^ (1 - (2 : ℝ) / d)) :=
          sqrt_add_le' (by positivity) (by positivity)
    _ = Real.sqrt (3 * A) * (n : ℝ) ^ (1 - (2 : ℝ) / d) +
          Real.sqrt 3 * Real.sqrt δ * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) := by
          rw [hA_sq, hδ_sq]
    _ ≤ Real.sqrt (3 * A) * (n : ℝ) ^ (1 - (2 : ℝ) / d) +
          2 * Real.sqrt δ * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) := by
          have hs3 : Real.sqrt 3 ≤ 2 := by
            rw [Real.sqrt_le_iff]; norm_num
          have hnn : 0 ≤ Real.sqrt δ * (n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d) :=
            mul_nonneg (Real.sqrt_nonneg δ) (Real.rpow_nonneg (le_of_lt hn_pos) _)
          nlinarith

/-- Acceptance-level dual-cost vertex-cut bound for ALL general ball graphs in `ℝ^d`
(`2 ≤ d`, `4 ≤ n`, NO ply bound, ZERO `d`-dependence!). -/
theorem acceptsDual_ballGraph_degPow_approx (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n) {d : ℕ} (hd2 : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hball : IsBallGraph d Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    (hcV_pos : ∀ v : Fin x.1.n, 0 < x.1.cVNum v)
    (hcE_zero : ∀ e : Fin x.1.m, x.1.cENum e = 0)
    (hcV_lo : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ))
    (hcV_hi : ∀ v : Fin x.1.n,
      (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)) :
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
        64 * dualSignEdgeFactor x.1.m (2560 / 3) * M_ball + 64 * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  let cV : Fin x.1.n → ℝ := fun v => (x.1.cVNum v : ℝ) / (x.1.U : ℝ)
  have hcV : ∀ v : Fin x.1.n, 0 < cV v := fun v =>
    div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast x.2.U_pos)
  let w : Fin x.1.n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
  have hw : ∀ v : Fin x.1.n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
  have hgam_le : x.1.targetGamma x.2 ≤ 4194304 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) := by
    rw [(directedCut_kappa_five_thirds x hk hκ).2.2.2,
      directedCut_toCapacities_eq_vertexCost x.1 x.2 hcV_pos hcE_zero]
    have h1 := gammaKappa_vertexCost_le_mul x.1.toDigraph (x.1.toMeasure x.2) hcV hw
      (by norm_num : (0 : ℝ) < 2) hcV_hi (exists_balanced_five_thirds_uniform' hn4 hπ)
    have h2 := ballGraph_gamma_balanced_degPow_le hn4 hd2 hbi hball hπ
    linarith
  have hsum_le : ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ) ≤
      (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d) := by
    calc
      ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ)
          = ∑ v : Fin x.1.n, 1 / cV v :=
            Finset.sum_congr rfl fun v _ => by dsimp only [cV]; rw [one_div_div]
      _ ≤ ∑ v : Fin x.1.n, 1 / w v :=
            Finset.sum_le_sum fun v _ => one_div_le_one_div_of_le (hw v) (hcV_lo v)
      _ = ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ ((2 : ℝ) / d) :=
            Finset.sum_congr rfl fun v _ => by
              dsimp only [w]
              rw [show -(2 : ℝ) / d = -((2 : ℝ) / d) by ring,
                Real.rpow_neg (by positivity), one_div, inv_inv]
      _ ≤ (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
            (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d) :=
            sum_rpow_le_of_le_one (by omega) (by positivity) h2d_le1 (fun v => by positivity)
  obtain ⟨hbal, hexp, hcard⟩ := acceptsDual_bound_of_gamma_le x y hacc hbi hπ hk hκ
    hcV_pos hcE_zero hgam_le hsum_le
  have hdel_nn : 0 ≤ x.1.δ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsq1 := degPow_sqrt_bound hn4 hd2 Γ (A := 4194304) (by norm_num) hdel_nn
  have hs_le : Real.sqrt (3 * 4194304) ≤ 4096 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hS_nn : 0 ≤ (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun v _ => by positivity) _
  have hn_pow_nn : 0 ≤ (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq_final :
      Real.sqrt (3 * (4194304 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) + x.1.δ) *
        ((x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
          (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d))) ≤
        (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
          2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
          (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) :=
    hsq1.trans (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hs_le hn_pow_nn) le_rfl) hS_nn)
  have hfac_nn : 0 ≤ dualSignEdgeFactor x.1.m (2560 / 3) :=
    dualSignEdgeFactor_nonneg x.1.m (2560 / 3)
  have hn_nn : (0 : ℝ) ≤ (x.1.n : ℝ) := Nat.cast_nonneg _
  refine ⟨hbal, ?_, ?_⟩
  · have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_final hfac_nn) hn_nn
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hsq_final hfac_nn
    linarith

/-- **Compiled Word-RAM Dual-Cost Vertex Cut for General Ball Graphs (`2 ≤ d`, `4 ≤ n`,
ZERO `d`-dependence!)**:
direct `.mono` lift of `tDualCostSpectralCut a` at factor-2 rational approximations to
`(deg_Γ(v) + 1)^{-2/d}`, giving `O(√(log(m + 2)) (2 m + n)^{1/d} n^{1 - 2/d} + ...)`
for EVERY dimension `d ≥ 2` with NO ply assumption. -/
theorem tDualCostSpectralCut_ballGraph_degPow_approx (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.acceptsDual x y ∧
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
  (tDualCostSpectralCut a).mono fun x y hacc =>
    ⟨hacc, fun hn4 {_d} hd2 {_Γ} hbi hball hπ hk hκ hcV_pos hcE_zero hcV_lo hcV_hi =>
      acceptsDual_ballGraph_degPow_approx x y hacc hn4 hd2 hbi hball hπ hk hκ
        hcV_pos hcE_zero hcV_lo hcV_hi⟩

/-- Acceptance-level dual-cost vertex-cut bound for ALL `L`-nested mixed ball–sphere graphs in
`ℝ^d` (`2 ≤ d`, `1 ≤ L`, `4 ≤ n`, NO ply bound, ZERO `d`-dependence!). -/
theorem acceptsDual_mixedBallSphere_nested_degPow_approx (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n) {d L : ℕ} (hd2 : 2 ≤ d) (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin d)}
    {r : Fin x.1.n → ℝ} (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    (hcV_pos : ∀ v : Fin x.1.n, 0 < x.1.cVNum v)
    (hcE_zero : ∀ e : Fin x.1.m, x.1.cENum e = 0)
    (hcV_lo : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ))
    (hcV_hi : ∀ v : Fin x.1.n,
      (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let M_mix : ℝ :=
      (3072 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
        2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d)
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        64 * (dualSignEdgeFactor x.1.m (2560 / 3) * M_mix / (x.1.n : ℝ)) + 64 * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        64 * dualSignEdgeFactor x.1.m (2560 / 3) * M_mix + 64 * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  let cV : Fin x.1.n → ℝ := fun v => (x.1.cVNum v : ℝ) / (x.1.U : ℝ)
  have hcV : ∀ v : Fin x.1.n, 0 < cV v := fun v =>
    div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast x.2.U_pos)
  let w : Fin x.1.n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / d)
  have hw : ∀ v : Fin x.1.n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2d_le1 : (2 : ℝ) / d ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hd2)
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hgam_le : x.1.targetGamma x.2 ≤
      (2097152 * (L : ℝ) ^ ((2 : ℝ) / d)) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) := by
    rw [(directedCut_kappa_five_thirds x hk hκ).2.2.2,
      directedCut_toCapacities_eq_vertexCost x.1 x.2 hcV_pos hcE_zero]
    have h1 := gammaKappa_vertexCost_le_mul x.1.toDigraph (x.1.toMeasure x.2) hcV hw
      (by norm_num : (0 : ℝ) < 2) hcV_hi (exists_balanced_five_thirds_uniform' hn4 hπ)
    have h2 := mixedBallSphere_nested_gamma_balanced_le hn4 hd2 hL hbi hr hadj hh hπ
    linarith
  have hsum_le : ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ) ≤
      (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d) := by
    calc
      ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ)
          = ∑ v : Fin x.1.n, 1 / cV v :=
            Finset.sum_congr rfl fun v _ => by dsimp only [cV]; rw [one_div_div]
      _ ≤ ∑ v : Fin x.1.n, 1 / w v :=
            Finset.sum_le_sum fun v _ => one_div_le_one_div_of_le (hw v) (hcV_lo v)
      _ = ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ ((2 : ℝ) / d) :=
            Finset.sum_congr rfl fun v _ => by
              dsimp only [w]
              rw [show -(2 : ℝ) / d = -((2 : ℝ) / d) by ring,
                Real.rpow_neg (by positivity), one_div, inv_inv]
      _ ≤ (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
            (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d) :=
            sum_rpow_le_of_le_one (by omega) (by positivity) h2d_le1 (fun v => by positivity)
  obtain ⟨hbal, hexp, hcard⟩ := acceptsDual_bound_of_gamma_le x y hacc hbi hπ hk hκ
    hcV_pos hcE_zero hgam_le hsum_le
  have hdel_nn : 0 ≤ x.1.δ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hA_nn : 0 ≤ 2097152 * (L : ℝ) ^ ((2 : ℝ) / d) := by positivity
  have hsq1 := degPow_sqrt_bound hn4 hd2 Γ hA_nn hdel_nn
  have hL_sq : Real.sqrt (3 * (2097152 * (L : ℝ) ^ ((2 : ℝ) / d))) ≤
      3072 * (L : ℝ) ^ ((1 : ℝ) / d) := by
    rw [show 3 * (2097152 * (L : ℝ) ^ ((2 : ℝ) / d)) =
        (3 * 2097152) * (L : ℝ) ^ ((2 : ℝ) / d) by ring,
      Real.sqrt_mul (by norm_num)]
    have hLpow : Real.sqrt ((L : ℝ) ^ ((2 : ℝ) / d)) = (L : ℝ) ^ ((1 : ℝ) / d) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_nn]; congr 1; ring
    rw [hLpow]
    have hc_le : Real.sqrt (3 * 2097152) ≤ 3072 := by rw [Real.sqrt_le_iff]; norm_num
    exact mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hL_nn _)
  have hS_nn : 0 ≤ (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun v _ => by positivity) _
  have hn_pow_nn : 0 ≤ (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsq_final :
      Real.sqrt (3 * (2097152 * (L : ℝ) ^ ((2 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
          x.1.δ) *
        ((x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) *
          (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((2 : ℝ) / d))) ≤
        (3072 * (L : ℝ) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / d) +
          2 * Real.sqrt x.1.δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / d)) *
          (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / d) :=
    hsq1.trans (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hL_sq hn_pow_nn) le_rfl) hS_nn)
  have hfac_nn : 0 ≤ dualSignEdgeFactor x.1.m (2560 / 3) :=
    dualSignEdgeFactor_nonneg x.1.m (2560 / 3)
  have hn_nn : (0 : ℝ) ≤ (x.1.n : ℝ) := Nat.cast_nonneg _
  refine ⟨hbal, ?_, ?_⟩
  · have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_final hfac_nn) hn_nn
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hsq_final hfac_nn
    linarith

/-- **Compiled Word-RAM Dual-Cost Vertex Cut for `L`-Nested Mixed Ball–Sphere Graphs (`2 ≤ d`,
`1 ≤ L`, `4 ≤ n`, ZERO `d`-dependence!)**:
direct `.mono` lift of `tDualCostSpectralCut a` at factor-2 rational approximations to
`(deg_Γ(v) + 1)^{-2/d}`, giving `O(L^{1/d} √(log(m + 2)) (2 m + n)^{1/d} n^{1 - 2/d} + ...)`
for EVERY dimension `d ≥ 2` with NO ply assumption. -/
theorem tDualCostSpectralCut_mixedBallSphere_nested_degPow_approx (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.acceptsDual x y ∧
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
              64 * dualSignEdgeFactor x.1.m (2560 / 3) * M_mix + 64 * (x.1.n : ℝ) * x.1.δ)) a :=
  (tDualCostSpectralCut a).mono fun x y hacc =>
    ⟨hacc, fun hn4 {_d _L} hd2 hL {_Γ} hbi {_isBall _c _r} hr hadj hh hπ hk hκ
        hcV_pos hcE_zero hcV_lo hcV_hi =>
      acceptsDual_mixedBallSphere_nested_degPow_approx x y hacc hn4 hd2 hL hbi hr hadj hh
        hπ hk hκ hcV_pos hcE_zero hcV_lo hcV_hi⟩

/-- **Acceptance-level unconditional `d = 3` mixed ball–sphere dual-cost vertex-cut bound at
inverse-degree costs (ZERO nesting height `L`, ZERO ply!)**:
from `mixedBallSphere_unconditional_gamma3_invDeg_le` (`γ_{5/3} ≤ 33554432 D^{1/3}`), achieves
out-boundary cardinality
`64 * dualSignEdgeFactor * (16384 * D^{2/3} + 2 * √δ * √D) + 64 * n * δ = Õ((2 m + n)^{2/3})`,
which is optimal `Õ(n^{2/3})` on sparse 3D mixed ball–sphere graphs! -/
theorem acceptsDual_mixedBallSphere3_unconditional_invDeg (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hmix : IsMixedBallSphereGraph 3 Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    (hcV_pos : ∀ v : Fin x.1.n, 0 < x.1.cVNum v)
    (hcE_zero : ∀ e : Fin x.1.m, x.1.cENum e = 0)
    (hcV_lo : ∀ v : Fin x.1.n,
      1 / ((deg Γ v : ℝ) + 1) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ))
    (hcV_hi : ∀ v : Fin x.1.n,
      (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1)) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
    let M3 : ℝ := 16384 * D ^ ((2 : ℝ) / 3) + 2 * Real.sqrt x.1.δ * Real.sqrt D
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        64 * (dualSignEdgeFactor x.1.m (2560 / 3) * M3 / (x.1.n : ℝ)) + 64 * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        64 * dualSignEdgeFactor x.1.m (2560 / 3) * M3 + 64 * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  let cV : Fin x.1.n → ℝ := fun v => (x.1.cVNum v : ℝ) / (x.1.U : ℝ)
  have hcV : ∀ v : Fin x.1.n, 0 < cV v := fun v =>
    div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast x.2.U_pos)
  let w : Fin x.1.n → ℝ := fun v => ((deg Γ v : ℝ) + 1)⁻¹
  have hw : ∀ v : Fin x.1.n, 0 < w v := fun v => inv_pos.mpr (by positivity)
  set D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  have hgam_le : x.1.targetGamma x.2 ≤ 67108864 * D ^ ((1 : ℝ) / 3) := by
    rw [(directedCut_kappa_five_thirds x hk hκ).2.2.2,
      directedCut_toCapacities_eq_vertexCost x.1 x.2 hcV_pos hcE_zero]
    have h1 := gammaKappa_vertexCost_le_mul x.1.toDigraph (x.1.toMeasure x.2) hcV hw
      (by norm_num : (0 : ℝ) < 2) (fun v => by simpa [cV, w, div_eq_mul_inv] using hcV_hi v)
      (exists_balanced_five_thirds_uniform' hn4 hπ)
    have h2 := mixedBallSphere_unconditional_gamma3_invDeg_le hn4 hbi hmix hπ
    linarith
  have hsum_le : ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ) ≤ D := by
    calc ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ)
        = ∑ v : Fin x.1.n, 1 / cV v :=
          Finset.sum_congr rfl fun v _ => by dsimp only [cV]; rw [one_div_div]
      _ ≤ ∑ v : Fin x.1.n, 1 / (1 / ((deg Γ v : ℝ) + 1)) :=
          Finset.sum_le_sum fun v _ => one_div_le_one_div_of_le (by positivity) (hcV_lo v)
      _ = D := Finset.sum_congr rfl fun v _ => by rw [one_div_one_div]
  obtain ⟨hbal, hexp, hcard⟩ := acceptsDual_bound_of_gamma_le x y hacc hbi hπ hk hκ
    hcV_pos hcE_zero hgam_le hsum_le
  have hdel_nn : 0 ≤ x.1.δ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsq : Real.sqrt (3 * (67108864 * D ^ ((1 : ℝ) / 3) + x.1.δ) * D) ≤
      16384 * D ^ ((2 : ℝ) / 3) + 2 * Real.sqrt x.1.δ * Real.sqrt D := by
    have hrew : 3 * (67108864 * D ^ ((1 : ℝ) / 3) + x.1.δ) * D =
        (3 * 67108864) * (D ^ ((1 : ℝ) / 3) * D) + (3 * x.1.δ) * D := by ring
    rw [hrew]
    refine (sqrt_add_le' (by positivity) (by positivity)).trans (add_le_add ?_ ?_)
    · rw [Real.sqrt_mul (by norm_num)]
      have hc : Real.sqrt (3 * 67108864) ≤ 16384 := by rw [Real.sqrt_le_iff]; norm_num
      have hDp : Real.sqrt (D ^ ((1 : ℝ) / 3) * D) = D ^ ((2 : ℝ) / 3) := by
        by_cases hD0 : D = 0
        · rw [hD0, mul_zero, Real.sqrt_zero, Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0)]
        · have hDp0 : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
          conv_lhs => rw [show D ^ ((1 : ℝ) / 3) * D = D ^ ((4 : ℝ) / 3) by
            conv_lhs => rhs; rw [← Real.rpow_one D]
            rw [← Real.rpow_add hDp0]; congr 1; norm_num]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD_nn]; congr 1; norm_num
      rw [hDp]; exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hD_nn _)
    · rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      have hc : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hfac_nn : 0 ≤ dualSignEdgeFactor x.1.m (2560 / 3) :=
    dualSignEdgeFactor_nonneg x.1.m (2560 / 3)
  have hn_nn : (0 : ℝ) ≤ (x.1.n : ℝ) := Nat.cast_nonneg _
  refine ⟨hbal, ?_, ?_⟩
  · have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hfac_nn) hn_nn
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hsq hfac_nn
    linarith

/-- **Compiled Word-RAM Dual-Cost Vertex Cut for Arbitrary 3D Mixed Ball–Sphere Graphs
(ZERO nesting height `L`, ZERO ply!)**:
at factor-2 rational inverse-degree costs, achieves `Õ((2 m + n)^{2/3})` = optimal `Õ(n^{2/3})`
on sparse 3D mixed ball–sphere graphs. -/
theorem tDualCostSpectralCut_mixedBallSphere3_unconditional_invDeg (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.acceptsDual x y ∧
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
  (tDualCostSpectralCut a).mono fun x y hacc =>
    ⟨hacc, fun hn4 {_Γ} hbi hmix hπ hk hκ hcV_pos hcE_zero hcV_lo hcV_hi =>
      acceptsDual_mixedBallSphere3_unconditional_invDeg x y hacc hn4 hbi hmix
        hπ hk hκ hcV_pos hcE_zero hcV_lo hcV_hi⟩

/-- **Acceptance-level unconditional `d = 3` mixed ball–sphere dual-cost vertex-cut bound at
`(deg + 1)^{-2/3}` costs (ZERO nesting height `L`, ZERO ply!)**:
from `mixedBallSphere_unconditional_gamma3_twoThirds_le` (`γ_{5/3} ≤ 33554432 D^{3/8}`), achieves
out-boundary cardinality
`64 * dualSignEdgeFactor * (16384 * D^{25/48} * n^{1/6} + 2 * √δ * D^{1/3} * n^{1/6}) + 64 * n * δ`,
beating `D^{2/3}` on denser 3D mixed ball–sphere graphs (`m ≫ n`)! -/
theorem acceptsDual_mixedBallSphere3_unconditional_twoThirds (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hmix : IsMixedBallSphereGraph 3 Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    (hcV_pos : ∀ v : Fin x.1.n, 0 < x.1.cVNum v)
    (hcE_zero : ∀ e : Fin x.1.m, x.1.cENum e = 0)
    (hcV_lo : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ))
    (hcV_hi : ∀ v : Fin x.1.n,
      (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3)) :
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
        64 * dualSignEdgeFactor x.1.m (2560 / 3) * M3' + 64 * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  let cV : Fin x.1.n → ℝ := fun v => (x.1.cVNum v : ℝ) / (x.1.U : ℝ)
  have hcV : ∀ v : Fin x.1.n, 0 < cV v := fun v =>
    div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast x.2.U_pos)
  let w : Fin x.1.n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3)
  have hw : ∀ v : Fin x.1.n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
  set D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  have hn_nn : (0 : ℝ) ≤ (x.1.n : ℝ) := Nat.cast_nonneg _
  have hgam_le : x.1.targetGamma x.2 ≤ 67108864 * D ^ ((3 : ℝ) / 8) := by
    rw [(directedCut_kappa_five_thirds x hk hκ).2.2.2,
      directedCut_toCapacities_eq_vertexCost x.1 x.2 hcV_pos hcE_zero]
    have h1 := gammaKappa_vertexCost_le_mul x.1.toDigraph (x.1.toMeasure x.2) hcV hw
      (by norm_num : (0 : ℝ) < 2) hcV_hi (exists_balanced_five_thirds_uniform' hn4 hπ)
    have h2 := mixedBallSphere_unconditional_gamma3_twoThirds_le hn4 hbi hmix hπ
    dsimp only at h2
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring))
  have hsum_le : ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ) ≤
      (x.1.n : ℝ) ^ ((1 : ℝ) / 3) * D ^ ((2 : ℝ) / 3) := by
    calc ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ)
        = ∑ v : Fin x.1.n, 1 / cV v :=
          Finset.sum_congr rfl fun v _ => by dsimp only [cV]; rw [one_div_div]
      _ ≤ ∑ v : Fin x.1.n, 1 / w v :=
          Finset.sum_le_sum fun v _ => one_div_le_one_div_of_le (hw v) (hcV_lo v)
      _ = ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) ^ ((2 : ℝ) / 3) :=
          Finset.sum_congr rfl fun v _ => by
            dsimp only [w]
            rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
              Real.rpow_neg (by positivity), one_div, inv_inv]
      _ ≤ (x.1.n : ℝ) ^ (1 - (2 : ℝ) / 3) * D ^ ((2 : ℝ) / 3) :=
          sum_rpow_le_of_le_one (by omega) (by norm_num) (by norm_num) (fun _ => by positivity)
      _ = (x.1.n : ℝ) ^ ((1 : ℝ) / 3) * D ^ ((2 : ℝ) / 3) := by norm_num
  obtain ⟨hbal, hexp, hcard⟩ := acceptsDual_bound_of_gamma_le x y hacc hbi hπ hk hκ
    hcV_pos hcE_zero hgam_le hsum_le
  have hdel_nn : 0 ≤ x.1.δ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsq_n : Real.sqrt ((x.1.n : ℝ) ^ ((1 : ℝ) / 3)) = (x.1.n : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_nn]; congr 1; norm_num
  have hsq : Real.sqrt (3 * (67108864 * D ^ ((3 : ℝ) / 8) + x.1.δ) *
        ((x.1.n : ℝ) ^ ((1 : ℝ) / 3) * D ^ ((2 : ℝ) / 3))) ≤
      (16384 * D ^ ((25 : ℝ) / 48) + 2 * Real.sqrt x.1.δ * D ^ ((1 : ℝ) / 3)) *
        (x.1.n : ℝ) ^ ((1 : ℝ) / 6) := by
    have hrew : 3 * (67108864 * D ^ ((3 : ℝ) / 8) + x.1.δ) *
        ((x.1.n : ℝ) ^ ((1 : ℝ) / 3) * D ^ ((2 : ℝ) / 3)) =
        ((3 * 67108864) * (D ^ ((3 : ℝ) / 8) * D ^ ((2 : ℝ) / 3)) +
          (3 * x.1.δ) * D ^ ((2 : ℝ) / 3)) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) := by ring
    rw [hrew, Real.sqrt_mul (by positivity), hsq_n]
    refine mul_le_mul_of_nonneg_right
      ((sqrt_add_le' (by positivity) (by positivity)).trans (add_le_add ?_ ?_))
      (Real.rpow_nonneg hn_nn _)
    · rw [Real.sqrt_mul (by norm_num)]
      have hc : Real.sqrt (3 * 67108864) ≤ 16384 := by rw [Real.sqrt_le_iff]; norm_num
      have hDp : Real.sqrt (D ^ ((3 : ℝ) / 8) * D ^ ((2 : ℝ) / 3)) = D ^ ((25 : ℝ) / 48) := by
        by_cases hD0 : D = 0
        · rw [hD0, Real.zero_rpow (by norm_num : (3 : ℝ) / 8 ≠ 0), zero_mul, Real.sqrt_zero,
            Real.zero_rpow (by norm_num : (25 : ℝ) / 48 ≠ 0)]
        · have hDp0 : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
          rw [← Real.rpow_add hDp0, Real.sqrt_eq_rpow, ← Real.rpow_mul hD_nn]
          congr 1; norm_num
      rw [hDp]; exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hD_nn _)
    · rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      have hc : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have hDp : Real.sqrt (D ^ ((2 : ℝ) / 3)) = D ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hD_nn]; congr 1; norm_num
      rw [hDp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (Real.rpow_nonneg hD_nn _)
  have hfac_nn : 0 ≤ dualSignEdgeFactor x.1.m (2560 / 3) :=
    dualSignEdgeFactor_nonneg x.1.m (2560 / 3)
  refine ⟨hbal, ?_, ?_⟩
  · have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hfac_nn) hn_nn
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hsq hfac_nn
    linarith

/-- **Compiled Word-RAM Dual-Cost Vertex Cut for Arbitrary 3D Mixed Ball–Sphere Graphs at
`(deg + 1)^{-2/3}` Costs (ZERO nesting height `L`, ZERO ply!)**:
achieves `Õ((2 m + n)^{25/48} n^{1/6})`. -/
theorem tDualCostSpectralCut_mixedBallSphere3_unconditional_twoThirds (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.acceptsDual x y ∧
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
  (tDualCostSpectralCut a).mono fun x y hacc =>
    ⟨hacc, fun hn4 {_Γ} hbi hmix hπ hk hκ hcV_pos hcE_zero hcV_lo hcV_hi =>
      acceptsDual_mixedBallSphere3_unconditional_twoThirds x y hacc hn4 hbi hmix
        hπ hk hκ hcV_pos hcE_zero hcV_lo hcV_hi⟩

/-- **Unconditional acceptance-level dual-cost vertex-cut bound for ARBITRARY
`H`-induced-minor-free graphs (`IsInducedMinorFree H Γ` alone, ZERO
`HasHereditaryLineAvgDistortion` assumption!)** at factor-2 rational inverse-degree costs:
via `ArbitraryH.inducedMinorFree_gamma_balanced_le`, achieves out-boundary size
`O(√(|V(H)| + |E(H)| + 1) · log(|V(H)| + |E(H)| + 2) · √(log(m + 2)) · √(2 m + n) + n δ)`. -/
theorem acceptsDual_inducedMinorFree_unconditional (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    (hcV_pos : ∀ v : Fin x.1.n, 0 < x.1.cVNum v)
    (hcE_zero : ∀ e : Fin x.1.m, x.1.cENum e = 0)
    (hcV_lo : ∀ v : Fin x.1.n,
      1 / (2 * ((deg Γ v : ℝ) + 1)) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ))
    (hcV_hi : ∀ v : Fin x.1.n,
      (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1))
    {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    (hfree : IsInducedMinorFree H Γ) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let D_H : ℝ := 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        64 * (dualSignEdgeFactor x.1.m (2560 / 3) *
          Real.sqrt (6 * (160000 * D_H ^ 2 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) + x.1.δ) *
            ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) / (x.1.n : ℝ)) + 64 * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          Real.sqrt (6 * (160000 * D_H ^ 2 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) + x.1.δ) *
            ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) + 64 * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  let cV : Fin x.1.n → ℝ := fun v => (x.1.cVNum v : ℝ) / (x.1.U : ℝ)
  have hcV : ∀ v : Fin x.1.n, 0 < cV v := fun v =>
    div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast x.2.U_pos)
  have hpi4 : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 4 := fun v => by
    rw [hπ v]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn4)
  have hdegC : ∀ v : Fin x.1.n, (deg Γ v : ℝ) * cV v ≤ 2 := fun v => by
    have hd_nn : (0 : ℝ) ≤ (deg Γ v : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left (hcV_hi v) hd_nn
    have h2 : (deg Γ v : ℝ) * (2 / ((deg Γ v : ℝ) + 1)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    exact h1.trans h2
  let D_H : ℝ := 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
  have hgam_le : x.1.targetGamma x.2 ≤
      160000 * D_H ^ 2 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) := by
    rw [(directedCut_kappa_five_thirds x hk hκ).2.2.2,
      directedCut_toCapacities_eq_vertexCost x.1 x.2 hcV_pos hcE_zero]
    have h1 := inducedMinorFree_gamma_balanced_le hbi hfree
      (x.1.toMeasure x.2) hpi4 hcV (by norm_num : (0 : ℝ) < 2) hdegC
    dsimp only [D_H]; linarith
  have hsum_le : ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ) ≤
      2 * ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 := one_div_le_one_div_of_le (by positivity) (hcV_lo v)
    rw [one_div_div, one_div_div, div_one] at h1
    exact h1
  have hres := acceptsDual_bound_of_gamma_le x y hacc hbi hπ hk hκ
    hcV_pos hcE_zero hgam_le hsum_le
  have hrew : 3 * (160000 * D_H ^ 2 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) + x.1.δ) *
      (2 * ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) =
      6 * (160000 * D_H ^ 2 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) + x.1.δ) *
        ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) := by ring
  simpa only [hrew] using hres

/-- **Unconditional Compiled Word-RAM Dual-Cost Vertex Cut for ARBITRARY `H`-Induced-Minor-Free
Graphs (`tDualCostSpectralCut_inducedMinorFree_unconditional`, ZERO line-embedding assumption!)**:
at factor-2 rational inverse-degree costs, achieves
`O(√(|V(H)| + |E(H)| + 1) · log(|V(H)| + |E(H)| + 2) · √(log(m + 2)) · √(2 m + n) + n δ)`
in genuine `Õ(n + m)` Word-RAM time. -/
theorem tDualCostSpectralCut_inducedMinorFree_unconditional (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.acceptsDual x y ∧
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
  (tDualCostSpectralCut a).mono fun x y hacc =>
    ⟨hacc, fun hn4 {_Γ} hbi hπ hk hκ hcV_pos hcE_zero hcV_lo hcV_hi {_h} {_H} _ hfree =>
      acceptsDual_inducedMinorFree_unconditional x y hacc hn4 hbi hπ hk hκ
        hcV_pos hcE_zero hcV_lo hcV_hi hfree⟩

/-! ## Section 3: Parameter-Free `tUnifiedVertexCut` Branch Transfer & Master Theorem -/

private theorem unified_toUniform_delta_eq (x : UnifiedVertexCutInput) :
    x.toUniformCutInput.1.δ = x.1.δEff := by
  unfold DirectedCutData.δ UnifiedVertexCutInput.toUniformCutInput
    UnifiedVertexCutData.toUniformCutData UnifiedVertexCutData.δEff
  dsimp only
  have hn_ne : (x.1.n : ℝ) ≠ 0 := by
    have := x.2.n_ge_two; exact_mod_cast (by omega : x.1.n ≠ 0)
  push_cast
  field_simp [hn_ne]

private theorem unified_toInvDeg_delta_eq (x : UnifiedVertexCutInput) :
    x.toInvDegCutInput.1.δ = x.1.δEff := by
  unfold DirectedCutData.δ UnifiedVertexCutInput.toInvDegCutInput
    UnifiedVertexCutData.toInvDegCutData UnifiedVertexCutData.δEff
  dsimp only
  have hn_ne : (x.1.n : ℝ) ≠ 0 := by
    have := x.2.n_ge_two; exact_mod_cast (by omega : x.1.n ≠ 0)
  push_cast
  field_simp [hn_ne]

private theorem unified_toUniform_kappa (x : UnifiedVertexCutInput) :
    x.toUniformCutInput.1.kappaNum ≠ 0 ∧ x.toUniformCutInput.1.κ = 5 / 3 := by
  refine ⟨by change (5 : ℕ) ≠ 0; decide, ?_⟩
  unfold DirectedCutData.κ UnifiedVertexCutInput.toUniformCutInput
    UnifiedVertexCutData.toUniformCutData
  norm_num

private theorem unified_toInvDeg_kappa (x : UnifiedVertexCutInput) :
    x.toInvDegCutInput.1.kappaNum ≠ 0 ∧ x.toInvDegCutInput.1.κ = 5 / 3 := by
  refine ⟨by change (5 : ℕ) ≠ 0; decide, ?_⟩
  unfold DirectedCutData.κ UnifiedVertexCutInput.toInvDegCutInput
    UnifiedVertexCutData.toInvDegCutData
  norm_num

private theorem unified_toDegTwoThirds_delta_eq (x : UnifiedVertexCutInput) :
    x.toDegTwoThirdsCutInput.1.δ = x.1.δEff := by
  unfold DirectedCutData.δ UnifiedVertexCutInput.toDegTwoThirdsCutInput
    UnifiedVertexCutData.toDegTwoThirdsCutData UnifiedVertexCutData.δEff
  dsimp only
  have hn_ne : (x.1.n : ℝ) ≠ 0 := by
    have := x.2.n_ge_two; exact_mod_cast (by omega : x.1.n ≠ 0)
  push_cast
  field_simp [hn_ne]

private theorem unified_toDegTwoThirds_kappa (x : UnifiedVertexCutInput) :
    x.toDegTwoThirdsCutInput.1.kappaNum ≠ 0 ∧ x.toDegTwoThirdsCutInput.1.κ = 5 / 3 := by
  refine ⟨by change (5 : ℕ) ≠ 0; decide, ?_⟩
  unfold DirectedCutData.κ UnifiedVertexCutInput.toDegTwoThirdsCutInput
    UnifiedVertexCutData.toDegTwoThirdsCutData
  norm_num

private theorem simpleGraph_deg_add_one_le {n : ℕ} (Γ : SimpleGraph (Fin n)) (v : Fin n) :
    deg Γ v + 1 ≤ n := by
  classical
  unfold deg
  have hnot : v ∉ Finset.univ.filter (fun u : Fin n => Γ.Adj v u) := by
    simp [Γ.loopless.irrefl v]
  have hsub : Finset.univ.filter (fun u : Fin n => Γ.Adj v u) ⊆ Finset.univ.erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
    intro heq
    subst heq
    exact hnot hu
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_erase_add_one (Finset.mem_univ v)
  rw [Finset.card_fin] at h2
  omega

/-- Lift any out-boundary cardinality guarantee on the uniform-capacity branch
`x.toUniformCutInput` directly to `Output.cutSet y` for `UnifiedVertexCutInput.accepts`. -/
theorem unified_accepts_of_uniform_branch (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    {C : ℝ}
    (hbranch : ∀ y1 : Output, DirectedCutInput.accepts x.toUniformCutInput y1 →
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)ᶜ).card : ℝ) ≤ C) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤ C := by
  obtain ⟨_, _, ⟨y1, hy1_acc, hy1_le⟩, _⟩ := hacc
  have hcast :
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)ᶜ).card : ℝ) := by
    have hnat : ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℕ) : ℝ) ≤
      ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y1)ᶜ).card : ℕ) : ℝ) := by
      exact_mod_cast hy1_le
    simpa only [Nat.cast_min] using hnat
  exact hcast.trans (hbranch y1 hy1_acc)

/-- Lift any uniform-measure balance + directed vertex expansion guarantee on the uniform branch
`x.toUniformCutInput` directly to an out-boundary cardinality bound on `Output.cutSet y`. -/
private theorem unified_accepts_of_uniform_expansion (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    {B : ℝ}
    (hbranch : ∀ y1 : Output, DirectedCutInput.accepts x.toUniformCutInput y1 →
      3 / (5 * cutBalanceConst) ≤
          min ((x.toUniformCutInput.1.toMeasure x.toUniformCutInput.2).measure
                (Output.cutSet (n := x.1.n) y1))
              ((x.toUniformCutInput.1.toMeasure x.toUniformCutInput.2).measure
                (Output.cutSet (n := x.1.n) y1)ᶜ) ∧
        directedVertexExpansion x.1.toDigraph
          (x.toUniformCutInput.1.toMeasure x.toUniformCutInput.2)
          (Output.cutSet (n := x.1.n) y1) ≤ B) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      (x.1.n : ℝ) * B := by
  refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
  obtain ⟨hbal, hexp⟩ := hbranch y1 hy1
  have hbal_pos : 0 < min
      ((x.toUniformCutInput.1.toMeasure x.toUniformCutInput.2).measure
        (Output.cutSet (n := x.1.n) y1))
      ((x.toUniformCutInput.1.toMeasure x.toUniformCutInput.2).measure
        (Output.cutSet (n := x.1.n) y1)ᶜ) :=
    lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
  exact min_outBoundary_card_le_of_directedVertexExpansion
    (UnifiedVertexCutData.toUniformCutData_toMeasure x.2)
    (Output.cutSet (n := x.1.n) y1) hexp hbal_pos

/-- Lift the `K_h^{(1)}`-induced-minor-free + hereditary average-distortion-`D` line-embedding
bound on the inverse-degree dual-cost branch `x.toInvDegCutInput` directly to `Output.cutSet y`
for `UnifiedVertexCutInput.accepts`. -/
theorem unified_accepts_of_invDeg_branch (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    {h_minor : ℕ} (hh : 2 ≤ h_minor) (hfree : IsKSubdivInducedMinorFree h_minor Γ)
    {D : ℝ} (hD : 0 < D) (hline : HasHereditaryLineAvgDistortion Γ D) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      64 * dualSignEdgeFactor x.1.m (2560 / 3) *
        Real.sqrt (6 * (640000 * D ^ 2 * (h_minor : ℝ) ^ 2 + x.1.δEff) *
          ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) + 64 * (x.1.n : ℝ) * x.1.δEff := by
  obtain ⟨_, _, _, ⟨y2, hy2_acc, hy2_le⟩, _⟩ := hacc
  set xB := x.toInvDegCutInput
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xB.1.cVNum v := fun v => by
    change 0 < x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1))
    have hK : 3 ≤ x.1.K := x.1.K_ge_three
    have hq : 1 ≤ (x.1.n + x.1.degOut v) / (x.1.degOut v + 1) :=
      Nat.div_pos (by omega) (Nat.succ_pos _)
    exact Nat.mul_pos (by omega) hq
  have hcE_zero : ∀ e : Fin x.1.m, xB.1.cENum e = 0 := fun _ => rfl
  have hcV_eq : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) =
        (((x.1.n + x.1.degOut v) / (x.1.degOut v + 1) : ℕ) : ℝ) / (x.1.n : ℝ) := fun v => by
    change ((x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1)) : ℕ) : ℝ) /
      ((x.1.n * x.1.K : ℕ) : ℝ) = _
    have hK_ne : (x.1.K : ℝ) ≠ 0 := by have := x.1.K_ge_three; exact_mod_cast (by omega : x.1.K ≠ 0)
    have hn_ne : (x.1.n : ℝ) ≠ 0 := by exact_mod_cast (by omega : x.1.n ≠ 0)
    push_cast; field_simp [hK_ne, hn_ne]
  have hdeg_le_n : ∀ v : Fin x.1.n, x.1.degOut v ≤ x.1.n := fun v => by
    rw [hdeg v]; unfold deg
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin x.1.n)
  have hcV_lo : ∀ v : Fin x.1.n,
      1 / (2 * ((deg Γ v : ℝ) + 1)) ≤ (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) := fun v => by
    rw [hcV_eq v, ← hdeg v]
    exact (UnifiedVertexCutData.toInvDegCutData_cV_approx x.2 v (hdeg_le_n v)).2.1
  have hcV_hi : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1) := fun v => by
    rw [hcV_eq v, ← hdeg v]
    exact (UnifiedVertexCutData.toInvDegCutData_cV_approx x.2 v (hdeg_le_n v)).2.2
  have hres := acceptsDual_kSubdivInducedMinorFree xB y2 hy2_acc hn4 hbi
    (UnifiedVertexCutData.toInvDegCutData_toMeasure x.2)
    (unified_toInvDeg_kappa x).1 (unified_toInvDeg_kappa x).2
    hcV_pos hcE_zero hcV_lo hcV_hi hh hfree hD hline
  have hcast :
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℝ) := by
    have hnat : ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℕ) : ℝ) ≤
      ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℕ) : ℝ) := by
      exact_mod_cast hy2_le
    simpa only [Nat.cast_min] using hnat
  have hcard2 := hres.2.2
  rw [unified_toInvDeg_delta_eq x] at hcard2
  exact hcast.trans hcard2

/-- Acceptance-level dual-cost vertex-cut bound for ANY graph with hereditary dual-length
spread `≥ Δ₀` and hereditary average-distortion-`D` line embeddings at factor-2 rational
inverse-degree costs (NOT restricted to induced-minor-free graphs). -/
theorem acceptsDual_lineAvgDistortion (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3)
    (hcV_pos : ∀ v : Fin x.1.n, 0 < x.1.cVNum v)
    (hcE_zero : ∀ e : Fin x.1.m, x.1.cENum e = 0)
    (hcV_lo : ∀ v : Fin x.1.n,
      1 / (2 * ((deg Γ v : ℝ) + 1)) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ))
    (hcV_hi : ∀ v : Fin x.1.n,
      (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1))
    {Δ₀ D : ℝ} (hΔ₀ : 0 < Δ₀) (hD : 0 < D)
    (hspread : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k) (c' : Fin k → ℝ),
      2 ≤ k → (Γ.comap ι).Connected → (∀ i : Fin k, μ i ≤ 1 / 2) →
      (∀ i : Fin k, 0 < c' i) → (∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 4) →
      ∃ ℓ : Fin k → ℝ, (∀ i : Fin k, 0 ≤ ℓ i) ∧
        ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧ Δ₀ ≤ avgVertexDist (Γ.comap ι) μ ℓ)
    (hline : HasHereditaryLineAvgDistortion Γ D) :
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
            ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) + 64 * (x.1.n : ℝ) * x.1.δ := by
  dsimp only
  set π := x.1.toMeasure x.2
  let cV : Fin x.1.n → ℝ := fun v => (x.1.cVNum v : ℝ) / (x.1.U : ℝ)
  have hcV : ∀ v : Fin x.1.n, 0 < cV v := fun v =>
    div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast x.2.U_pos)
  have hpi4 : ∀ v : Fin x.1.n, π v ≤ 1 / 4 := fun v => by
    rw [hπ v]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn4)
  have hpi2 : ∀ v : Fin x.1.n, π v ≤ 1 / 2 := fun v => by linarith [hpi4 v]
  have hgam_le : x.1.targetGamma x.2 ≤ 4 * D ^ 2 / Δ₀ ^ 2 := by
    rw [(directedCut_kappa_five_thirds x hk hκ).2.2.2,
      directedCut_toCapacities_eq_vertexCost x.1 x.2 hcV_pos hcE_zero]
    refine gamma_balanced_le_of_lineAvgDistortion hbi π hpi2 hcV hΔ₀ hD
      fun k ι μ hμ hconn => ?_
    let c' : Fin k → ℝ := fun i => cV (ι i) * μ i / π (ι i)
    have hc' : ∀ i : Fin k, 0 < c' i := fun i =>
      div_pos (mul_pos (hcV (ι i)) (μ.pos i)) (π.pos (ι i))
    have hμ_half : ∀ i : Fin k, μ i ≤ 1 / 2 := fun i => by linarith [hμ i, hpi4 (ι i)]
    have hk_ge2 : 2 ≤ k := by
      by_contra hk1
      have hk_eq1 : k = 1 := by have := μ.pos_n; omega
      have h1 : (1 : ℝ) = ∑ i : Fin k, μ i := μ.sum_eq_one.symm
      have hle : ∑ i : Fin k, μ i ≤ ∑ _i : Fin k, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => hμ_half i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hk_eq1, Nat.cast_one, one_mul] at hle
      linarith
    have hdegC' : ∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 4 := fun i => by
      have hc'_le : c' i ≤ 2 * cV (ι i) := by
        dsimp only [c']
        rw [div_le_iff₀ (π.pos (ι i))]
        have := mul_le_mul_of_nonneg_left (hμ i) (le_of_lt (hcV (ι i)))
        linarith
      have hdeg_le : (deg (Γ.comap ι) i : ℝ) ≤ (deg Γ (ι i) : ℝ) :=
        Nat.cast_le.mpr (deg_comap_le Γ ι i)
      have hprod : (deg Γ (ι i) : ℝ) * (2 * cV (ι i)) ≤ 4 := by
        have h1 := mul_le_mul_of_nonneg_left (hcV_hi (ι i)) (Nat.cast_nonneg (deg Γ (ι i)))
        have h2 : (deg Γ (ι i) : ℝ) * (2 / ((deg Γ (ι i) : ℝ) + 1)) ≤ 2 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
        linarith [show (deg Γ (ι i) : ℝ) * (2 * cV (ι i)) =
          2 * ((deg Γ (ι i) : ℝ) * cV (ι i)) by ring]
      exact (mul_le_mul hdeg_le hc'_le (le_of_lt (hc' i)) (by positivity)).trans hprod
    obtain ⟨ℓ, hℓ_nn, hℓ_bud, hℓ_avg⟩ :=
      hspread k ι μ c' hk_ge2 hconn hμ_half hc' hdegC'
    obtain ⟨g, hLip, hspr⟩ := hline k ι μ ℓ hconn hℓ_nn
    exact ⟨ℓ, g, hℓ_nn, hℓ_bud, hℓ_avg, hLip, hspr⟩
  have hsum_le : ∑ v : Fin x.1.n, (x.1.U : ℝ) / (x.1.cVNum v : ℝ) ≤
      2 * ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro v _
    have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / (2 * ((deg Γ v : ℝ) + 1)))
      (hcV_lo v)
    rw [one_div_div, one_div_one_div] at hinv
    exact hinv
  have hres := acceptsDual_bound_of_gamma_le x y hacc hbi hπ hk hκ hcV_pos hcE_zero
    hgam_le hsum_le
  have h6 : 3 * (4 * D ^ 2 / Δ₀ ^ 2 + x.1.δ) *
      (2 * ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) =
      6 * (4 * D ^ 2 / Δ₀ ^ 2 + x.1.δ) *
        ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1) := by ring
  simpa only [h6] using hres

/-- **Compiled Word-RAM Dual-Cost Vertex Cut for Generic Hereditary Line-Average-Distortion
Classes**: direct `.mono` lift of `tDualCostSpectralCut a` (NOT restricted to
induced-minor-free graphs!). -/
theorem tDualCostSpectralCut_lineAvgDistortion (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.acceptsDual x y ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ →
        (∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ)) →
        x.1.kappaNum ≠ 0 → x.1.κ = 5 / 3 →
        (∀ v : Fin x.1.n, 0 < x.1.cVNum v) →
        (∀ e : Fin x.1.m, x.1.cENum e = 0) →
        (∀ v : Fin x.1.n, 1 / (2 * ((deg Γ v : ℝ) + 1)) ≤ (x.1.cVNum v : ℝ) / (x.1.U : ℝ)) →
        (∀ v : Fin x.1.n, (x.1.cVNum v : ℝ) / (x.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1)) →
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
  (tDualCostSpectralCut a).mono fun x y hacc =>
    ⟨hacc, fun hn4 {_Γ} hbi hπ hk hκ hcV_pos hcE_zero hcV_lo hcV_hi {_Δ₀ _D} hΔ₀ hD hspread hline =>
      acceptsDual_lineAvgDistortion x y hacc hn4 hbi hπ hk hκ hcV_pos hcE_zero
        hcV_lo hcV_hi hΔ₀ hD hspread hline⟩

/-- Lift any generic hereditary dual-length spread + average-distortion-`D` line-embedding
bound on the inverse-degree dual-cost branch `x.toInvDegCutInput` directly to `Output.cutSet y`
for `UnifiedVertexCutInput.accepts`. -/
theorem unified_accepts_lineAvgDistortion (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    {Δ₀ D : ℝ} (hΔ₀ : 0 < Δ₀) (hD : 0 < D)
    (hspread : ∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k) (c' : Fin k → ℝ),
      2 ≤ k → (Γ.comap ι).Connected → (∀ i : Fin k, μ i ≤ 1 / 2) →
      (∀ i : Fin k, 0 < c' i) → (∀ i : Fin k, (deg (Γ.comap ι) i : ℝ) * c' i ≤ 4) →
      ∃ ℓ : Fin k → ℝ, (∀ i : Fin k, 0 ≤ ℓ i) ∧
        ∑ i : Fin k, c' i * (ℓ i) ^ 2 ≤ 1 ∧ Δ₀ ≤ avgVertexDist (Γ.comap ι) μ ℓ)
    (hline : HasHereditaryLineAvgDistortion Γ D) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      64 * dualSignEdgeFactor x.1.m (2560 / 3) *
        Real.sqrt (6 * (4 * D ^ 2 / Δ₀ ^ 2 + x.1.δEff) *
          ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) + 64 * (x.1.n : ℝ) * x.1.δEff := by
  obtain ⟨_, _, _, ⟨y2, hy2_acc, hy2_le⟩, _⟩ := hacc
  set xB := x.toInvDegCutInput
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xB.1.cVNum v := fun v => by
    change 0 < x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1))
    have hK : 3 ≤ x.1.K := x.1.K_ge_three
    have hq : 1 ≤ (x.1.n + x.1.degOut v) / (x.1.degOut v + 1) :=
      Nat.div_pos (by omega) (Nat.succ_pos _)
    exact Nat.mul_pos (by omega) hq
  have hcE_zero : ∀ e : Fin x.1.m, xB.1.cENum e = 0 := fun _ => rfl
  have hcV_eq : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) =
        (((x.1.n + x.1.degOut v) / (x.1.degOut v + 1) : ℕ) : ℝ) / (x.1.n : ℝ) := fun v => by
    change ((x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1)) : ℕ) : ℝ) /
      ((x.1.n * x.1.K : ℕ) : ℝ) = _
    have hK_ne : (x.1.K : ℝ) ≠ 0 := by have := x.1.K_ge_three; exact_mod_cast (by omega : x.1.K ≠ 0)
    have hn_ne : (x.1.n : ℝ) ≠ 0 := by exact_mod_cast (by omega : x.1.n ≠ 0)
    push_cast; field_simp [hK_ne, hn_ne]
  have hdeg_le_n : ∀ v : Fin x.1.n, x.1.degOut v ≤ x.1.n := fun v => by
    rw [hdeg v]; unfold deg
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin x.1.n)
  have hcV_lo : ∀ v : Fin x.1.n,
      1 / (2 * ((deg Γ v : ℝ) + 1)) ≤ (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) := fun v => by
    rw [hcV_eq v, ← hdeg v]
    exact (UnifiedVertexCutData.toInvDegCutData_cV_approx x.2 v (hdeg_le_n v)).2.1
  have hcV_hi : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1) := fun v => by
    rw [hcV_eq v, ← hdeg v]
    exact (UnifiedVertexCutData.toInvDegCutData_cV_approx x.2 v (hdeg_le_n v)).2.2
  have hres := acceptsDual_lineAvgDistortion xB y2 hy2_acc hn4 hbi
    (UnifiedVertexCutData.toInvDegCutData_toMeasure x.2)
    (unified_toInvDeg_kappa x).1 (unified_toInvDeg_kappa x).2
    hcV_pos hcE_zero hcV_lo hcV_hi hΔ₀ hD hspread hline
  have hcast :
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℝ) := by
    have hnat : ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℕ) : ℝ) ≤
      ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℕ) : ℝ) := by
      exact_mod_cast hy2_le
    simpa only [Nat.cast_min] using hnat
  have hcard2 := hres.2.2
  rw [unified_toInvDeg_delta_eq x] at hcard2
  exact hcast.trans hcard2

/-- Optimal `d = 2` sparse disk-graph balanced separator from Branch 2 (`p = 1`) of
`tUnifiedVertexCut`: eliminates `n^{3/4}` completely, giving
`O(√(log(m + 2)) · √(∑ (deg Γ v + 1)) + n δ) = Õ(√(m + n))`! -/
theorem unified_accepts_diskGraph_optimal (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    (hball : IsBallGraph 2 Γ) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      64 * dualSignEdgeFactor x.1.m (2560 / 3) *
        ((4096 + 2 * Real.sqrt x.1.δEff) *
          Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))) +
        64 * (x.1.n : ℝ) * x.1.δEff := by
  obtain ⟨_, _, _, ⟨y2, hy2_acc, hy2_le⟩, _⟩ := hacc
  set xB := x.toInvDegCutInput
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xB.1.cVNum v := fun v => by
    change 0 < x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1))
    have hK : 3 ≤ x.1.K := x.1.K_ge_three
    have hq : 1 ≤ (x.1.n + x.1.degOut v) / (x.1.degOut v + 1) :=
      Nat.div_pos (by omega) (Nat.succ_pos _)
    exact Nat.mul_pos (by omega) hq
  have hcE_zero : ∀ e : Fin x.1.m, xB.1.cENum e = 0 := fun _ => rfl
  have hcV_eq : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) =
        (((x.1.n + x.1.degOut v) / (x.1.degOut v + 1) : ℕ) : ℝ) / (x.1.n : ℝ) := fun v => by
    change ((x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1)) : ℕ) : ℝ) /
      ((x.1.n * x.1.K : ℕ) : ℝ) = _
    have hK_ne : (x.1.K : ℝ) ≠ 0 := by have := x.1.K_ge_three; exact_mod_cast (by omega : x.1.K ≠ 0)
    have hn_ne : (x.1.n : ℝ) ≠ 0 := by exact_mod_cast (by omega : x.1.n ≠ 0)
    push_cast; field_simp [hK_ne, hn_ne]
  have hdeg_le_n : ∀ v : Fin x.1.n, x.1.degOut v ≤ x.1.n := fun v => by
    rw [hdeg v]; have := simpleGraph_deg_add_one_le Γ v; omega
  have hrpow2 : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (2 : ℕ)) = 1 / ((deg Γ v : ℝ) + 1) := fun v => by
    rw [show -(2 : ℝ) / ((2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, one_div]
  have hcV_lo : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (2 : ℕ)) ≤ (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) := fun v => by
    rw [hrpow2 v, hcV_eq v, ← hdeg v]
    exact UnifiedVertexCutData.toInvDegCutData_cV_ge_exact x.2 v
  have hcV_hi : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (2 : ℕ)) := fun v => by
    rw [hrpow2 v, hcV_eq v, ← hdeg v, mul_one_div]
    exact (UnifiedVertexCutData.toInvDegCutData_cV_approx x.2 v (hdeg_le_n v)).2.2
  have hres := acceptsDual_ballGraph_degPow_approx xB y2 hy2_acc hn4 (d := 2) le_rfl hbi hball
    (UnifiedVertexCutData.toInvDegCutData_toMeasure x.2)
    (unified_toInvDeg_kappa x).1 (unified_toInvDeg_kappa x).2
    hcV_pos hcE_zero hcV_lo hcV_hi
  have hcast :
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℝ) := by
    have hnat : ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℕ) : ℝ) ≤
      ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℕ) : ℝ) := by
      exact_mod_cast hy2_le
    simpa only [Nat.cast_min] using hnat
  have hcard2 := hres.2.2
  rw [unified_toInvDeg_delta_eq x] at hcard2
  have hsimp :
      (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (2 : ℕ)) +
        2 * Real.sqrt x.1.δEff * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (2 : ℕ))) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (2 : ℕ)) =
      (4096 + 2 * Real.sqrt x.1.δEff) *
        Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) := by
    have h0a : (1 : ℝ) - (2 : ℝ) / ((2 : ℕ) : ℝ) = 0 := by norm_num
    have h0b : (1 : ℝ) / 2 - (1 : ℝ) / ((2 : ℕ) : ℝ) = 0 := by norm_num
    have hhalf : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [h0a, h0b, hhalf, Real.rpow_zero, mul_one, mul_one, ← Real.sqrt_eq_rpow]
  exact (hcast.trans hcard2).trans_eq
    (congrArg (fun z => 64 * dualSignEdgeFactor x.1.m (2560 / 3) * z + 64 * (x.1.n : ℝ) * x.1.δEff) hsimp)

/-- Optimal `d = 3` sparse ball-graph balanced separator from Branch 3 (`p = 2/3`) of
`tUnifiedVertexCut`: eliminates `n^{5/6}` completely, giving
`O(√(log(m + 2)) · (∑ (deg Γ v + 1))^{1/3} n^{1/3} + n δ) = Õ((m + n)^{1/3} n^{1/3})`! -/
theorem unified_accepts_ballGraph3_optimal (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    (hball : IsBallGraph 3 Γ) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      64 * dualSignEdgeFactor x.1.m (2560 / 3) *
        ((4096 * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) +
          2 * Real.sqrt x.1.δEff * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
          (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / 3)) +
        64 * (x.1.n : ℝ) * x.1.δEff := by
  obtain ⟨_, _, _, _, ⟨y3, hy3_acc, hy3_le⟩⟩ := hacc
  set xC := x.toDegTwoThirdsCutInput
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xC.1.cVNum v := fun v => by
    change 0 < 2 * x.1.K * UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v)
    have hK : 3 ≤ x.1.K := x.1.K_ge_three
    have hq : 1 ≤ UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v) :=
      (UnifiedVertexCutData.degTwoThirdsQ_bounds x.2.n_ge_two _).1
    exact Nat.mul_pos (by omega) (by omega)
  have hcE_zero : ∀ e : Fin x.1.m, xC.1.cENum e = 0 := fun _ => rfl
  have hdeg_lt : ∀ v : Fin x.1.n, x.1.degOut v + 1 ≤ x.1.n := fun v => by
    rw [hdeg v]; exact simpleGraph_deg_add_one_le Γ v
  have hcV_lo : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)) ≤ (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) := fun v => by
    rw [← hdeg v]
    exact (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).1
  have hcV_hi : ∀ v : Fin x.1.n,
      (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)) := fun v => by
    rw [← hdeg v]
    exact (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).2
  have hres := acceptsDual_ballGraph_degPow_approx xC y3 hy3_acc hn4 (d := 3) (by decide) hbi hball
    (UnifiedVertexCutData.toDegTwoThirdsCutData_toMeasure x.2)
    (unified_toDegTwoThirds_kappa x).1 (unified_toDegTwoThirds_kappa x).2
    hcV_pos hcE_zero hcV_lo hcV_hi
  have hcast :
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card : ℝ) := by
    have hnat : ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℕ) : ℝ) ≤
      ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card : ℕ) : ℝ) := by
      exact_mod_cast hy3_le
    simpa only [Nat.cast_min] using hnat
  have hcard3 := hres.2.2
  rw [unified_toDegTwoThirds_delta_eq x] at hcard3
  have hsimp :
      (4096 * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (3 : ℕ)) +
        2 * Real.sqrt x.1.δEff * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (3 : ℕ))) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (3 : ℕ)) =
      (4096 * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) +
        2 * Real.sqrt x.1.δEff * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / 3) := by
    have h1 : (1 : ℝ) - (2 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 := by norm_num
    have h2 : (1 : ℝ) / 2 - (1 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 6 := by norm_num
    have h3 : (1 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 := by norm_num
    rw [h1, h2, h3]
  exact (hcast.trans hcard3).trans_eq
    (congrArg (fun z => 64 * dualSignEdgeFactor x.1.m (2560 / 3) * z + 64 * (x.1.n : ℝ) * x.1.δEff) hsimp)

/-- Optimal `d = 2` `L`-nested mixed disk–circle balanced separator from Branch 2 (`p = 1`) of
`tUnifiedVertexCut`: eliminates `n^{3/4}`, giving
`O(√L · √(log(m + 2)) · √(∑ (deg Γ v + 1)) + n δ) = Õ(√L √(m + n))`! -/
theorem unified_accepts_mixedDiskCircle_nested_optimal (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n) {L : ℕ} (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin 2)}
    {r : Fin x.1.n → ℝ} (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      64 * dualSignEdgeFactor x.1.m (2560 / 3) *
        ((3072 * Real.sqrt (L : ℝ) + 2 * Real.sqrt x.1.δEff) *
          Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))) +
        64 * (x.1.n : ℝ) * x.1.δEff := by
  obtain ⟨_, _, _, ⟨y2, hy2_acc, hy2_le⟩, _⟩ := hacc
  set xB := x.toInvDegCutInput
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xB.1.cVNum v := fun v => by
    change 0 < x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1))
    have hK : 3 ≤ x.1.K := x.1.K_ge_three
    have hq : 1 ≤ (x.1.n + x.1.degOut v) / (x.1.degOut v + 1) :=
      Nat.div_pos (by omega) (Nat.succ_pos _)
    exact Nat.mul_pos (by omega) hq
  have hcE_zero : ∀ e : Fin x.1.m, xB.1.cENum e = 0 := fun _ => rfl
  have hcV_eq : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) =
        (((x.1.n + x.1.degOut v) / (x.1.degOut v + 1) : ℕ) : ℝ) / (x.1.n : ℝ) := fun v => by
    change ((x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1)) : ℕ) : ℝ) /
      ((x.1.n * x.1.K : ℕ) : ℝ) = _
    have hK_ne : (x.1.K : ℝ) ≠ 0 := by have := x.1.K_ge_three; exact_mod_cast (by omega : x.1.K ≠ 0)
    have hn_ne : (x.1.n : ℝ) ≠ 0 := by exact_mod_cast (by omega : x.1.n ≠ 0)
    push_cast; field_simp [hK_ne, hn_ne]
  have hdeg_le_n : ∀ v : Fin x.1.n, x.1.degOut v ≤ x.1.n := fun v => by
    rw [hdeg v]; have := simpleGraph_deg_add_one_le Γ v; omega
  have hrpow2 : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (2 : ℕ)) = 1 / ((deg Γ v : ℝ) + 1) := fun v => by
    rw [show -(2 : ℝ) / ((2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, one_div]
  have hcV_lo : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (2 : ℕ)) ≤ (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) := fun v => by
    rw [hrpow2 v, hcV_eq v, ← hdeg v]
    exact UnifiedVertexCutData.toInvDegCutData_cV_ge_exact x.2 v
  have hcV_hi : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (2 : ℕ)) := fun v => by
    rw [hrpow2 v, hcV_eq v, ← hdeg v, mul_one_div]
    exact (UnifiedVertexCutData.toInvDegCutData_cV_approx x.2 v (hdeg_le_n v)).2.2
  have hres := acceptsDual_mixedBallSphere_nested_degPow_approx xB y2 hy2_acc hn4 (d := 2) le_rfl hL
    hbi hr hadj hh (UnifiedVertexCutData.toInvDegCutData_toMeasure x.2)
    (unified_toInvDeg_kappa x).1 (unified_toInvDeg_kappa x).2
    hcV_pos hcE_zero hcV_lo hcV_hi
  have hcast :
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℝ) := by
    have hnat : ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℕ) : ℝ) ≤
      ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℕ) : ℝ) := by
      exact_mod_cast hy2_le
    simpa only [Nat.cast_min] using hnat
  have hcard2 := hres.2.2
  rw [unified_toInvDeg_delta_eq x] at hcard2
  have hsimp :
      (3072 * (L : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (2 : ℕ)) +
        2 * Real.sqrt x.1.δEff * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (2 : ℕ))) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (2 : ℕ)) =
      (3072 * Real.sqrt (L : ℝ) + 2 * Real.sqrt x.1.δEff) *
        Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) := by
    have h0a : (1 : ℝ) - (2 : ℝ) / ((2 : ℕ) : ℝ) = 0 := by norm_num
    have h0b : (1 : ℝ) / 2 - (1 : ℝ) / ((2 : ℕ) : ℝ) = 0 := by norm_num
    have hhalf : (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [h0a, h0b, hhalf, Real.rpow_zero, mul_one, mul_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact (hcast.trans hcard2).trans_eq
    (congrArg (fun z => 64 * dualSignEdgeFactor x.1.m (2560 / 3) * z + 64 * (x.1.n : ℝ) * x.1.δEff) hsimp)

/-- Optimal `d = 3` `L`-nested mixed ball–sphere balanced separator from Branch 3 (`p = 2/3`) of
`tUnifiedVertexCut`: eliminates `n^{5/6}`, giving
`O(L^{1/3} · √(log(m + 2)) · (∑ (deg Γ v + 1))^{1/3} n^{1/3} + n δ) = Õ(L^{1/3} (m + n)^{1/3} n^{1/3})`! -/
theorem unified_accepts_mixedBallSphere3_nested_optimal (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n) {L : ℕ} (hL : 1 ≤ L)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    {isBall : Fin x.1.n → Bool} {c : Fin x.1.n → EuclideanSpace ℝ (Fin 3)}
    {r : Fin x.1.n → ℝ} (hr : ∀ v, 0 < r v)
    (hadj : ∀ u v, Γ.Adj u v ↔
      u ≠ v ∧ (mixedObj (isBall u) (c u) (r u) ∩ mixedObj (isBall v) (c v) (r v)).Nonempty)
    (hh : HasNestingHeight isBall c r L) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      64 * dualSignEdgeFactor x.1.m (2560 / 3) *
        ((3072 * (L : ℝ) ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) +
          2 * Real.sqrt x.1.δEff * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
          (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / 3)) +
        64 * (x.1.n : ℝ) * x.1.δEff := by
  obtain ⟨_, _, _, _, ⟨y3, hy3_acc, hy3_le⟩⟩ := hacc
  set xC := x.toDegTwoThirdsCutInput
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xC.1.cVNum v := fun v => by
    change 0 < 2 * x.1.K * UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v)
    have hK : 3 ≤ x.1.K := x.1.K_ge_three
    have hq : 1 ≤ UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v) :=
      (UnifiedVertexCutData.degTwoThirdsQ_bounds x.2.n_ge_two _).1
    exact Nat.mul_pos (by omega) (by omega)
  have hcE_zero : ∀ e : Fin x.1.m, xC.1.cENum e = 0 := fun _ => rfl
  have hdeg_lt : ∀ v : Fin x.1.n, x.1.degOut v + 1 ≤ x.1.n := fun v => by
    rw [hdeg v]; exact simpleGraph_deg_add_one_le Γ v
  have hcV_lo : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)) ≤ (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) := fun v => by
    rw [← hdeg v]
    exact (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).1
  have hcV_hi : ∀ v : Fin x.1.n,
      (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (3 : ℕ)) := fun v => by
    rw [← hdeg v]
    exact (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).2
  have hres := acceptsDual_mixedBallSphere_nested_degPow_approx xC y3 hy3_acc hn4 (d := 3) (by decide)
    hL hbi hr hadj hh (UnifiedVertexCutData.toDegTwoThirdsCutData_toMeasure x.2)
    (unified_toDegTwoThirds_kappa x).1 (unified_toDegTwoThirds_kappa x).2
    hcV_pos hcE_zero hcV_lo hcV_hi
  have hcast :
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card : ℝ) := by
    have hnat : ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℕ) : ℝ) ≤
      ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card : ℕ) : ℝ) := by
      exact_mod_cast hy3_le
    simpa only [Nat.cast_min] using hnat
  have hcard3 := hres.2.2
  rw [unified_toDegTwoThirds_delta_eq x] at hcard3
  have hsimp :
      (3072 * (L : ℝ) ^ ((1 : ℝ) / (3 : ℕ)) * (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (3 : ℕ)) +
        2 * Real.sqrt x.1.δEff * (x.1.n : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / (3 : ℕ))) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / (3 : ℕ)) =
      (3072 * (L : ℝ) ^ ((1 : ℝ) / 3) * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) +
        2 * Real.sqrt x.1.δEff * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
        (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / 3) := by
    have h1 : (1 : ℝ) - (2 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 := by norm_num
    have h2 : (1 : ℝ) / 2 - (1 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 6 := by norm_num
    have h3 : (1 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 := by norm_num
    rw [h1, h2, h3]
  exact (hcast.trans hcard3).trans_eq
    (congrArg (fun z => 64 * dualSignEdgeFactor x.1.m (2560 / 3) * z + 64 * (x.1.n : ℝ) * x.1.δEff) hsimp)

/-- **Unconditional `d ≥ 4` mixed ball–sphere balanced separator (ZERO `L`, ZERO `d`-dep!)**
from Branch 1 (`p = 0`) of `tUnifiedVertexCut`:
`O(√(2 + ln(1 + 2 m / n)) · ((2 m + n) / n²)^{1/d} · n + n δ)`. -/
theorem unified_accepts_mixedBallSphere_unconditional_d4 (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n) {d : ℕ} (hd4 : 4 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hmix : IsMixedBallSphereGraph d Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      4096 * cutExpansionConst *
        Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
        ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δEff := by
  have hπA := UnifiedVertexCutData.toUniformCutData_toMeasure x.2
  have hcA := UnifiedVertexCutData.toUniformCutData_toCapacities x.2
  have hkA := (unified_toUniform_kappa x).1
  have hκA := (unified_toUniform_kappa x).2
  have hδA := unified_toUniform_delta_eq x
  have h := unified_accepts_of_uniform_expansion x y hacc fun y1 hy1 =>
    accepts_mixedBallSphere_unconditional_d4_separator x.toUniformCutInput y1 hy1
      hn4 hd4 hbi hmix hm_nn hedge hπA hcA hkA hκA
  rw [hδA] at h
  dsimp only [UnifiedVertexCutInput.toUniformCutInput,
    UnifiedVertexCutData.toUniformCutData] at h
  exact h.trans_eq (by ring)

/-- **Unconditional `d = 3` mixed ball–sphere balanced separator (ZERO `L`!)**
from Branch 2 (`p = 1`) of `tUnifiedVertexCut`:
achieves `Õ((2 m + n)^{2/3})` = optimal `Õ(n^{2/3})` on sparse 3D mixed ball–sphere graphs! -/
theorem unified_accepts_mixedBallSphere3_unconditional_invDeg (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    (hmix : IsMixedBallSphereGraph 3 Γ) :
    let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      64 * dualSignEdgeFactor x.1.m (2560 / 3) *
        (16384 * D ^ ((2 : ℝ) / 3) + 2 * Real.sqrt x.1.δEff * Real.sqrt D) +
        64 * (x.1.n : ℝ) * x.1.δEff := by
  dsimp only
  obtain ⟨_, _, _, ⟨y2, hy2_acc, hy2_le⟩, _⟩ := hacc
  set xB := x.toInvDegCutInput
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xB.1.cVNum v := fun v => by
    change 0 < x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1))
    have hK : 3 ≤ x.1.K := x.1.K_ge_three
    have hq : 1 ≤ (x.1.n + x.1.degOut v) / (x.1.degOut v + 1) :=
      Nat.div_pos (by omega) (Nat.succ_pos _)
    exact Nat.mul_pos (by omega) hq
  have hcE_zero : ∀ e : Fin x.1.m, xB.1.cENum e = 0 := fun _ => rfl
  have hcV_eq : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) =
        (((x.1.n + x.1.degOut v) / (x.1.degOut v + 1) : ℕ) : ℝ) / (x.1.n : ℝ) := fun v => by
    change ((x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1)) : ℕ) : ℝ) /
      ((x.1.n * x.1.K : ℕ) : ℝ) = _
    have hK_ne : (x.1.K : ℝ) ≠ 0 := by have := x.1.K_ge_three; exact_mod_cast (by omega : x.1.K ≠ 0)
    have hn_ne : (x.1.n : ℝ) ≠ 0 := by exact_mod_cast (by omega : x.1.n ≠ 0)
    push_cast; field_simp [hK_ne, hn_ne]
  have hdeg_le_n : ∀ v : Fin x.1.n, x.1.degOut v ≤ x.1.n := fun v => by
    rw [hdeg v]; have := simpleGraph_deg_add_one_le Γ v; omega
  have hcV_lo : ∀ v : Fin x.1.n,
      1 / ((deg Γ v : ℝ) + 1) ≤ (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) := fun v => by
    rw [hcV_eq v, ← hdeg v]
    exact UnifiedVertexCutData.toInvDegCutData_cV_ge_exact x.2 v
  have hcV_hi : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1) := fun v => by
    rw [hcV_eq v, ← hdeg v]
    exact (UnifiedVertexCutData.toInvDegCutData_cV_approx x.2 v (hdeg_le_n v)).2.2
  have hres := acceptsDual_mixedBallSphere3_unconditional_invDeg xB y2 hy2_acc hn4 hbi hmix
    (UnifiedVertexCutData.toInvDegCutData_toMeasure x.2)
    (unified_toInvDeg_kappa x).1 (unified_toInvDeg_kappa x).2
    hcV_pos hcE_zero hcV_lo hcV_hi
  have hcast :
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℝ) := by
    have hnat : ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℕ) : ℝ) ≤
      ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℕ) : ℝ) := by
      exact_mod_cast hy2_le
    simpa only [Nat.cast_min] using hnat
  have hcard2 := hres.2.2
  rw [unified_toInvDeg_delta_eq x] at hcard2
  exact hcast.trans hcard2

/-- **Unconditional `d = 3` mixed ball–sphere balanced separator (ZERO `L`!)**
from Branch 3 (`p = 2/3`) of `tUnifiedVertexCut`:
achieves `Õ((2 m + n)^{25/48} n^{1/6})` (beats `D^{2/3}` on denser 3D mixed ball–sphere graphs)! -/
theorem unified_accepts_mixedBallSphere3_unconditional_twoThirds
    (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    (hmix : IsMixedBallSphereGraph 3 Γ) :
    let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      64 * dualSignEdgeFactor x.1.m (2560 / 3) *
        ((16384 * D ^ ((25 : ℝ) / 48) + 2 * Real.sqrt x.1.δEff * D ^ ((1 : ℝ) / 3)) *
          (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) +
        64 * (x.1.n : ℝ) * x.1.δEff := by
  dsimp only
  obtain ⟨_, _, _, _, ⟨y3, hy3_acc, hy3_le⟩⟩ := hacc
  set xC := x.toDegTwoThirdsCutInput
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xC.1.cVNum v := fun v => by
    change 0 < 2 * x.1.K * UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v)
    have hK : 3 ≤ x.1.K := x.1.K_ge_three
    have hq : 1 ≤ UnifiedVertexCutData.degTwoThirdsQ x.1.n (x.1.degOut v) :=
      (UnifiedVertexCutData.degTwoThirdsQ_bounds x.2.n_ge_two _).1
    exact Nat.mul_pos (by omega) (by omega)
  have hcE_zero : ∀ e : Fin x.1.m, xC.1.cENum e = 0 := fun _ => rfl
  have hdeg_lt : ∀ v : Fin x.1.n, x.1.degOut v + 1 ≤ x.1.n := fun v => by
    rw [hdeg v]; exact simpleGraph_deg_add_one_le Γ v
  have hcV_lo : ∀ v : Fin x.1.n,
      ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3) ≤ (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) := fun v => by
    rw [← hdeg v]
    have h := (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).1
    dsimp only [xC, UnifiedVertexCutInput.toDegTwoThirdsCutInput]
    simpa only [Nat.cast_ofNat] using h
  have hcV_hi : ∀ v : Fin x.1.n,
      (xC.1.cVNum v : ℝ) / (xC.1.U : ℝ) ≤ 2 * ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / 3) := fun v => by
    rw [← hdeg v]
    have h := (UnifiedVertexCutData.toDegTwoThirdsCutData_cV_approx x.2 v (hdeg_lt v)).2
    dsimp only [xC, UnifiedVertexCutInput.toDegTwoThirdsCutInput]
    simpa only [Nat.cast_ofNat] using h
  have hres := acceptsDual_mixedBallSphere3_unconditional_twoThirds xC y3 hy3_acc hn4 hbi hmix
    (UnifiedVertexCutData.toDegTwoThirdsCutData_toMeasure x.2)
    (unified_toDegTwoThirds_kappa x).1 (unified_toDegTwoThirds_kappa x).2
    hcV_pos hcE_zero hcV_lo hcV_hi
  have hcast :
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card : ℝ) := by
    have hnat : ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℕ) : ℝ) ≤
      ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y3)ᶜ).card : ℕ) : ℝ) := by
      exact_mod_cast hy3_le
    simpa only [Nat.cast_min] using hnat
  have hcard3 := hres.2.2
  rw [unified_toDegTwoThirds_delta_eq x] at hcard3
  exact hcast.trans hcard3

/-- **Unconditional OPTIMAL all-dimension (`2 ≤ d`) mixed ball–sphere balanced separator
(ZERO `L`, ZERO ply, ZERO hidden `d`-constants!)** from Branch 1 of `tUnifiedVertexCut`. -/
theorem unified_accepts_mixedBallSphere_unconditional_allDim_optimal
    (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    {d : ℕ} (hd : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hmix : IsMixedBallSphereGraph d Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir) :
    let s_mix := 49152 * Real.sqrt (d : ℝ) *
      (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
      (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      10 * cutExpansionConst *
        Real.sqrt (s_mix * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δEff := by
  have hπA := UnifiedVertexCutData.toUniformCutData_toMeasure x.2
  have hcA := UnifiedVertexCutData.toUniformCutData_toCapacities x.2
  have hkA := (unified_toUniform_kappa x).1
  have hκA := (unified_toUniform_kappa x).2
  have hδA := unified_toUniform_delta_eq x
  refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
  have h := (accepts_mixedBallSphere_unconditional_allDim_optimal_separator x.toUniformCutInput y1
    hy1 hd hbi hmix hm_nn hedge hπA hcA hkA hκA).2.2
  rwa [hδA] at h

/-- **Unconditional `K_h`-minor-free balanced vertex separator (ZERO external hypotheses!)**
from Branch 1 (`p = 0`) of `tUnifiedVertexCut`: `IsKhMinorFree Γ h` (`3 ≤ h`) alone yields
`O(h log h √n + n δ)`. -/
theorem unified_accepts_minorFree_unconditional (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    {h : ℕ} (hh : 3 ≤ h) (hΓ : IsKhMinorFree Γ h) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
        ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (x.1.n : ℝ)) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δEff := by
  have hπA := UnifiedVertexCutData.toUniformCutData_toMeasure x.2
  have hcA := UnifiedVertexCutData.toUniformCutData_toCapacities x.2
  have hkA := (unified_toUniform_kappa x).1
  have hκA := (unified_toUniform_kappa x).2
  have hδA := unified_toUniform_delta_eq x
  refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
  have h := (accepts_minorFree_unconditional x.toUniformCutInput y1 hy1 hn4 hbi
    hπA hcA hkA hκA hh hΓ).2.2
  rwa [hδA] at h

/-- **Unconditional planar `O(√n)` balanced vertex separator (ZERO external hypotheses!)**
from Branch 1 (`p = 0`) of `tUnifiedVertexCut`: `IsPlanar Γ` alone yields exact `O(√n + n δ)`. -/
theorem unified_accepts_planar_unconditional (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hΓ : IsPlanar Γ) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      7 * cutExpansionConst * Real.sqrt (4032 * Real.pi * (x.1.n : ℝ)) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δEff := by
  have hπA := UnifiedVertexCutData.toUniformCutData_toMeasure x.2
  have hcA := UnifiedVertexCutData.toUniformCutData_toCapacities x.2
  have hkA := (unified_toUniform_kappa x).1
  have hκA := (unified_toUniform_kappa x).2
  have hδA := unified_toUniform_delta_eq x
  refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
  have h := (accepts_planar_unconditional x.toUniformCutInput y1 hy1 hn4 hbi
    hπA hcA hkA hκA hΓ).2.2
  rwa [hδA] at h

/-- **Unconditional exact zero-log bounded-orientable-genus balanced vertex separator
(ZERO external hypotheses!)** from Branch 1 (`p = 0`) of `tUnifiedVertexCut`:
`OrientableGenusAtMost Γ g` (`g ≤ n`, ALL `g : ℕ`!) alone yields exact
`O(√((g + 1) n) + n δ)` with ZERO `log g` factor! -/
theorem unified_accepts_boundedGenus_unconditional (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    {g : ℕ} (hgn : g ≤ x.1.n) (hΓ : OrientableGenusAtMost Γ g) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      7 * cutExpansionConst *
        Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (x.1.n : ℝ)) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δEff := by
  have hπA := UnifiedVertexCutData.toUniformCutData_toMeasure x.2
  have hcA := UnifiedVertexCutData.toUniformCutData_toCapacities x.2
  have hkA := (unified_toUniform_kappa x).1
  have hκA := (unified_toUniform_kappa x).2
  have hδA := unified_toUniform_delta_eq x
  refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
  have h := (accepts_boundedGenus_unconditional x.toUniformCutInput y1 hy1 hn4 hbi
    hπA hcA hkA hκA hgn hΓ).2.2
  rwa [hδA] at h

/-- **Unconditional arbitrary-`H` induced-minor-free balanced vertex separator (ZERO external
hypotheses!)** from Branch 2 (`p = 1`) of `tUnifiedVertexCut`: `IsInducedMinorFree H Γ` alone
(for ANY finite graph `H : SimpleGraph (Fin h)`, ZERO `HasHereditaryLineAvgDistortion` assumption!)
yields `O(√(|V(H)| + |E(H)| + 1) · log(|V(H)| + |E(H)| + 2) · √(log(m + 2)) · √(2 m + n) + n δ)`. -/
theorem unified_accepts_inducedMinorFree_unconditional (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hdeg : ∀ v : Fin x.1.n, x.1.degOut v = deg Γ v)
    {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj]
    (hfree : IsInducedMinorFree H Γ) :
    let D_H : ℝ := 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      64 * dualSignEdgeFactor x.1.m (2560 / 3) *
        Real.sqrt (6 * (160000 * D_H ^ 2 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) + x.1.δEff) *
          ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) +
        64 * (x.1.n : ℝ) * x.1.δEff := by
  dsimp only
  obtain ⟨_, _, _, ⟨y2, hy2_acc, hy2_le⟩, _⟩ := hacc
  set xB := x.toInvDegCutInput
  have hcV_pos : ∀ v : Fin x.1.n, 0 < xB.1.cVNum v := fun v => by
    change 0 < x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1))
    have hK : 3 ≤ x.1.K := x.1.K_ge_three
    have hq : 1 ≤ (x.1.n + x.1.degOut v) / (x.1.degOut v + 1) :=
      Nat.div_pos (by omega) (Nat.succ_pos _)
    exact Nat.mul_pos (by omega) hq
  have hcE_zero : ∀ e : Fin x.1.m, xB.1.cENum e = 0 := fun _ => rfl
  have hcV_eq : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) =
        (((x.1.n + x.1.degOut v) / (x.1.degOut v + 1) : ℕ) : ℝ) / (x.1.n : ℝ) := fun v => by
    change ((x.1.K * ((x.1.n + x.1.degOut v) / (x.1.degOut v + 1)) : ℕ) : ℝ) /
      ((x.1.n * x.1.K : ℕ) : ℝ) = _
    have hK_ne : (x.1.K : ℝ) ≠ 0 := by have := x.1.K_ge_three; exact_mod_cast (by omega : x.1.K ≠ 0)
    have hn_ne : (x.1.n : ℝ) ≠ 0 := by exact_mod_cast (by omega : x.1.n ≠ 0)
    push_cast; field_simp [hK_ne, hn_ne]
  have hdeg_le_n : ∀ v : Fin x.1.n, x.1.degOut v ≤ x.1.n := fun v => by
    rw [hdeg v]; unfold deg
    exact (Finset.card_le_univ _).trans_eq (Finset.card_fin x.1.n)
  have hcV_lo : ∀ v : Fin x.1.n,
      1 / (2 * ((deg Γ v : ℝ) + 1)) ≤ (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) := fun v => by
    rw [hcV_eq v, ← hdeg v]
    exact (UnifiedVertexCutData.toInvDegCutData_cV_approx x.2 v (hdeg_le_n v)).2.1
  have hcV_hi : ∀ v : Fin x.1.n,
      (xB.1.cVNum v : ℝ) / (xB.1.U : ℝ) ≤ 2 / ((deg Γ v : ℝ) + 1) := fun v => by
    rw [hcV_eq v, ← hdeg v]
    exact (UnifiedVertexCutData.toInvDegCutData_cV_approx x.2 v (hdeg_le_n v)).2.2
  have hres := acceptsDual_inducedMinorFree_unconditional xB y2 hy2_acc hn4 hbi
    (UnifiedVertexCutData.toInvDegCutData_toMeasure x.2)
    (unified_toInvDeg_kappa x).1 (unified_toInvDeg_kappa x).2
    hcV_pos hcE_zero hcV_lo hcV_hi hfree
  have hcast :
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card : ℝ)
          ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℝ) := by
    have hnat : ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℕ) : ℝ) ≤
      ((min (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)).card
        (x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y2)ᶜ).card : ℕ) : ℝ) := by
      exact_mod_cast hy2_le
    simpa only [Nat.cast_min] using hnat
  have hcard2 := hres.2.2
  rw [unified_toInvDeg_delta_eq x] at hcard2
  exact hcast.trans hcard2

/-- **Parameter-Free Simultaneous Balanced Vertex Cut Master Theorem
(`tUnifiedVertexCut_simultaneous`)**:
ONE single compiled `Õ(n + m)` Monte Carlo Word-RAM algorithm (`tUnifiedVertexCut a`) taking
ONLY `(n, m, U, delta, tail, head)` — with NO capacities and NO graph parameters
`(g, h, d, p, k, L)` — returns a balanced vertex cut `S = Output.cutSet y`
(`3 * n ≤ 167772160 * min S.card Sᶜ.card`) simultaneously achieving explicit out-boundary
cardinality bounds across ALL 15 structural and geometric graph classes:
(a) forests, (b) planar graphs, (c) bounded genus `g`, (d) `K_h`-minor-free graphs,
(e) `p`-ply ball graphs, (f) `k`-NN graphs (zero `d`-dep), (g) general sparse ball graphs
(`4 ≤ d`, zero `d`-dep), (h) `L`-nested mixed ball–sphere graphs (`4 ≤ d`, zero `d`-dep),
(i) unconditional arbitrary mixed ball–sphere & hollow sphere graphs (`2 ≤ d`, sub-`√d`),
(j) `K_h^{(1)}`-induced-minor-free graphs with hereditary average-distortion-`D` line embeddings,
(k) hereditary-`s`-separable sparse graphs, (l) kissing sphere graphs (`2 ≤ d`),
(m) general ball graphs in ALL `2 ≤ d` (no ply bound), (n) `L`-nested mixed ball–sphere graphs
in ALL `2 ≤ d` (no ply bound), and (o) generic hereditary average-distortion-`D` line-embeddable
classes. -/
theorem tUnifiedVertexCut_simultaneous (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      let δ : ℝ := x.1.δEff
      let bdry : ℝ := min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ)
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      -- (a) Forests / trees: `O(√n + n δ)`
      (∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf G Γ → Γ.IsAcyclic →
        bdry ≤ 16 * cutExpansionConst * Real.sqrt (x.1.n : ℝ) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (b) Planar graphs: `O(√(C_p² log(2 + C_p) · n) + n δ)`
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf G Γ →
        ∀ {C_p : ℝ}, 1 ≤ C_p →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) →
          HasMinorClosedCostWeightedSeparator Γ C_p →
          bdry ≤ 7 * cutExpansionConst *
            Real.sqrt (minorFreeEigenConst * C_p ^ 2 * Real.log (2 + C_p) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (c) Bounded orientable genus `g`: `O(C_g √(g log(2 + C_g √g) · n) + n δ)`
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf G Γ →
        ∀ {g C_g : ℝ}, 1 ≤ g → g ≤ (x.1.n : ℝ) → 1 ≤ C_g →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 6 * (x.1.n : ℝ) + 12 * g →
          HasMinorClosedCostWeightedSeparator Γ (C_g * Real.sqrt g) →
          bdry ≤ 7 * cutExpansionConst * C_g *
            Real.sqrt (minorFreeEigenConst * g * Real.log (2 + C_g * Real.sqrt g) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (d) `K_h`-minor-free graphs: `O(C₁ h √(log(2 + C₁ h) log h · n) + n δ)`
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf G Γ →
        ∀ {h_cl C_e C₁ : ℝ}, 3 ≤ h_cl → 1 ≤ C_e → 1 ≤ C₁ →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤
            2 * C_e * h_cl * Real.sqrt (Real.log h_cl) * (x.1.n : ℝ) →
          HasMinorClosedCostWeightedSeparator Γ (C₁ * h_cl) →
          let C_lam : ℝ := 3 * minorFreeEigenConst * C₁ ^ 2 * (1 + Real.log C₁)
          bdry ≤ 4 * cutExpansionConst * Real.sqrt (C_lam * (4 + Real.log C_e)) *
            (h_cl * Real.log h_cl * Real.sqrt (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (e) `p`-ply ball graphs (`2 ≤ d`): `O(√(2 + ln(1 + 2 p) + d ln 3) (p / n)^{1/d} n + n δ)`
      (∀ {d p : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsPlyBallGraph d p Γ →
        bdry ≤ 2048 * cutExpansionConst *
          Real.sqrt (2 + Real.log (1 + 2 * (p : ℝ)) + (d : ℝ) * Real.log 3) *
          ((p : ℝ) / (x.1.n : ℝ)) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (f) `k`-NN graphs (`2 ≤ d`, ZERO `d`-dependence!)
      (∀ {d k : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsKNNGraph d k Γ →
        bdry ≤ 2560 * cutExpansionConst * Real.sqrt (2 + Real.log (1 + 2 * (k : ℝ))) *
          ((k : ℝ) + 1) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) ^ (1 - (1 : ℝ) / d) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (g) General sparse ball graphs (`4 ≤ d`, NO ply bound, ZERO `d`-dependence!)
      (∀ {d : ℕ}, 4 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsBallGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          bdry ≤ 2048 * cutExpansionConst *
            Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
            ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (h) `L`-nested mixed ball–sphere graphs (`4 ≤ d`, `1 ≤ L`, NO ply, ZERO `d`-dep!)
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
      -- (i) Unconditional arbitrary mixed ball–sphere & hollow sphere graphs (`2 ≤ d`, sub-`√d`)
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
      -- (j) `K_h^{(1)}`-induced-minor-free + hereditary average-distortion-`D` line embeddings
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {h_minor : ℕ}, 2 ≤ h_minor → IsKSubdivInducedMinorFree h_minor Γ →
        ∀ {D : ℝ}, 0 < D → HasHereditaryLineAvgDistortion Γ D →
        bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          Real.sqrt (6 * (640000 * D ^ 2 * (h_minor : ℝ) ^ 2 + δ) *
            ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) + 64 * (x.1.n : ℝ) * δ) ∧
      -- (k) Hereditary-`s`-separable sparse graphs
      (∀ {Γ : SimpleGraph (Fin x.1.n)}, IsBidirectedOf G Γ →
        ∀ {d_avg s : ℝ}, 0 ≤ d_avg → 0 ≤ s →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * d_avg * (x.1.n : ℝ) →
          (∀ (k : ℕ) (ι : Fin k ↪ Fin x.1.n) (μ : ProbMeasure k),
            HasComponentSeparator (Γ.comap ι) μ s (2 / 3)) →
          bdry ≤ 14 * cutExpansionConst *
            Real.sqrt (s * (1 + Real.log (1 + 2 * d_avg)) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (l) Kissing sphere graphs (`2 ≤ d`)
      (∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsKissingSphereGraph d Γ →
        bdry ≤ 2048 * cutExpansionConst * Real.sqrt (4 + (d : ℝ) * Real.log 3) *
          (x.1.n : ℝ) / (x.1.n : ℝ) ^ ((1 : ℝ) / d) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (m) General ball graphs in ALL `2 ≤ d` (NO ply bound, explicit `√d`)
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
      -- (n) `L`-nested mixed ball–sphere graphs in ALL `2 ≤ d` (`1 ≤ L`, NO ply bound)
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
      -- (o) Generic hereditary average-distortion-`D` line-embeddable classes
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
      -- (p) Optimal `d = 2` sparse disk graphs (Branch 2, eliminates `n^{3/4}`!): `Õ(√(2 m + n))`
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsBallGraph 2 Γ →
        bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          ((4096 + 2 * Real.sqrt δ) *
            Real.sqrt (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1))) +
          64 * (x.1.n : ℝ) * δ) ∧
      -- (q) Optimal `d = 3` sparse ball graphs (Branch 3, eliminates `n^{5/6}`!): `Õ((2 m + n)^{1/3} n^{1/3})`
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsBallGraph 3 Γ →
        bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          ((4096 * (x.1.n : ℝ) ^ ((1 : ℝ) / 3) +
            2 * Real.sqrt δ * (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) *
            (∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) ^ ((1 : ℝ) / 3)) +
          64 * (x.1.n : ℝ) * δ) ∧
      -- (r) Optimal `d = 2` `L`-nested mixed disk–circle graphs (Branch 2): `Õ(√L √(2 m + n))`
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
      -- (s) Optimal `d = 3` `L`-nested mixed ball–sphere graphs (Branch 3): `Õ(L^{1/3} (2 m + n)^{1/3} n^{1/3})`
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
      -- (t) Unconditional `d ≥ 4` mixed ball–sphere graphs (ZERO `L`, ZERO `d`-dep!, Branch 1)
      (4 ≤ x.1.n → ∀ {d : ℕ}, 4 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsMixedBallSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          bdry ≤ 4096 * cutExpansionConst *
            Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
            ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
            cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (u) Unconditional `d = 3` mixed ball–sphere graphs (ZERO `L`!, Branch 2): `Õ((2 m + n)^{2/3})`
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsMixedBallSphereGraph 3 Γ →
        let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
        bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          (16384 * D ^ ((2 : ℝ) / 3) + 2 * Real.sqrt δ * Real.sqrt D) +
          64 * (x.1.n : ℝ) * δ) ∧
      -- (v) Unconditional `d = 3` mixed ball–sphere graphs (ZERO `L`!, Branch 3): `Õ((2 m + n)^{25/48} n^{1/6})`
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        IsMixedBallSphereGraph 3 Γ →
        let D : ℝ := ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)
        bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
          ((16384 * D ^ ((25 : ℝ) / 48) + 2 * Real.sqrt δ * D ^ ((1 : ℝ) / 3)) *
            (x.1.n : ℝ) ^ ((1 : ℝ) / 6)) +
          64 * (x.1.n : ℝ) * δ) ∧
      -- (w) Unconditional OPTIMAL all-dimension `2 ≤ d` mixed ball–sphere graphs (ZERO `L`!, Branch 1)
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
      -- (x) Unconditional `K_h`-minor-free graphs (`IsKhMinorFree Γ h` alone, Branch 1): `O(h log h √n)`
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → ∀ {h : ℕ}, 3 ≤ h → IsKhMinorFree Γ h →
        bdry ≤ 2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
          ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (y) Unconditional planar graphs (`IsPlanar Γ` alone, Branch 1): exact `O(√n)`
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsPlanar Γ →
        bdry ≤ 7 * cutExpansionConst * Real.sqrt (4032 * Real.pi * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (z) Unconditional exact zero-log bounded-orientable-genus graphs (`OrientableGenusAtMost Γ g` alone, Branch 1)
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → ∀ {g : ℕ}, g ≤ x.1.n → OrientableGenusAtMost Γ g →
        bdry ≤ 7 * cutExpansionConst *
          Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * δ) ∧
      -- (aa) Unconditional ARBITRARY `H`-induced-minor-free graphs (`IsInducedMinorFree H Γ` alone, Branch 2)
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → (∀ v : Fin x.1.n, x.1.degOut v = deg Γ v) →
        ∀ {h : ℕ} {H : SimpleGraph (Fin h)} [DecidableRel H.Adj],
          IsInducedMinorFree H Γ →
          let D_H : ℝ := 1536 * Real.log (4 * max (h : ℝ) (max (H.edgeFinset.card : ℝ) 2))
          bdry ≤ 64 * dualSignEdgeFactor x.1.m (2560 / 3) *
            Real.sqrt (6 * (160000 * D_H ^ 2 * ((h : ℝ) + (H.edgeFinset.card : ℝ) + 1) + δ) *
              ∑ v : Fin x.1.n, ((deg Γ v : ℝ) + 1)) +
            64 * (x.1.n : ℝ) * δ)) a :=
  (tUnifiedVertexCut a).mono fun x y hacc => by
    have hπA := UnifiedVertexCutData.toUniformCutData_toMeasure x.2
    have hcA := UnifiedVertexCutData.toUniformCutData_toCapacities x.2
    have hkA := (unified_toUniform_kappa x).1
    have hκA := (unified_toUniform_kappa x).2
    have hδA := unified_toUniform_delta_eq x
    refine ⟨hacc, hacc.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (a) Forests
      intro Γ hbi hΓ
      refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
      have h := (accepts_forest_separator x.toUniformCutInput y1 hy1 hbi hΓ hπA hcA hkA hκA).2.2
      rwa [hδA] at h
    · -- (b) Planar
      intro hn4 Γ hbi C_p hCp heuler hsep
      refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
      have h := (accepts_planar_of_costWeightedSeparator x.toUniformCutInput y1 hy1 hn4
        hbi hπA hcA hkA hκA hCp heuler hsep).2.2
      rwa [hδA] at h
    · -- (c) Bounded genus `g`
      intro hn4 Γ hbi g C_g hg1 hgn hCg heuler hsep
      refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
      have h := (accepts_boundedGenus_of_costWeightedSeparator x.toUniformCutInput y1 hy1 hn4
        hbi hπA hcA hkA hκA hg1 hgn hCg heuler hsep).2.2
      rwa [hδA] at h
    · -- (d) `K_h`-minor-free
      intro hn4 Γ hbi h_cl C_e C₁ hh hCe hC₁ hkt hsep
      refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
      have h := (accepts_minorFree_of_costWeightedSeparator x.toUniformCutInput y1 hy1 hn4
        hbi hπA hcA hkA hκA hh hCe hC₁ hkt hsep).2.2
      rwa [hδA] at h
    · -- (e) `p`-ply ball graphs
      intro d p hd2 Γ hbi hply
      have h := unified_accepts_of_uniform_expansion x y hacc fun y1 hy1 =>
        accepts_plyBallGraph_separator x.toUniformCutInput y1 hy1 hd2 hbi hply hπA hcA hkA hκA
      rw [hδA] at h
      dsimp only [UnifiedVertexCutInput.toUniformCutInput,
        UnifiedVertexCutData.toUniformCutData] at h
      exact h.trans_eq (by ring)
    · -- (f) `k`-NN graphs
      intro d k hd2 Γ hbi hknn
      refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
      have h := (accepts_knnGraph_separator x.toUniformCutInput y1 hy1 hd2
        hbi hknn hπA hcA hkA hκA).2.2
      rwa [hδA] at h
    · -- (g) General sparse ball graphs (`4 ≤ d`, zero `d`-dep)
      intro d hd4 Γ hbi hball m_undir hm_nn hedge
      have h := unified_accepts_of_uniform_expansion x y hacc fun y1 hy1 =>
        accepts_ballGraph_separator x.toUniformCutInput y1 hy1 hd4 hbi hball
          hm_nn hedge hπA hcA hkA hκA
      rw [hδA] at h
      dsimp only [UnifiedVertexCutInput.toUniformCutInput,
        UnifiedVertexCutData.toUniformCutData] at h
      exact h.trans_eq (by ring)
    · -- (h) `L`-nested mixed ball–sphere graphs (`4 ≤ d`, `1 ≤ L`, zero `d`-dep)
      intro d L hd4 hL Γ hbi isBall c r hr hadj hh m_undir hm_nn hedge
      have h := unified_accepts_of_uniform_expansion x y hacc fun y1 hy1 =>
        accepts_mixedBallSphere_nested_separator x.toUniformCutInput y1 hy1 hd4 hL
          hbi hr hadj hh hm_nn hedge hπA hcA hkA hκA
      rw [hδA] at h
      dsimp only [UnifiedVertexCutInput.toUniformCutInput,
        UnifiedVertexCutData.toUniformCutData] at h
      exact h.trans_eq (by ring)
    · -- (i) Unconditional arbitrary mixed ball–sphere & hollow sphere graphs (`2 ≤ d`)
      intro d hd2 Γ hbi hmix m_undir hm_nn hedge
      refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
      have h := (accepts_mixedBallSphere_unconditional_separator x.toUniformCutInput y1 hy1
        hd2 hbi hmix hm_nn hedge hπA hcA hkA hκA).2.2
      rwa [hδA] at h
    · -- (j) `K_h^{(1)}`-induced-minor-free + hereditary average-distortion-`D` line embeddings
      intro hn4 Γ hbi hdeg h_minor hh hfree D hD hline
      exact unified_accepts_of_invDeg_branch x y hacc hn4 hbi hdeg hh hfree hD hline
    · -- (k) Hereditary-`s`-separable sparse graphs
      intro Γ hbi d_avg s hd_avg hs hedge hsep
      have h := unified_accepts_of_uniform_expansion x y hacc fun y1 hy1 =>
        accepts_hereditarySeparator_sparse x.toUniformCutInput y1 hy1 hbi hπA hcA hkA hκA
          hd_avg hs hedge hsep
      rw [hδA] at h
      dsimp only [UnifiedVertexCutInput.toUniformCutInput,
        UnifiedVertexCutData.toUniformCutData] at h
      have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by
        have := x.2.n_ge_two; exact_mod_cast (by omega : 0 < x.1.n)
      have hlog_nn : 0 ≤ Real.log (1 + 2 * d_avg) := Real.log_nonneg (by linarith)
      have hn_sqrt :
          (x.1.n : ℝ) * Real.sqrt (s * (1 + Real.log (1 + 2 * d_avg)) / (x.1.n : ℝ)) =
            Real.sqrt (s * (1 + Real.log (1 + 2 * d_avg)) * (x.1.n : ℝ)) := by
        calc
          (x.1.n : ℝ) * Real.sqrt (s * (1 + Real.log (1 + 2 * d_avg)) / (x.1.n : ℝ))
              = Real.sqrt ((x.1.n : ℝ) ^ 2) *
                  Real.sqrt (s * (1 + Real.log (1 + 2 * d_avg)) / (x.1.n : ℝ)) := by
                rw [Real.sqrt_sq (le_of_lt hn_pos)]
          _ = Real.sqrt ((x.1.n : ℝ) ^ 2 *
                (s * (1 + Real.log (1 + 2 * d_avg)) / (x.1.n : ℝ))) :=
                (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (s * (1 + Real.log (1 + 2 * d_avg)) * (x.1.n : ℝ)) := by
                congr 1; field_simp [ne_of_gt hn_pos]
      have hrew :
          (x.1.n : ℝ) * (14 * cutExpansionConst *
              Real.sqrt (s * (1 + Real.log (1 + 2 * d_avg)) / (x.1.n : ℝ)) +
            cutExpansionConst * x.1.δEff) =
          14 * cutExpansionConst *
            Real.sqrt (s * (1 + Real.log (1 + 2 * d_avg)) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δEff := by
        calc
          _ = 14 * cutExpansionConst *
                ((x.1.n : ℝ) * Real.sqrt (s * (1 + Real.log (1 + 2 * d_avg)) / (x.1.n : ℝ))) +
              cutExpansionConst * (x.1.n : ℝ) * x.1.δEff := by ring
          _ = _ := by rw [hn_sqrt]
      exact h.trans_eq hrew
    · -- (l) Kissing sphere graphs (`2 ≤ d`)
      intro d hd2 Γ hbi hkiss
      have h := unified_accepts_of_uniform_expansion x y hacc fun y1 hy1 =>
        accepts_kissingSphereGraph_separator x.toUniformCutInput y1 hy1 hd2 hbi hkiss
          hπA hcA hkA hκA
      rw [hδA] at h
      dsimp only [UnifiedVertexCutInput.toUniformCutInput,
        UnifiedVertexCutData.toUniformCutData] at h
      exact h.trans_eq (by ring)
    · -- (m) General ball graphs in ALL `2 ≤ d` (no ply bound, explicit `√d`)
      intro d hd2 Γ hbi hball m_undir hm_nn hedge
      refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
      have h := (accepts_ballGraph_allDim_separator x.toUniformCutInput y1 hy1
        hd2 hbi hball hm_nn hedge hπA hcA hkA hκA).2.2
      rwa [hδA] at h
    · -- (n) `L`-nested mixed ball–sphere graphs in ALL `2 ≤ d` (`1 ≤ L`, no ply bound)
      intro d L hd2 hL Γ hbi isBall c r hr hadj hh m_undir hm_nn hedge
      refine unified_accepts_of_uniform_branch x y hacc fun y1 hy1 => ?_
      have h := (accepts_mixedBallSphere_nested_allDim_separator x.toUniformCutInput y1 hy1
        hd2 hL hbi hr hadj hh hm_nn hedge hπA hcA hkA hκA).2.2
      rwa [hδA] at h
    · -- (o) Generic hereditary average-distortion-`D` line-embeddable classes
      intro hn4 Γ hbi hdeg Δ₀ D hΔ₀ hD hspread hline
      exact unified_accepts_lineAvgDistortion x y hacc hn4 hbi hdeg hΔ₀ hD hspread hline
    · -- (p) Optimal `d = 2` sparse disk graphs (Branch 2, eliminates `n^{3/4}`!)
      intro hn4 Γ hbi hdeg hball
      exact unified_accepts_diskGraph_optimal x y hacc hn4 hbi hdeg hball
    · -- (q) Optimal `d = 3` sparse ball graphs (Branch 3, eliminates `n^{5/6}`!)
      intro hn4 Γ hbi hdeg hball
      exact unified_accepts_ballGraph3_optimal x y hacc hn4 hbi hdeg hball
    · -- (r) Optimal `d = 2` `L`-nested mixed disk–circle graphs (Branch 2)
      intro hn4 L hL Γ hbi hdeg isBall c r hr hadj hh
      exact unified_accepts_mixedDiskCircle_nested_optimal x y hacc hn4 hL hbi hdeg hr hadj hh
    · -- (s) Optimal `d = 3` `L`-nested mixed ball–sphere graphs (Branch 3)
      intro hn4 L hL Γ hbi hdeg isBall c r hr hadj hh
      exact unified_accepts_mixedBallSphere3_nested_optimal x y hacc hn4 hL hbi hdeg hr hadj hh
    · -- (t) Unconditional `d ≥ 4` mixed ball–sphere graphs (ZERO `L`, ZERO `d`-dep!, Branch 1)
      intro hn4 d hd4 Γ hbi hmix m_undir hm_nn hedge
      exact unified_accepts_mixedBallSphere_unconditional_d4 x y hacc hn4 hd4 hbi hmix hm_nn hedge
    · -- (u) Unconditional `d = 3` mixed ball–sphere graphs (ZERO `L`!, Branch 2)
      intro hn4 Γ hbi hdeg hmix
      exact unified_accepts_mixedBallSphere3_unconditional_invDeg x y hacc hn4 hbi hdeg hmix
    · -- (v) Unconditional `d = 3` mixed ball–sphere graphs (ZERO `L`!, Branch 3)
      intro hn4 Γ hbi hdeg hmix
      exact unified_accepts_mixedBallSphere3_unconditional_twoThirds x y hacc hn4 hbi hdeg hmix
    · -- (w) Unconditional OPTIMAL all-dimension `2 ≤ d` mixed ball–sphere graphs (ZERO `L`!, Branch 1)
      intro d hd2 Γ hbi hmix m_undir hm_nn hedge
      exact unified_accepts_mixedBallSphere_unconditional_allDim_optimal x y hacc hd2 hbi hmix
        hm_nn hedge
    · -- (x) Unconditional `K_h`-minor-free graphs (Branch 1)
      intro hn4 Γ hbi h hh hΓ
      exact unified_accepts_minorFree_unconditional x y hacc hn4 hbi hh hΓ
    · -- (y) Unconditional planar graphs (Branch 1)
      intro hn4 Γ hbi hΓ
      exact unified_accepts_planar_unconditional x y hacc hn4 hbi hΓ
    · -- (z) Unconditional bounded-orientable-genus graphs (Branch 1)
      intro hn4 Γ hbi g hgn hΓ
      exact unified_accepts_boundedGenus_unconditional x y hacc hn4 hbi hgn hΓ
    · -- (aa) Unconditional ARBITRARY `H`-induced-minor-free graphs (Branch 2)
      intro hn4 Γ hbi hdeg h H _ hfree
      exact unified_accepts_inducedMinorFree_unconditional x y hacc hn4 hbi hdeg hfree

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for
`K_h^{(1)}`-induced-minor-free graphs with hereditary average-distortion-`D` line embeddings:
ONE parameter-free `Õ(n + m)` Word-RAM algorithm taking ONLY `(n, m, U, delta, tail, head)`
returns a balanced vertex cut (`3 * n ≤ 167772160 * min S.card Sᶜ.card`) of out-boundary size
`O(D h √(log(m + 2)) √(2 m + n) + n δ)`. -/
theorem tUnifiedVertexCut_kSubdivInducedMinorFree (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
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
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for generic hereditary
average-distortion-`D` line-embeddable classes (NOT restricted to induced-minor-free graphs!). -/
theorem tUnifiedVertexCut_lineAvgDistortion (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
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
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for optimal `d = 2`
sparse disk graphs: eliminates `n^{3/4}`, giving balanced out-boundary size
`O(√(log(m + 2)) · √(2 m + n) + n δ) = Õ(√(m + n))` in parameter-free `Õ(n + m)` time. -/
theorem tUnifiedVertexCut_diskGraph_optimal (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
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
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for optimal `d = 3`
sparse ball graphs: eliminates `n^{5/6}`, giving balanced out-boundary size
`O(√(log(m + 2)) · (2 m + n)^{1/3} n^{1/3} + n δ) = Õ((m + n)^{1/3} n^{1/3})` in
parameter-free `Õ(n + m)` time. -/
theorem tUnifiedVertexCut_ballGraph3_optimal (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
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
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for optimal `d = 2`
`L`-nested mixed disk–circle graphs: eliminates `n^{3/4}`, giving balanced out-boundary size
`O(√L · √(log(m + 2)) · √(2 m + n) + n δ) = Õ(√L √(m + n))`. -/
theorem tUnifiedVertexCut_mixedDiskCircle_nested_optimal (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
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
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for optimal `d = 3`
`L`-nested mixed ball–sphere graphs: eliminates `n^{5/6}`, giving balanced out-boundary size
`O(L^{1/3} · √(log(m + 2)) · (2 m + n)^{1/3} n^{1/3} + n δ) = Õ(L^{1/3} (m + n)^{1/3} n^{1/3})`. -/
theorem tUnifiedVertexCut_mixedBallSphere3_nested_optimal (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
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
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for **unconditional `d ≥ 4`
mixed ball–sphere graphs (ZERO nesting height `L`, ZERO ply, ZERO `d`-dependence!)**:
gives `O(√(2 + ln(1 + 2 m / n)) · ((2 m + n) / n²)^{1/d} · n + n δ)` in parameter-free `Õ(n + m)` time. -/
theorem tUnifiedVertexCut_mixedBallSphere_unconditional_d4 (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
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
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for **unconditional `d = 3`
mixed ball–sphere graphs (ZERO `L`!, Branch 2)**:
gives optimal `Õ((2 m + n)^{2/3})` = `Õ(n^{2/3})` on sparse 3D mixed ball–sphere graphs. -/
theorem tUnifiedVertexCut_mixedBallSphere3_unconditional_invDeg (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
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
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for **unconditional `d = 3`
mixed ball–sphere graphs (ZERO `L`!, Branch 3)**:
gives `Õ((2 m + n)^{25/48} n^{1/6})`. -/
theorem tUnifiedVertexCut_mixedBallSphere3_unconditional_twoThirds (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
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
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for **unconditional OPTIMAL
all-dimension (`2 ≤ d`) mixed ball–sphere graphs (ZERO `L`!, Branch 1)**. -/
theorem tUnifiedVertexCut_mixedBallSphere_unconditional_allDim_optimal (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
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
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for **unconditional
`K_h`-minor-free graphs (`IsKhMinorFree Γ h` alone, ZERO external hypotheses!)**:
gives `O(h log h √n + n δ)` in parameter-free `Õ(n + m)` time. -/
theorem tUnifiedVertexCut_minorFree_unconditional (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → ∀ {h : ℕ}, 3 ≤ h → IsKhMinorFree Γ h →
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          2 * cutExpansionConst * Real.sqrt (48 * minorFreeUncondLamConst) *
            ((h : ℝ) * Real.log (h : ℝ) * Real.sqrt (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δEff)) a :=
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for **unconditional
planar graphs (`IsPlanar Γ` alone, ZERO external hypotheses!)**:
gives exact `O(√n + n δ)` in parameter-free `Õ(n + m)` time. -/
theorem tUnifiedVertexCut_planar_unconditional (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → IsPlanar Γ →
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          7 * cutExpansionConst * Real.sqrt (4032 * Real.pi * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δEff)) a :=
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for **unconditional
exact zero-log bounded-orientable-genus graphs (`OrientableGenusAtMost Γ g` alone, ZERO external
hypotheses!)**: gives exact `O(√((g + 1) n) + n δ)` in parameter-free `Õ(n + m)` time. -/
theorem tUnifiedVertexCut_boundedGenus_unconditional (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
      let G := x.1.toDigraph
      let S : Finset (Fin x.1.n) := Output.cutSet y
      3 * x.1.n ≤ 167772160 * min S.card Sᶜ.card ∧
      (4 ≤ x.1.n → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf G Γ → ∀ {g : ℕ}, g ≤ x.1.n → OrientableGenusAtMost Γ g →
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          7 * cutExpansionConst *
            Real.sqrt (4032 * Real.pi * ((g : ℝ) + 1) * (x.1.n : ℝ)) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δEff)) a :=
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Standalone one-line projection of `tUnifiedVertexCut_simultaneous` for **unconditional
ARBITRARY `H`-induced-minor-free graphs (`IsInducedMinorFree H Γ` alone, ZERO
`HasHereditaryLineAvgDistortion` assumption!)**:
gives `O(√(|V(H)| + |E(H)| + 1) · log(|V(H)| + |E(H)| + 2) · √(log(m + 2)) · √(2 m + n) + n δ)`
in parameter-free `Õ(n + m)` time. -/
theorem tUnifiedVertexCut_inducedMinorFree_unconditional (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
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
  (tUnifiedVertexCut_simultaneous a).mono fun _ _ h =>
    ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## Section 4: Two-Sided Directed Cheeger Inequalities -/

/-- **Easy direction of Directed Cheeger**: for any digraph `G` on `2 ≤ n` vertices,
probability measure `π`, and capacities `c`, `γ_∞(G, π, c) ≤ 4 · minExpansion G π c`. -/
theorem gammaInfty_le_four_minExpansion {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m)
    (π : ProbMeasure n) (c : Capacities G) (hn : 2 ≤ n) :
    gammaInfty G π c ≤ 4 * minExpansion G π c := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  have hv01 : v0 ≠ v1 := fun h => by
    have := congrArg Fin.val h; simp [v0, v1] at this
  have hne : { r : ℝ | ∃ S : Finset (Fin n),
      S.Nonempty ∧ Sᶜ.Nonempty ∧ r = expansion G π c S }.Nonempty :=
    ⟨expansion G π c {v0}, {v0}, Finset.singleton_nonempty v0,
      ⟨v1, Finset.mem_compl.mpr (by simp [hv01.symm])⟩, rfl⟩
  have hdiv : gammaInfty G π c / 4 ≤ minExpansion G π c := by
    unfold minExpansion
    refine le_csInf hne ?_
    rintro r ⟨S, hSne, hScne, rfl⟩
    have hp : 0 < π.measure S := π.measure_pos_of_nonempty hSne
    have hq : 0 < π.measure Sᶜ := π.measure_pos_of_nonempty hScne
    have hα : 0 < min (π.measure S) (π.measure Sᶜ) := lt_min hp hq
    have hunit : IsUnitEmbedding π (cutIndicator π S) :=
      (cutIndicator_isBalanced π S hα (min_le_left _ _) (min_le_right _ _)).1
    have h1 := (gammaInfty_le_of_unit G π c hunit).trans
      (embedCost_cutIndicator_le G π c S hp hq)
    linarith
  linarith

/-- **Two-Sided Directed Vertex Expansion Cheeger Inequality**:
for any digraph `G` on `2 ≤ n` vertices and probability measure `π`,
`(1 / 4) · γ_∞(G, π) ≤ minExpansion G π (vertexCapacities G π) ≤ 896 · √(γ_∞(G, π) · Ξ_π(Γ))`. -/
theorem directed_cheeger_vertex_twoSided {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m)
    (π : ProbMeasure n) (hn : 2 ≤ n) :
    (1 / 4 : ℝ) * gammaInfty G π (vertexCapacities G π) ≤
        minExpansion G π (vertexCapacities G π) ∧
      minExpansion G π (vertexCapacities G π) ≤
        896 * Real.sqrt (gammaInfty G π (vertexCapacities G π) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) :=
  ⟨by linarith [gammaInfty_le_four_minExpansion G π (vertexCapacities G π) hn],
    directed_cheeger_vertex G π hn⟩

/-- **Two-Sided Directed Edge Conductance Cheeger Inequality** (`O(1)` factor, no `log(1/φ⃗)`):
for any digraph `G` on `2 ≤ n` vertices and positive arc weights `ω` with positive weighted
degrees,
`(1 / 4) · γ_∞(G, π_ω, c_ω) ≤ minExpansion G π_ω c_ω ≤ 896 · √((1/2 + ln 2) · γ_∞)`. -/
theorem directed_cheeger_edge_twoSided {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m)
    (ω : Fin m → ℝ) (hn : 2 ≤ n) (hω : ∀ e, 0 < ω e)
    (hdeg : ∀ v, 0 < weightedDeg G ω v) :
    let hn0 : 0 < n := by omega
    let πω := edgeMeasure G ω hn0 hdeg
    let cω := edgeCapacities G ω hn0 hω hdeg
    (1 / 4 : ℝ) * gammaInfty G πω cω ≤ minExpansion G πω cω ∧
      minExpansion G πω cω ≤
        896 * Real.sqrt (gammaInfty G πω cω * (1 / 2 + Real.log 2)) :=
  ⟨by linarith [gammaInfty_le_four_minExpansion G
        (edgeMeasure G ω (by omega) hdeg) (edgeCapacities G ω (by omega) hω hdeg) hn],
    directed_cheeger_edge G ω hn hω hdeg⟩

/-! ## Section 5: Directed Vertex Expansion & Single-Separator Word-RAM Specializations -/

/-- Pointwise directed vertex expansion specialization of `DirectedCutInput.accepts`
(companion to `DirectedCutInput.accepts_edgeConductance`): cancels `capRatioMax ≤ 1`. -/
theorem accepts_vertexExpansion (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    {α : ℝ} (hα : 0 < α) (hk : x.1.kappaNum ≠ 0) (hκα : x.1.κ = 1 / α)
    (hex : ∃ S₀ : Finset (Fin x.1.n),
      α ≤ (x.1.toMeasure x.2).measure S₀ ∧ α ≤ (x.1.toMeasure x.2).measure S₀ᶜ) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    α / cutBalanceConst ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        2 * cutExpansionConst *
          Real.sqrt (balancedExpansion α G π (vertexCapacities G π) *
            ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
          cutExpansionConst * x.1.δ := by
  dsimp only
  obtain ⟨hbal, hexp⟩ :=
    DirectedCutInput.accepts_vs_balancedExpansion x y hacc hα hk hκα hex
  refine ⟨hbal, ?_⟩
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  rw [hc, expansion_vertexCapacities G π S] at hexp
  have hM_le : capRatioMax G π (vertexCapacities G π) ≤ 1 :=
    capRatioMax_vertexCapacities_le_one G π
  have hbal_nn : 0 ≤ balancedExpansion α G π (vertexCapacities G π) := by
    obtain ⟨S₀, hS₀, hS₀c⟩ := hex
    unfold balancedExpansion
    refine le_csInf ⟨expansion G π (vertexCapacities G π) S₀, S₀, hS₀, hS₀c, rfl⟩ ?_
    rintro r ⟨S', _, _, rfl⟩
    exact expansion_nonneg G π (vertexCapacities G π) S'
  have hXi_nn : 0 ≤ ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) :=
    le_of_lt (lt_trans zero_lt_one (one_lt_ballEntropyProfile π _))
  have hsqrt :
      Real.sqrt (balancedExpansion α G π (vertexCapacities G π) *
          capRatioMax G π (vertexCapacities G π) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        Real.sqrt (balancedExpansion α G π (vertexCapacities G π) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) :=
    Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hbal_nn hM_le) hXi_nn)
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  nlinarith

/-- **Compiled Word-RAM Directed Vertex Expansion (`tDirectedSpectralCut_vertexExpansion`)**:
direct `.mono` lift of `tDirectedSpectralCut a` (companion to
`tDirectedSpectralCut_edgeConductance`). -/
theorem tDirectedSpectralCut_vertexExpansion (a : ℕ) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      (x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2) →
        ∀ {α : ℝ}, 0 < α → x.1.kappaNum ≠ 0 → x.1.κ = 1 / α →
          (∃ S₀ : Finset (Fin x.1.n),
            α ≤ (x.1.toMeasure x.2).measure S₀ ∧ α ≤ (x.1.toMeasure x.2).measure S₀ᶜ) →
          let G := x.1.toDigraph
          let π := x.1.toMeasure x.2
          let S : Finset (Fin x.1.n) := Output.cutSet y
          α / cutBalanceConst ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              2 * cutExpansionConst *
                Real.sqrt (balancedExpansion α G π (vertexCapacities G π) *
                  ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
                cutExpansionConst * x.1.δ)) a :=
  (tDirectedSpectralCut a).mono fun x y hacc =>
    ⟨hacc, fun hc {_α} hα hk hκα hex =>
      accepts_vertexExpansion x y hacc hc hα hk hκα hex⟩

/-- Pointwise single-separator guarantee (NO hereditary hypothesis!): compares
`DirectedCutInput.accepts` at `κ = 6` against ANY single `(2 / 3)`-component separator `Z`
(`O(√(π(Z) · Ξ(Γ)) + δ)` expansion, and `O(√(|Z| · n · Ξ(Γ)) + n δ)` boundary cardinality
under uniform `π`). -/
theorem accepts_vs_optSeparator (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hpi : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v ≤ 1 / 6)
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 6)
    (Z : Finset (Fin x.1.n))
    (hcomp : ∀ c : (Γ.induce {v : Fin x.1.n | v ∉ Z}).ConnectedComponent,
      (x.1.toMeasure x.2).measure (compVerts Γ Z c) ≤ 2 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    1 / (6 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        12 * cutExpansionConst *
          Real.sqrt (π.measure Z * ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
          cutExpansionConst * x.1.δ ∧
      ((∀ v : Fin x.1.n, π v = 1 / (x.1.n : ℝ)) →
        min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
          12 * cutExpansionConst *
            Real.sqrt ((Z.card : ℝ) * (x.1.n : ℝ) *
              ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
            cutExpansionConst * (x.1.n : ℝ) * x.1.δ) := by
  classical
  dsimp only
  set G := x.1.toDigraph
  set π := x.1.toMeasure x.2
  set S : Finset (Fin x.1.n) := Output.cutSet y
  obtain ⟨_, hbal0, hexp0⟩ := hacc
  have heff : x.1.effKappa = 6 := by simp [DirectedCutData.effKappa, hk, hκ]
  have htar : x.1.targetGamma x.2 = gammaKappa G π (vertexCapacities G π) 6 := by
    unfold DirectedCutData.targetGamma
    rw [if_neg hk, hκ, hc]
  rw [heff] at hbal0
  rw [htar, hc, expansion_vertexCapacities G π S] at hexp0
  have hbal : 1 / (6 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) := by
    have hrew : 1 / (cutBalanceConst * 6) = 1 / (6 * cutBalanceConst) := by ring
    linarith
  -- Bound `gammaKappa G π (vertexCapacities G π) 6 ≤ 144 * π.measure Z`.
  have hgam_le : gammaKappa G π (vertexCapacities G π) 6 ≤ 144 * π.measure Z := by
    by_cases hZ : π.measure Z ≤ 1 / 6
    · obtain ⟨A, B, hAB, _, _, huniv, hnoEdge, hA, hB⟩ :=
        exists_partition_of_component_separator Γ π Z hZ hcomp
      have hAc : 1 / 6 ≤ π.measure Aᶜ :=
        hB.trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_compl_iff_disjoint_left.mpr hAB) fun v _ _ => le_of_lt (π.pos v))
      have hbdry_sub : G.outBoundary A ⊆ Z := by
        intro v hv
        rw [Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph.outBoundary,
          Finset.mem_filter, Finset.mem_compl] at hv
        obtain ⟨hvA, e, htA, hhv⟩ := hv
        have hadj : Γ.Adj (G.tail e) v := hhv ▸ hbi.adj_of_arc e
        have hvB : v ∉ B := fun hvB => hnoEdge (G.tail e) htA v hvB hadj
        have hvU : v ∈ A ∪ Z ∪ B := huniv ▸ Finset.mem_univ v
        simp only [Finset.mem_union] at hvU
        rcases hvU with (h1 | h2) | h3
        · exact absurd h1 hvA
        · exact h2
        · exact absurd h3 hvB
      have hbdry_le : π.measure (G.outBoundary A) ≤ π.measure Z :=
        Finset.sum_le_sum_of_subset_of_nonneg hbdry_sub fun v _ _ => le_of_lt (π.pos v)
      have hmin_ge : (1 / 6 : ℝ) ≤ min (π.measure A) (π.measure Aᶜ) := le_min hA hAc
      have hexpA : expansion G π (vertexCapacities G π) A ≤ 6 * π.measure Z := by
        rw [expansion_vertexCapacities G π A]
        unfold directedVertexExpansion
        calc
          min (π.measure (G.outBoundary A)) (π.measure (G.outBoundary Aᶜ)) /
              min (π.measure A) (π.measure Aᶜ)
              ≤ π.measure (G.outBoundary A) / min (π.measure A) (π.measure Aᶜ) :=
                div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)
          _ ≤ π.measure Z / (1 / 6 : ℝ) :=
                div_le_div₀ (Finset.sum_nonneg fun v _ => le_of_lt (π.pos v))
                  hbdry_le (by norm_num) hmin_ge
          _ = 6 * π.measure Z := by ring
      have h1 := gammaKappa_le_four_expansion G π (vertexCapacities G π)
        (α := 1 / 6) (by norm_num) hA hAc
      rw [show (1 : ℝ) / (1 / 6 : ℝ) = 6 by norm_num] at h1
      have hZ_nn : 0 ≤ π.measure Z := Finset.sum_nonneg fun v _ => le_of_lt (π.pos v)
      linarith
    · push Not at hZ
      -- Use the empty graph `⊥` with `Z = ∅` to pick a `(1 / 6)`-balanced set `A`.
      have hcomp_bot :
          ∀ c : ((⊥ : SimpleGraph (Fin x.1.n)).induce
              {v : Fin x.1.n | v ∉ (∅ : Finset _)}).ConnectedComponent,
            π.measure (compVerts (⊥ : SimpleGraph (Fin x.1.n)) ∅ c) ≤ 2 / 3 := by
        intro c
        obtain ⟨⟨w, hw⟩, hw_rep⟩ := c.exists_rep
        have hsub : compVerts (⊥ : SimpleGraph (Fin x.1.n)) ∅ c ⊆ {w} := by
          intro v hv
          obtain ⟨hv0, hcv⟩ := (Finset.mem_filter.mp hv).2
          obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hw_rep.trans hcv.symm)
          cases p with
          | nil => exact Finset.mem_singleton_self w
          | cons hadj _ => exact False.elim hadj
        have hle : π.measure (compVerts (⊥ : SimpleGraph (Fin x.1.n)) ∅ c) ≤ π w := by
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => le_of_lt (π.pos v)
          simpa [ProbMeasure.measure] using this
        linarith [hpi w]
      obtain ⟨A, B, hAB, _, _, _, _, hA, hB⟩ :=
        exists_partition_of_component_separator (⊥ : SimpleGraph (Fin x.1.n)) π ∅
          (by simp [ProbMeasure.measure]) hcomp_bot
      have hAc : 1 / 6 ≤ π.measure Aᶜ :=
        hB.trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_compl_iff_disjoint_left.mpr hAB) fun v _ _ => le_of_lt (π.pos v))
      have hmin_ge : (1 / 6 : ℝ) ≤ min (π.measure A) (π.measure Aᶜ) := le_min hA hAc
      have hexpA : expansion G π (vertexCapacities G π) A ≤ 6 := by
        rw [expansion_vertexCapacities G π A]
        unfold directedVertexExpansion
        calc
          min (π.measure (G.outBoundary A)) (π.measure (G.outBoundary Aᶜ)) /
              min (π.measure A) (π.measure Aᶜ)
              ≤ π.measure (G.outBoundary A) / min (π.measure A) (π.measure Aᶜ) :=
                div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)
          _ ≤ 1 / (1 / 6 : ℝ) :=
                div_le_div₀ zero_le_one (π.measure_le_one _) (by norm_num) hmin_ge
          _ = 6 := by norm_num
      have h1 := gammaKappa_le_four_expansion G π (vertexCapacities G π)
        (α := 1 / 6) (by norm_num) hA hAc
      rw [show (1 : ℝ) / (1 / 6 : ℝ) = 6 by norm_num] at h1
      linarith
  have hM_le : capRatioMax G π (vertexCapacities G π) ≤ 1 :=
    capRatioMax_vertexCapacities_le_one G π
  have hM_nn : 0 ≤ capRatioMax G π (vertexCapacities G π) :=
    capRatioMax_nonneg G π (vertexCapacities G π)
  have hXi_nn : 0 ≤ ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) :=
    le_of_lt (lt_trans zero_lt_one (one_lt_ballEntropyProfile π _))
  have hZ_nn : 0 ≤ π.measure Z := Finset.sum_nonneg fun v _ => le_of_lt (π.pos v)
  have hprod :
      gammaKappa G π (vertexCapacities G π) 6 *
          capRatioMax G π (vertexCapacities G π) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)) ≤
        144 * (π.measure Z * ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) := by
    have h1 : gammaKappa G π (vertexCapacities G π) 6 *
        capRatioMax G π (vertexCapacities G π) ≤ 144 * π.measure Z :=
      (mul_le_mul_of_nonneg_right hgam_le hM_nn).trans
        (mul_le_of_le_one_right (by linarith) hM_le)
    have h2 := mul_le_mul_of_nonneg_right h1 hXi_nn
    linarith
  have hsqrt :
      Real.sqrt (gammaKappa G π (vertexCapacities G π) 6 *
          capRatioMax G π (vertexCapacities G π) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) ≤
        12 * Real.sqrt (π.measure Z *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) := by
    calc
      Real.sqrt (gammaKappa G π (vertexCapacities G π) 6 *
          capRatioMax G π (vertexCapacities G π) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
          ≤ Real.sqrt (144 * (π.measure Z *
              ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))) :=
            Real.sqrt_le_sqrt hprod
      _ = 12 * Real.sqrt (π.measure Z *
            ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) := by
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 144 = 12 by
                rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hc_nn : 0 ≤ cutExpansionConst := by norm_num [cutExpansionConst]
  have hexp : directedVertexExpansion G π S ≤
      12 * cutExpansionConst *
        Real.sqrt (π.measure Z * ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
        cutExpansionConst * x.1.δ := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt hc_nn
    linarith
  refine ⟨hbal, hexp, fun hπ_unif => ?_⟩
  have hbal_pos : 0 < min (π.measure S) (π.measure Sᶜ) :=
    lt_of_lt_of_le (by norm_num [cutBalanceConst]) hbal
  have hcard := min_outBoundary_card_le_of_directedVertexExpansion hπ_unif S hexp hbal_pos
  have hn_pos : (0 : ℝ) < (x.1.n : ℝ) := by
    have := x.2.n_ge_two; exact_mod_cast (by omega : 0 < x.1.n)
  have hmeasZ : π.measure Z = (Z.card : ℝ) / (x.1.n : ℝ) := by
    unfold ProbMeasure.measure
    rw [Finset.sum_congr rfl fun v _ => hπ_unif v, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hsqrt_n :
      (x.1.n : ℝ) * Real.sqrt (π.measure Z *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) =
        Real.sqrt ((Z.card : ℝ) * (x.1.n : ℝ) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) := by
    rw [hmeasZ]
    calc
      (x.1.n : ℝ) * Real.sqrt (((Z.card : ℝ) / (x.1.n : ℝ)) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))
          = Real.sqrt ((x.1.n : ℝ) ^ 2) *
              Real.sqrt (((Z.card : ℝ) / (x.1.n : ℝ)) *
                ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) := by
            rw [Real.sqrt_sq (le_of_lt hn_pos)]
      _ = Real.sqrt ((x.1.n : ℝ) ^ 2 * (((Z.card : ℝ) / (x.1.n : ℝ)) *
            ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt ((Z.card : ℝ) * (x.1.n : ℝ) *
            ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) := by
            congr 1; field_simp [ne_of_gt hn_pos]
  have hrew :
      (x.1.n : ℝ) * (12 * cutExpansionConst *
          Real.sqrt (π.measure Z * ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
        cutExpansionConst * x.1.δ) =
      12 * cutExpansionConst *
        Real.sqrt ((Z.card : ℝ) * (x.1.n : ℝ) *
          ballEntropyProfile π (shadowGraph G (vertexCapacities G π))) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by
    calc
      _ = 12 * cutExpansionConst * ((x.1.n : ℝ) *
            Real.sqrt (π.measure Z *
              ballEntropyProfile π (shadowGraph G (vertexCapacities G π)))) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ := by ring
      _ = _ := by rw [hsqrt_n]
  exact hcard.trans_eq hrew

/-- **Compiled Word-RAM Balanced Vertex Separator vs. ANY Single `(2 / 3)`-Component Separator
(`tDirectedSpectralCut_vs_optSeparator`)**:
NO hereditary hypothesis! Direct `.mono` lift of `tDirectedSpectralCut a` at `κ = 6`,
achieving `O(√(OPT_{2/3}(G) · n · Ξ(G)) + n δ)` out-boundary cardinality under uniform `π`. -/
theorem tDirectedSpectralCut_vs_optSeparator (a : ℕ) :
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
  (tDirectedSpectralCut a).mono fun x y hacc =>
    ⟨hacc, fun {_Γ} hbi hc hpi hk hκ Z hcomp =>
      accepts_vs_optSeparator x y hacc hbi hc hpi hk hκ Z hcomp⟩

end BlockFlow.Word.DirectedSpectral
