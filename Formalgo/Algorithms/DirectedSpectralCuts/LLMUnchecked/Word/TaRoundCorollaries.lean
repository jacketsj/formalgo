import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.TaRoundRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.DualCostCutRegion
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.UnifiedCutCorollaries
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.K4FatSparseCover
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.ArbitraryH
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.InducedMinors.PaddedTaRounding
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MixedSphereSeparators
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.UnconditionalMinorFree

set_option linter.all false

/-!
# End-to-End Parameter-Free `Õ(n + m)` Word-RAM `T_a`-Rounded Spectral Cuts & Hollow-Sphere Bounds

1. **Hollow-Sphere Unconditional Optimal (`2 ≤ d`) and `d ≥ 4` Zero-`d`-Dependence Corollaries**
   (Section 1):
   - `tDirectedSpectralCut_sphereGraph_unconditional_optimal` & `_d4`
   - `tUnifiedVertexCut_sphereGraph_unconditional_optimal` & `_d4`
2. **Pure-Math Structural Bridges** (Section 2):
   - `sparseCover_to_separatingDecomp_general`: removes `Γ.Connected` from Conroy–Filtser Theorem 4
     via component-wise independent product of separating decompositions.
   - `regionIntersection_isKSubdivInducedMinorFree` & `regionIntersection_gamma_balanced_le`:
     every region-intersection graph over a `K_h`-minor-free host graph excludes `K_h^{(1)}` as
     an induced minor and therefore satisfies `γ_{5/3} ≤ O(h² log² h)`.
   - `dualCert_to_vertexLengths_spec`: exact rational vertex lengths `ℓ(v)` extracted from a
     `DualCertOut` potential `φ` via `Nat.sqrt`.
3. **Compiled Genuine `Õ(n + m)` Word-RAM `T_a`-Rounded Spectral Cut (`tSpectralTaCut`)**
   (Sections 3–5):
   composes `parseUnifiedVertexCutRegion` → `unifiedBuildInvDegKeepReg` →
   `spectralSolveCoreRegion` → `roundComputeNormKeepRegion` → `dualCertSolverRegion` →
   `natIntSqrtRegion` → `taRoundCoreRegion` into ONE single parameter-free Word-RAM algorithm
   (`SolvesNearLinearMC UnifiedVertexCutInput`) achieving ZERO-`√(log m)` balanced vertex cuts on:
   - generic weak-diameter `β`-separating / `(σ, τ)`-sparse-cover / `(α, δ)`-padded-decomp classes,
   - `K_3^{(1)}`- and `K_4^{(1)}`-induced-minor-free graphs (**unconditional `O(√(2m + n) + nδ)`**),
   - 2D disk graphs and 2D mixed disk–circle graphs (**`O(√(2m + n) + n δ)`**),
   - `K_h`-minor-free region-intersection graphs (**`O(h³ log h √(2m + n) + h² n δ)`**).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine Engine.Coordinates Engine.Library MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.BlockConvexFlow Formalgo.Algorithms.BlockConvexFlow.Word
open Formalgo.Algorithms.DirectedSpectralCuts.Math
open Formalgo.Algorithms.DirectedSpectralCuts.Word
open BlockFlow.Word.Exit.Pass BlockFlow.Word.Setup BlockFlow.Word.Setup.Arith
open BlockFlow.Word.Program BlockFlow.Word.Program.CoreSeedPoly
open BlockFlow.Word.Applications.Direct

/-! ## Section 1: Hollow-Sphere Unconditional Optimal (`2 ≤ d`) and `d ≥ 4` Corollaries -/

section HollowSphereCorollaries

/-- Acceptance-level unconditional OPTIMAL balanced vertex separator for arbitrary **hollow sphere
graphs** in ALL dimensions `2 ≤ d` (ZERO nesting height `L`, ZERO ply, ZERO hidden `d`-constants!).
-/
theorem accepts_sphereGraph_unconditional_allDim_optimal_separator
    (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    {d : ℕ} (hd : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hsph : IsSphereGraph d Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    let s_mix := 49152 * Real.sqrt (d : ℝ) *
      (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
      (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        10 * cutExpansionConst *
          Real.sqrt (s_mix * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) / (x.1.n : ℝ)) +
          cutExpansionConst * x.1.δ ∧
      min ((G.outBoundary S).card : ℝ) ((G.outBoundary Sᶜ).card : ℝ) ≤
        10 * cutExpansionConst *
          Real.sqrt (s_mix * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
          cutExpansionConst * (x.1.n : ℝ) * x.1.δ :=
  accepts_mixedBallSphere_unconditional_allDim_optimal_separator x y hacc hd hbi
    hsph.isMixedBallSphereGraph hm_nn hedge hπ hc hk hκ

/-- Near-linear Word-RAM balanced vertex separator guarantee for `tDirectedSpectralCut` on
**arbitrary hollow sphere graphs** in ALL dimensions `2 ≤ d` (ZERO nesting height `L`, ZERO ply,
ZERO hidden `d`-constants!). -/
theorem tDirectedSpectralCut_sphereGraph_unconditional_optimal (a : ℕ)
    (h : TDirectedSpectralCut a) :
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
  h.mono fun x y hacc =>
    ⟨hacc, fun {_} hd {_} hbi hsph {_} hm_nn hedge hπ hc hk hκ =>
      accepts_sphereGraph_unconditional_allDim_optimal_separator x y hacc hd hbi hsph
        hm_nn hedge hπ hc hk hκ⟩

/-- Acceptance-level unconditional `d ≥ 4` **hollow sphere graph** balanced vertex separator
(ZERO nesting height `L`, ZERO ply, ZERO `d`-dependence!). -/
theorem accepts_sphereGraph_unconditional_d4_separator
    (x : DirectedCutInput) (y : Output)
    (hacc : DirectedCutInput.accepts x y)
    (hn4 : 4 ≤ x.1.n) {d : ℕ} (hd4 : 4 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hsph : IsSphereGraph d Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir)
    (hπ : ∀ v : Fin x.1.n, (x.1.toMeasure x.2) v = 1 / (x.1.n : ℝ))
    (hc : x.1.toCapacities x.2 = vertexCapacities x.1.toDigraph (x.1.toMeasure x.2))
    (hk : x.1.kappaNum ≠ 0) (hκ : x.1.κ = 5 / 3) :
    let G := x.1.toDigraph
    let π := x.1.toMeasure x.2
    let S : Finset (Fin x.1.n) := Output.cutSet y
    3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
      directedVertexExpansion G π S ≤
        4096 * cutExpansionConst *
          Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
          ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
          cutExpansionConst * x.1.δ :=
  accepts_mixedBallSphere_unconditional_d4_separator x y hacc hn4 hd4 hbi
    hsph.isMixedBallSphereGraph hm_nn hedge hπ hc hk hκ

/-- Near-linear Word-RAM balanced vertex separator guarantee for `tDirectedSpectralCut` on
**arbitrary hollow sphere graphs** in ALL dimensions `d ≥ 4` (ZERO nesting height `L`, ZERO ply,
ZERO `d`-dependence!). -/
theorem tDirectedSpectralCut_sphereGraph_unconditional_d4 (a : ℕ)
    (h : TDirectedSpectralCut a) :
    SolvesNearLinearMC DirectedCutInput (fun x y =>
      DirectedCutInput.accepts x y ∧
      ∀ (_ : 4 ≤ x.1.n) {d : ℕ}, 4 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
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
          3 / (5 * cutBalanceConst) ≤ min (π.measure S) (π.measure Sᶜ) ∧
            directedVertexExpansion G π S ≤
              4096 * cutExpansionConst *
                Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
                ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) +
                cutExpansionConst * x.1.δ) a :=
  h.mono fun x y hacc =>
    ⟨hacc, fun hn4 {_} hd4 {_} hbi hsph {_} hm_nn hedge hπ hc hk hκ =>
      accepts_sphereGraph_unconditional_d4_separator x y hacc hn4 hd4 hbi hsph
        hm_nn hedge hπ hc hk hκ⟩

/-- Parameter-free `tUnifiedVertexCut` acceptance guarantee for **arbitrary hollow sphere graphs**
in ALL dimensions `2 ≤ d` (ZERO nesting height `L`, ZERO ply, ZERO hidden `d`-constants!). -/
theorem unified_accepts_sphereGraph_unconditional_optimal
    (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    {d : ℕ} (hd : 2 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hsph : IsSphereGraph d Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir) :
    let s_mix := 49152 * Real.sqrt (d : ℝ) *
      (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
      (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      10 * cutExpansionConst *
        Real.sqrt (s_mix * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δEff :=
  unified_accepts_mixedBallSphere_unconditional_allDim_optimal x y hacc hd hbi
    hsph.isMixedBallSphereGraph hm_nn hedge

/-- Parameter-free genuine `Õ(n + m)` Word-RAM balanced vertex separator for **arbitrary hollow
sphere graphs** in ALL dimensions `2 ≤ d` (ZERO nesting height `L`, ZERO ply, ZERO hidden
`d`-constants!) via `tUnifiedVertexCut`. -/
theorem tUnifiedVertexCut_sphereGraph_unconditional_optimal (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
      ∀ {d : ℕ}, 2 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          let s_mix := 49152 * Real.sqrt (d : ℝ) *
            (2 * m_undir + (x.1.n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
            (x.1.n : ℝ) ^ (1 - (2 : ℝ) / (d : ℝ))
          min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
              ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
            10 * cutExpansionConst *
              Real.sqrt (s_mix * (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) * (x.1.n : ℝ)) +
              cutExpansionConst * (x.1.n : ℝ) * x.1.δEff) a :=
  (tUnifiedVertexCut a).mono fun x y hacc =>
    ⟨hacc, fun {_} hd {_} hbi hsph {_} hm_nn hedge =>
      unified_accepts_sphereGraph_unconditional_optimal x y hacc hd hbi hsph hm_nn hedge⟩

/-- Parameter-free `tUnifiedVertexCut` acceptance guarantee for **arbitrary hollow sphere graphs**
in ALL dimensions `d ≥ 4` (ZERO nesting height `L`, ZERO ply, ZERO `d`-dependence!). -/
theorem unified_accepts_sphereGraph_unconditional_d4
    (x : UnifiedVertexCutInput) (y : Output)
    (hacc : UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y)
    (hn4 : 4 ≤ x.1.n) {d : ℕ} (hd4 : 4 ≤ d)
    {Γ : SimpleGraph (Fin x.1.n)} (hbi : IsBidirectedOf x.1.toDigraph Γ)
    (hsph : IsSphereGraph d Γ)
    {m_undir : ℝ} (hm_nn : 0 ≤ m_undir)
    (hedge : (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir) :
    min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
        ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
      4096 * cutExpansionConst *
        Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
        ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
        cutExpansionConst * (x.1.n : ℝ) * x.1.δEff :=
  unified_accepts_mixedBallSphere_unconditional_d4 x y hacc hn4 hd4 hbi
    hsph.isMixedBallSphereGraph hm_nn hedge

/-- Parameter-free genuine `Õ(n + m)` Word-RAM balanced vertex separator for **arbitrary hollow
sphere graphs** in ALL dimensions `d ≥ 4` (ZERO nesting height `L`, ZERO ply, ZERO
`d`-dependence!) via `tUnifiedVertexCut`. -/
theorem tUnifiedVertexCut_sphereGraph_unconditional_d4 (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput (fun x y =>
      UnifiedVertexCutInput.accepts DirectedCutInput.acceptsDual x y ∧
      ∀ (_ : 4 ≤ x.1.n) {d : ℕ}, 4 ≤ d → ∀ {Γ : SimpleGraph (Fin x.1.n)},
        IsBidirectedOf x.1.toDigraph Γ → IsSphereGraph d Γ →
        ∀ {m_undir : ℝ}, 0 ≤ m_undir →
          (∑ v : Fin x.1.n, (deg Γ v : ℝ)) ≤ 2 * m_undir →
          min ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)).card : ℝ)
              ((x.1.toDigraph.outBoundary (Output.cutSet (n := x.1.n) y)ᶜ).card : ℝ) ≤
            4096 * cutExpansionConst *
              Real.sqrt (2 + Real.log (1 + 2 * m_undir / (x.1.n : ℝ))) *
              ((2 * m_undir + (x.1.n : ℝ)) / (x.1.n : ℝ) ^ 2) ^ ((1 : ℝ) / d) * (x.1.n : ℝ) +
              cutExpansionConst * (x.1.n : ℝ) * x.1.δEff) a :=
  (tUnifiedVertexCut a).mono fun x y hacc =>
    ⟨hacc, fun hn4 {_} hd4 {_} hbi hsph {_} hm_nn hedge =>
      unified_accepts_sphereGraph_unconditional_d4 x y hacc hn4 hd4 hbi hsph hm_nn hedge⟩

end HollowSphereCorollaries

/-! ## Section 2: Pure-Math Structural Bridges -/

section StructuralBridges

/-- **Component-Wise Conroy–Filtser Sparse Cover → Separating Decomposition (NO `Γ.Connected`!)**:
any graph `Γ : SimpleGraph (Fin n)` (even disconnected!) with a `(σ, τ)`-sparse cover at scale
`Δ > 0` (`1 ≤ σ`, `1 ≤ τ`) admits a weak-diameter `(28 * σ * Real.log (4 * τ))`-separating
decomposition at scale `Δ` (via independent product across connected components). -/
theorem sparseCover_to_separatingDecomp_general {n : ℕ} {Γ : SimpleGraph (Fin n)}
    {ℓ : Fin n → ℝ} (hℓ : ∀ v, 0 ≤ ℓ v)
    {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : 1 ≤ σ) {τ : ℕ} (hτ : 1 ≤ τ)
    (hcover : HasSparseCover Γ ℓ Δ σ τ) :
    HasWeakDiamSeparatingDecomp Γ ℓ Δ (28 * σ * Real.log (4 * (τ : ℝ))) := by
  classical
  obtain ⟨mCov, C, hC_diam, hC_ball, hC_ov⟩ := hcover
  -- For each connected component `c`, build a separating decomposition on its induced subgraph.
  let compV (c : Γ.ConnectedComponent) : Finset (Fin n) :=
    Finset.univ.filter fun v => Γ.connectedComponentMk v = c
  have hcomp_ne : ∀ c : Γ.ConnectedComponent, (compV c).Nonempty := fun c => by
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  let eComp (c : Γ.ConnectedComponent) : Fin (compV c).card ≃ {v : Fin n // v ∈ compV c} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (compV c))).symm
  let ιComp (c : Γ.ConnectedComponent) : Fin (compV c).card ↪ Fin n :=
    ⟨fun i => (eComp c i).1, fun _ _ h => eComp c |>.injective (Subtype.ext h)⟩
  let Γc (c : Γ.ConnectedComponent) : SimpleGraph (Fin (compV c).card) := Γ.comap (ιComp c)
  let ℓc (c : Γ.ConnectedComponent) : Fin (compV c).card → ℝ := fun i => ℓ (ιComp c i)
  -- Walk length and reachability coincide between `Γ` and `Γc c` inside component `c`.
  have hwalk_lift : ∀ (c : Γ.ConnectedComponent) {a b : Fin (compV c).card}
      (p : Γ.Walk (ιComp c a) (ιComp c b)),
      ∃ q : (Γc c).Walk a b, vertexPathLen (ℓc c) q = vertexPathLen ℓ p := by
    intro c a b p
    have ha_mem : ιComp c a ∈ compV c := (eComp c a).2
    have hrec : ∀ {u v : Fin n} (p : Γ.Walk u v) (hu : u ∈ compV c) (hv : v ∈ compV c),
        ∃ q : (Γc c).Walk ((eComp c).symm ⟨u, hu⟩) ((eComp c).symm ⟨v, hv⟩),
          vertexPathLen (ℓc c) q = vertexPathLen ℓ p := by
      intro u v p
      induction p with
      | @nil u0 =>
        intro hu hv
        exact ⟨SimpleGraph.Walk.nil, by simp [vertexPathLen]⟩
      | @cons x y z hxy tail ih =>
        intro hx hz
        have hy : y ∈ compV c := by
          simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact (SimpleGraph.ConnectedComponent.sound hxy.reachable).symm.trans hx
        obtain ⟨q_tail, hq_len⟩ := ih hy hz
        have hadj : (Γc c).Adj ((eComp c).symm ⟨x, hx⟩) ((eComp c).symm ⟨y, hy⟩) := by
          change Γ.Adj (ιComp c ((eComp c).symm ⟨x, hx⟩)) (ιComp c ((eComp c).symm ⟨y, hy⟩))
          simpa [ιComp] using hxy
        refine ⟨SimpleGraph.Walk.cons hadj q_tail, ?_⟩
        have hx' : ιComp c ((eComp c).symm ⟨x, hx⟩) = x := by simp [ιComp]
        have hy' : ιComp c ((eComp c).symm ⟨y, hy⟩) = y := by simp [ιComp]
        simp only [vertexPathLen, ℓc, hx', hy', hq_len]
    obtain ⟨q, hq⟩ := hrec p ha_mem (eComp c b).2
    have ha_eq : (eComp c).symm ⟨ιComp c a, ha_mem⟩ = a := by simp [ιComp]
    have hb_eq : (eComp c).symm ⟨ιComp c b, (eComp c b).2⟩ = b := by simp [ιComp]
    have hcopy : ∀ {a' b' : Fin (compV c).card} (ha : a' = a) (hb : b' = b)
        (q0 : (Γc c).Walk a' b'),
        vertexPathLen (ℓc c) (q0.copy ha hb) = vertexPathLen (ℓc c) q0 := by
      rintro _ _ rfl rfl _; rfl
    exact ⟨q.copy ha_eq hb_eq, (hcopy ha_eq hb_eq q).trans hq⟩
  have hwalk_push : ∀ (c : Γ.ConnectedComponent) {a b : Fin (compV c).card}
      (q : (Γc c).Walk a b),
      ∃ p : Γ.Walk (ιComp c a) (ιComp c b), vertexPathLen ℓ p = vertexPathLen (ℓc c) q := by
    intro c a b q
    induction q with
    | nil => exact ⟨SimpleGraph.Walk.nil, by simp [vertexPathLen]⟩
    | @cons x y z hxy tail ih =>
      obtain ⟨p_tail, hp_len⟩ := ih
      exact ⟨SimpleGraph.Walk.cons hxy p_tail, by simp [vertexPathLen, ℓc, hp_len]⟩
  have hdist_eq : ∀ (c : Γ.ConnectedComponent) (a b : Fin (compV c).card),
      vertexDist (Γc c) (ℓc c) a b = vertexDist Γ ℓ (ιComp c a) (ιComp c b) := by
    intro c a b
    have hreach_Γ : Γ.Reachable (ιComp c a) (ιComp c b) := by
      have ha := (Finset.mem_filter.mp (eComp c a).2).2
      have hb := (Finset.mem_filter.mp (eComp c b).2).2
      exact SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
    have hreach_c : (Γc c).Reachable a b := by
      obtain ⟨p⟩ := hreach_Γ
      obtain ⟨q, _⟩ := hwalk_lift c p
      exact ⟨q⟩
    apply le_antisymm
    · refine le_csInf ?_ ?_
      · obtain ⟨p⟩ := hreach_Γ; exact ⟨vertexPathLen ℓ p, p, rfl⟩
      · rintro _ ⟨p, rfl⟩
        obtain ⟨q, hq⟩ := hwalk_lift c p
        rw [← hq]
        exact vertexDist_le_walkLen (Γc c) (fun i => hℓ (ιComp c i)) q
    · refine le_csInf ?_ ?_
      · obtain ⟨q⟩ := hreach_c; exact ⟨vertexPathLen (ℓc c) q, q, rfl⟩
      · rintro _ ⟨q, rfl⟩
        obtain ⟨p, hp⟩ := hwalk_push c q
        rw [← hp]
        exact vertexDist_le_walkLen Γ hℓ p
  have hcomp_sep : ∀ c : Γ.ConnectedComponent,
      HasWeakDiamSeparatingDecomp (Γc c) (ℓc c) Δ (28 * σ * Real.log (4 * (τ : ℝ))) := by
    intro c
    have hconn_c : (Γc c).Connected := by
      haveI : Nonempty (Fin (compV c).card) := by
        obtain ⟨v, hv⟩ := hcomp_ne c
        exact ⟨(eComp c).symm ⟨v, hv⟩⟩
      exact SimpleGraph.Connected.mk fun a b => by
        have ha := (Finset.mem_filter.mp (eComp c a).2).2
        have hb := (Finset.mem_filter.mp (eComp c b).2).2
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
        obtain ⟨q, _⟩ := hwalk_lift c p
        exact ⟨q⟩
    have hcov_c : HasSparseCover (Γc c) (ℓc c) Δ σ τ := by
      refine ⟨mCov, fun i => Finset.univ.filter fun a => ιComp c a ∈ C i, ?_, ?_, ?_⟩
      · intro i a ha b hb
        have ha' : ιComp c a ∈ C i := (Finset.mem_filter.mp ha).2
        have hb' : ιComp c b ∈ C i := (Finset.mem_filter.mp hb).2
        exact ⟨hconn_c a b, by rw [hdist_eq c a b]; exact (hC_diam i _ ha' _ hb').2⟩
      · intro a
        obtain ⟨i, hi⟩ := hC_ball (ιComp c a)
        refine ⟨i, fun b hreach hdb => ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, hi (ιComp c b) ?_ ?_⟩
        · obtain ⟨q⟩ := hreach; obtain ⟨p, _⟩ := hwalk_push c q; exact ⟨p⟩
        · rwa [← hdist_eq c a b]
      · intro a
        have hfeq : (Finset.univ.filter fun i : Fin mCov =>
              a ∈ Finset.univ.filter fun a' => ιComp c a' ∈ C i) =
            Finset.univ.filter fun i : Fin mCov => ιComp c a ∈ C i := by
          ext i; simp
        rw [hfeq]
        exact hC_ov (ιComp c a)
    exact sparseCover_to_separatingDecomp hconn_c (fun i => hℓ (ιComp c i)) hΔ hσ hτ hcov_c
  choose M_c K_c p_c P_c hp_nn_c hp_sum_c hdiam_c hsep_c using hcomp_sep
  let Ω := ∀ c : Γ.ConnectedComponent, Fin (M_c c)
  let eΩ : Fin (Fintype.card Ω) ≃ Ω := (Fintype.equivFin Ω).symm
  let Ktot := Σ c : Γ.ConnectedComponent, Fin (K_c c)
  let eK : Ktot ≃ Fin (Fintype.card Ktot) := Fintype.equivFin Ktot
  let pTot : Fin (Fintype.card Ω) → ℝ := fun ω =>
    ∏ c : Γ.ConnectedComponent, p_c c (eΩ ω c)
  let PTot : Fin (Fintype.card Ω) → Fin n → Fin (Fintype.card Ktot) := fun ω v =>
    let c := Γ.connectedComponentMk v
    let hv : v ∈ compV c := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
    eK ⟨c, P_c c (eΩ ω c) ((eComp c).symm ⟨v, hv⟩)⟩
  refine ⟨Fintype.card Ω, Fintype.card Ktot, pTot, PTot, ?_, ?_, ?_, ?_⟩
  · intro ω; exact Finset.prod_nonneg fun c _ => hp_nn_c c _
  · have hbij : ∑ ω : Fin (Fintype.card Ω), pTot ω =
        ∑ f : Ω, ∏ c : Γ.ConnectedComponent, p_c c (f c) :=
      Equiv.sum_comp eΩ (fun f : Ω => ∏ c : Γ.ConnectedComponent, p_c c (f c))
    rw [hbij, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun c _ => hp_sum_c c
  · intro ω u v hPeq
    have hpair := eK.injective hPeq
    have hc_eq : Γ.connectedComponentMk u = Γ.connectedComponentMk v := congrArg Sigma.fst hpair
    have hreach : Γ.Reachable u v := SimpleGraph.ConnectedComponent.exact hc_eq
    refine ⟨hreach, ?_⟩
    set c := Γ.connectedComponentMk u
    have hu : u ∈ compV c := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
    have hv : v ∈ compV c := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc_eq.symm⟩
    have hP_c_eq : P_c c (eΩ ω c) ((eComp c).symm ⟨u, hu⟩) =
        P_c c (eΩ ω c) ((eComp c).symm ⟨v, hv⟩) := by
      have hgen : ∀ (c' : Γ.ConnectedComponent) (hcc : c = c') (hv' : v ∈ compV c'),
          (⟨c, P_c c (eΩ ω c) ((eComp c).symm ⟨u, hu⟩)⟩ : Ktot) =
            ⟨c', P_c c' (eΩ ω c') ((eComp c').symm ⟨v, hv'⟩)⟩ →
          P_c c (eΩ ω c) ((eComp c).symm ⟨u, hu⟩) =
            P_c c (eΩ ω c) ((eComp c).symm ⟨v, hv⟩) := by
        rintro _ rfl _ h1
        exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      exact hgen (Γ.connectedComponentMk v) hc_eq
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩) hpair
    have hd := (hdiam_c c (eΩ ω c) ((eComp c).symm ⟨u, hu⟩) ((eComp c).symm ⟨v, hv⟩) hP_c_eq).2
    rw [hdist_eq c] at hd
    simpa [ιComp] using hd
  · intro u v hreach
    have hc_eq : Γ.connectedComponentMk u = Γ.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound hreach
    set c0 := Γ.connectedComponentMk u
    have hu : u ∈ compV c0 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
    have hv : v ∈ compV c0 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hc_eq.symm⟩
    set a := (eComp c0).symm ⟨u, hu⟩
    set b := (eComp c0).symm ⟨v, hv⟩
    have hcond : ∀ ω : Fin (Fintype.card Ω),
        PTot ω u ≠ PTot ω v ↔ P_c c0 (eΩ ω c0) a ≠ P_c c0 (eΩ ω c0) b := fun ω => by
      constructor
      · intro hne heq; apply hne
        dsimp only [PTot]; congr 1
        refine Sigma.ext hc_eq ?_
        have : ∀ (c' : Γ.ConnectedComponent) (hcc : c0 = c') (hv' : v ∈ compV c'),
            HEq (P_c c0 (eΩ ω c0) a) (P_c c' (eΩ ω c') ((eComp c').symm ⟨v, hv'⟩)) := by
          rintro _ rfl hv'; exact heq_of_eq heq
        exact this _ hc_eq _
      · intro hne heq; apply hne
        have hpair := eK.injective heq
        have hgen : ∀ (c' : Γ.ConnectedComponent) (hcc : c0 = c') (hv' : v ∈ compV c'),
            (⟨c0, P_c c0 (eΩ ω c0) a⟩ : Ktot) =
              ⟨c', P_c c' (eΩ ω c') ((eComp c').symm ⟨v, hv'⟩)⟩ →
            P_c c0 (eΩ ω c0) a = P_c c0 (eΩ ω c0) b := by
          rintro _ rfl _ h1
          exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        exact hgen (Γ.connectedComponentMk v) hc_eq
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩) hpair
    have hsum_eq : (∑ ω ∈ Finset.univ.filter (fun ω : Fin (Fintype.card Ω) => PTot ω u ≠ PTot ω v),
          pTot ω) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (M_c c0) => P_c c0 j a ≠ P_c c0 j b), p_c c0 j := by
      have h1 : (∑ ω ∈ Finset.univ.filter (fun ω : Fin (Fintype.card Ω) => PTot ω u ≠ PTot ω v),
            pTot ω) =
          ∑ ω : Fin (Fintype.card Ω),
            if P_c c0 (eΩ ω c0) a ≠ P_c c0 (eΩ ω c0) b then pTot ω else 0 := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun ω _ => by simp only [hcond ω]
      rw [h1, Equiv.sum_comp eΩ (fun f : Ω =>
        if P_c c0 (f c0) a ≠ P_c c0 (f c0) b then ∏ c, p_c c (f c) else 0)]
      let eSplit : Ω ≃ Fin (M_c c0) × (∀ c : {c : Γ.ConnectedComponent // c ≠ c0}, Fin (M_c c.1)) :=
        { toFun := fun f => (f c0, fun c => f c.1)
          invFun := fun q c => if h : c = c0 then h ▸ q.1 else q.2 ⟨c, h⟩
          left_inv := fun f => funext fun c => by
            by_cases h : c = c0
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨j, g⟩ => Prod.ext (by simp) (funext fun ⟨c, hc⟩ => by simp [hc]) }
      rw [← Equiv.sum_comp eSplit.symm]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ j : Fin (M_c c0),
          (∑ g : (∀ c : {c : Γ.ConnectedComponent // c ≠ c0}, Fin (M_c c.1)),
            if P_c c0 (eSplit.symm (j, g) c0) a ≠ P_c c0 (eSplit.symm (j, g) c0) b then
              ∏ c : Γ.ConnectedComponent, p_c c (eSplit.symm (j, g) c) else 0) =
          if P_c c0 j a ≠ P_c c0 j b then p_c c0 j else 0 := by
        intro j
        have hc0_app : ∀ g, eSplit.symm (j, g) c0 = j := fun g => by dsimp only [eSplit]; simp
        simp_rw [hc0_app]
        by_cases hne : P_c c0 j a ≠ P_c c0 j b
        · simp_rw [if_pos hne]
          have hprod : ∀ g : (∀ c : {c : Γ.ConnectedComponent // c ≠ c0}, Fin (M_c c.1)),
              (∏ c : Γ.ConnectedComponent, p_c c (eSplit.symm (j, g) c)) =
                p_c c0 j * ∏ c : {c : Γ.ConnectedComponent // c ≠ c0}, p_c c.1 (g c) := fun g => by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c0), hc0_app g]
            congr 1
            refine Finset.prod_bij (fun c hc => ⟨c, (Finset.mem_erase.mp hc).1⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun ⟨c, hc⟩ _ => ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩, rfl⟩)
              (fun c hc => by
                have hne' : c ≠ c0 := (Finset.mem_erase.mp hc).1
                congr 1
                dsimp only [eSplit]
                exact dif_neg hne')
          simp_rw [hprod, ← Finset.mul_sum, ← Fintype.prod_sum]
          have hones : (∏ c : {c : Γ.ConnectedComponent // c ≠ c0},
              ∑ x : Fin (M_c c.1), p_c c.1 x) = 1 :=
            Finset.prod_eq_one fun c _ => hp_sum_c c.1
          rw [hones, mul_one]
        · simp_rw [if_neg hne]; simp
      simp_rw [hterm, ← Finset.sum_filter]
    rw [hsum_eq]
    have hreach_c : (Γc c0).Reachable a b := by
      obtain ⟨p⟩ := hreach
      have hp' : Γ.Walk (ιComp c0 a) (ιComp c0 b) := by simpa [ιComp, a, b] using p
      obtain ⟨q, _⟩ := hwalk_lift c0 hp'
      exact ⟨q⟩
    have hle := hsep_c c0 a b hreach_c
    rw [hdist_eq c0 a b] at hle
    simpa [ιComp, a, b] using hle

/-- **Region-Intersection Graphs Exclude `K_h^{(1)}` as an Induced Minor**:
every region-intersection graph `Γ` over a `K_h`-minor-free host graph `H_host` is
`K_h^{(1)}`-induced-minor-free (`IsKSubdivInducedMinorFree h Γ`). -/
theorem regionIntersection_isKSubdivInducedMinorFree {n N h : ℕ}
    {H_host : SimpleGraph (Fin N)} {Γ : SimpleGraph (Fin n)}
    (hfree : IsKhMinorFree H_host h)
    (hreg : IsRegionIntersectionGraph H_host Γ) :
    IsKSubdivInducedMinorFree h Γ := by
  classical
  intro hminor
  apply hfree
  obtain ⟨R, hR_ne, hR_conn, hR_adj⟩ := hreg
  obtain ⟨parts, hparts_ne, hparts_disj, hparts_conn, hparts_adj⟩ := hminor
  -- Helper: union of `R v` over a nonempty connected `S ⊆ Fin n` in `Γ` is connected in `H_host`.
  have hunion_conn : ∀ S : Finset (Fin n), S.Nonempty →
      (Γ.induce (S : Set (Fin n))).Connected →
      (H_host.induce (⋃ v ∈ (S : Set (Fin n)), (R v : Set (Fin N)))).Connected := by
    intro S hSne hSconn
    let U : Set (Fin N) := ⋃ v ∈ (S : Set (Fin n)), (R v : Set (Fin N))
    obtain ⟨v0, hv0⟩ := hSne
    obtain ⟨x0, hx0⟩ := hR_ne v0
    haveI : Nonempty U := ⟨⟨x0, Set.mem_biUnion hv0 hx0⟩⟩
    apply SimpleGraph.Connected.mk
    intro a b
    obtain ⟨va, hva, hxa⟩ := Set.mem_iUnion₂.mp a.2
    obtain ⟨vb, hvb, hxb⟩ := Set.mem_iUnion₂.mp b.2
    have hR_reach : ∀ (v : Fin n) (hv : v ∈ S) {x y : Fin N} (hx : x ∈ R v) (hy : y ∈ R v),
        (H_host.induce U).Reachable ⟨x, Set.mem_biUnion hv hx⟩ ⟨y, Set.mem_biUnion hv hy⟩ := by
      intro v hv x y hx hy
      obtain ⟨p⟩ := (hR_conn v) ⟨x, hx⟩ ⟨y, hy⟩
      let fHom : (H_host.induce (R v : Set (Fin N))) →g (H_host.induce U) :=
        ⟨fun z => ⟨z.1, Set.mem_biUnion hv z.2⟩, fun h => h⟩
      exact ⟨p.map fHom⟩
    obtain ⟨pS⟩ := hSconn ⟨va, hva⟩ ⟨vb, hvb⟩
    have hstep_reach : ∀ {u w : {v : Fin n // v ∈ S}} (p : (Γ.induce (S : Set (Fin n))).Walk u w)
        {x y : Fin N} (hx : x ∈ R u.1) (hy : y ∈ R w.1),
        (H_host.induce U).Reachable ⟨x, Set.mem_biUnion u.2 hx⟩ ⟨y, Set.mem_biUnion w.2 hy⟩ := by
      intro u w p
      induction p with
      | @nil u0 => intro x y hx hy; exact hR_reach u0.1 u0.2 hx hy
      | @cons u1 u2 u3 h12 tail ih =>
        intro x y hx hy
        have h12' : Γ.Adj u1.1 u2.1 := h12
        obtain ⟨_, z, hz⟩ := (hR_adj u1.1 u2.1).mp h12'
        have hz1' : z ∈ R u1.1 := (Finset.mem_inter.mp hz).1
        have hz2' : z ∈ R u2.1 := (Finset.mem_inter.mp hz).2
        exact (hR_reach u1.1 u1.2 hx hz1').trans (ih hz2' hy)
    exact hstep_reach pS hxa hxb
  -- Helper: non-adjacent branch sets in `Γ` have disjoint region unions in `H_host`.
  have hno_adj_disj : ∀ (S₁ S₂ : Finset (Fin n)),
      Disjoint S₁ S₂ → (∀ u ∈ S₁, ∀ v ∈ S₂, ¬ Γ.Adj u v) →
      Disjoint (⋃ v ∈ (S₁ : Set (Fin n)), (R v : Set (Fin N)))
        (⋃ v ∈ (S₂ : Set (Fin n)), (R v : Set (Fin N))) := by
    intro S₁ S₂ hdisj hno
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp hx1
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx2
    have hne : u ≠ v := fun heq => Finset.disjoint_left.mp hdisj hu (heq ▸ hv)
    exact hno u hu v hv ((hR_adj u v).mpr ⟨hne, x, Finset.mem_inter.mpr ⟨hxu, hxv⟩⟩)
  -- Vertex branch unions `B_i` and edge branch unions `W_{ij}` (`i < j`).
  let bIdx (i : Fin h) : Fin (subdiv1Card h) := subdiv1Equiv h (Sum.inl i)
  let B (i : Fin h) : Set (Fin N) :=
    ⋃ v ∈ (parts (bIdx i) : Set (Fin n)), (R v : Set (Fin N))
  have hB_ne : ∀ i : Fin h, (B i).Nonempty := fun i => by
    obtain ⟨v, hv⟩ := hparts_ne (bIdx i); obtain ⟨x, hx⟩ := hR_ne v
    exact ⟨x, Set.mem_biUnion hv hx⟩
  have hB_conn : ∀ i : Fin h, (H_host.induce (B i)).Connected := fun i =>
    hunion_conn (parts (bIdx i)) (hparts_ne (bIdx i)) (hparts_conn (bIdx i))
  have hB_disj : ∀ i j : Fin h, i ≠ j → Disjoint (B i) (B j) := fun i j hij => by
    apply hno_adj_disj (parts (bIdx i)) (parts (bIdx j))
    · exact hparts_disj (bIdx i) (bIdx j)
        (fun heq => hij (Sum.inl.inj ((subdiv1Equiv h).injective heq)))
    · intro u hu v hv hadj
      have hadj_s : (subdiv1Clique h).Adj (bIdx i) (bIdx j) :=
        (hparts_adj (bIdx i) (bIdx j)
          (fun heq => hij (Sum.inl.inj ((subdiv1Equiv h).injective heq)))).mpr ⟨u, hu, v, hv, hadj⟩
      change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm (bIdx i))
        ((subdiv1Equiv h).symm (bIdx j)) at hadj_s
      simp [bIdx, subdiv1CliqueRaw] at hadj_s
  let eIdx (i j : Fin h) (hlt : i < j) : Fin (subdiv1Card h) :=
    subdiv1Equiv h (Sum.inr ⟨(i, j), hlt⟩)
  let W (i j : Fin h) (hlt : i < j) : Set (Fin N) :=
    ⋃ v ∈ (parts (eIdx i j hlt) : Set (Fin n)), (R v : Set (Fin N))
  have hW_conn : ∀ (i j : Fin h) (hlt : i < j), (H_host.induce (W i j hlt)).Connected :=
    fun i j hlt => hunion_conn _ (hparts_ne _) (hparts_conn _)
  have hW_meets_i : ∀ (i j : Fin h) (hlt : i < j), (W i j hlt ∩ B i).Nonempty := fun i j hlt => by
    have hadj_s : (subdiv1Clique h).Adj (eIdx i j hlt) (bIdx i) := by
      change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm (eIdx i j hlt))
        ((subdiv1Equiv h).symm (bIdx i))
      simp [eIdx, bIdx, subdiv1CliqueRaw]
    have hne : eIdx i j hlt ≠ bIdx i := fun heq => by
      have h0 := (subdiv1Equiv h).injective heq; cases h0
    obtain ⟨u, hu, v, hv, hadj⟩ := (hparts_adj _ _ hne).mp hadj_s
    obtain ⟨_, x, hx⟩ := (hR_adj u v).mp hadj
    exact ⟨x, Set.mem_biUnion hu (Finset.mem_inter.mp hx).1,
      Set.mem_biUnion hv (Finset.mem_inter.mp hx).2⟩
  have hW_meets_j : ∀ (i j : Fin h) (hlt : i < j), (W i j hlt ∩ B j).Nonempty := fun i j hlt => by
    have hadj_s : (subdiv1Clique h).Adj (eIdx i j hlt) (bIdx j) := by
      change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm (eIdx i j hlt))
        ((subdiv1Equiv h).symm (bIdx j))
      simp [eIdx, bIdx, subdiv1CliqueRaw]
    have hne : eIdx i j hlt ≠ bIdx j := fun heq => by
      have h0 := (subdiv1Equiv h).injective heq; cases h0
    obtain ⟨u, hu, v, hv, hadj⟩ := (hparts_adj _ _ hne).mp hadj_s
    obtain ⟨_, x, hx⟩ := (hR_adj u v).mp hadj
    exact ⟨x, Set.mem_biUnion hu (Finset.mem_inter.mp hx).1,
      Set.mem_biUnion hv (Finset.mem_inter.mp hx).2⟩
  have hW_disj_B : ∀ (i j k : Fin h) (hlt : i < j), k ≠ i → k ≠ j → Disjoint (W i j hlt) (B k) := by
    intro i j k hlt hki hkj
    have hne : eIdx i j hlt ≠ bIdx k := fun heq => by
      have h0 := (subdiv1Equiv h).injective heq; cases h0
    apply hno_adj_disj _ _ (hparts_disj _ _ hne)
    intro u hu v hv hadj
    have hadj_s : (subdiv1Clique h).Adj (eIdx i j hlt) (bIdx k) :=
      (hparts_adj _ _ hne).mpr ⟨u, hu, v, hv, hadj⟩
    change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm (eIdx i j hlt))
      ((subdiv1Equiv h).symm (bIdx k)) at hadj_s
    simp only [eIdx, bIdx, Equiv.symm_apply_apply, subdiv1CliqueRaw] at hadj_s
    rcases hadj_s with rfl | rfl
    · exact hki rfl
    · exact hkj rfl
  have hW_disj_W : ∀ (i₁ j₁ i₂ j₂ : Fin h) (h1 : i₁ < j₁) (h2 : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) → Disjoint (W i₁ j₁ h1) (W i₂ j₂ h2) := by
    intro i₁ j₁ i₂ j₂ h1 h2 hne_pair
    have hne : eIdx i₁ j₁ h1 ≠ eIdx i₂ j₂ h2 := fun heq => by
      have h0 := Sum.inr.inj ((subdiv1Equiv h).injective heq)
      exact hne_pair (congrArg Subtype.val h0)
    apply hno_adj_disj _ _ (hparts_disj _ _ hne)
    intro u hu v hv hadj
    have hadj_s : (subdiv1Clique h).Adj (eIdx i₁ j₁ h1) (eIdx i₂ j₂ h2) :=
      (hparts_adj _ _ hne).mpr ⟨u, hu, v, hv, hadj⟩
    change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm (eIdx i₁ j₁ h1))
      ((subdiv1Equiv h).symm (eIdx i₂ j₂ h2)) at hadj_s
    simp [eIdx, subdiv1CliqueRaw] at hadj_s
  -- For each `i < j`, pick a path inside `W i j hlt` from `B i` to `B j` and absorb the prefix
  -- before the first hit of `B j` into branch `i`!
  have hpath_ij : ∀ (i j : Fin h) (hlt : i < j),
      ∃ (P : Set (Fin N)),
        P ⊆ W i j hlt ∧ Disjoint P (B j) ∧
        (P ∩ B i).Nonempty ∧
        (H_host.induce P).Connected ∧
        ∃ x ∈ P, ∃ y ∈ B j, H_host.Adj x y := by
    intro i j hlt
    obtain ⟨x_start, hx_W, hx_Bi⟩ := hW_meets_i i j hlt
    obtain ⟨y_end, hy_W, hy_Bj⟩ := hW_meets_j i j hlt
    obtain ⟨p0⟩ := hW_conn i j hlt ⟨x_start, hx_W⟩ ⟨y_end, hy_W⟩
    -- Take the minimal prefix hitting `B j`: induct on `p0` to find the first vertex in `B j`.
    have hfind : ∀ {a b : {x : Fin N // x ∈ W i j hlt}}
        (p : (H_host.induce (W i j hlt)).Walk a b),
        a.1 ∉ B j → b.1 ∈ B j →
        ∃ (c d : {x : Fin N // x ∈ W i j hlt})
          (q : (H_host.induce (W i j hlt)).Walk a c),
          (∀ z ∈ q.support, z.1 ∉ B j) ∧ (H_host.induce (W i j hlt)).Adj c d ∧ d.1 ∈ B j := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact absurd hb ha
      | @cons u v w huv tail ih =>
        intro hu hw
        by_cases hv : v.1 ∈ B j
        · exact ⟨u, v, SimpleGraph.Walk.nil, fun z hz => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rwa [hz], huv, hv⟩
        · obtain ⟨c, d, q, hq, hcd, hd⟩ := ih hv hw
          exact ⟨c, d, SimpleGraph.Walk.cons huv q, fun z hz => by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hu
            · exact hq z hz', hcd, hd⟩
    have hx_not_Bj : x_start ∉ B j :=
      Set.disjoint_left.mp (hB_disj i j (ne_of_lt hlt)) hx_Bi
    obtain ⟨c, d, q, hq_out, hcd, hd_Bj⟩ := hfind p0 hx_not_Bj hy_Bj
    let P : Set (Fin N) := {x : Fin N | ∃ z ∈ q.support, z.1 = x}
    refine ⟨P, ?_, ?_, ?_, ?_, c.1, ⟨c, q.end_mem_support, rfl⟩, d.1, hd_Bj, hcd⟩
    · rintro x ⟨z, _, rfl⟩; exact z.2
    · rw [Set.disjoint_left]; rintro x ⟨z, hz, rfl⟩ hxB; exact hq_out z hz hxB
    · exact ⟨x_start, ⟨⟨x_start, hx_W⟩, q.start_mem_support, rfl⟩, hx_Bi⟩
    · -- Support of `q` is connected in `H_host.induce P`.
      haveI : Nonempty P := ⟨⟨x_start, ⟨⟨x_start, hx_W⟩, q.start_mem_support, rfl⟩⟩⟩
      apply SimpleGraph.Connected.mk
      intro u v
      obtain ⟨zu, hzu, hzu_eq⟩ := u.2
      obtain ⟨zv, hzv, hzv_eq⟩ := v.2
      have hreach_start : ∀ (z : {x : Fin N // x ∈ W i j hlt}) (hz : z ∈ q.support),
          (H_host.induce P).Reachable ⟨x_start, ⟨⟨x_start, hx_W⟩, q.start_mem_support, rfl⟩⟩
            ⟨z.1, ⟨z, hz, rfl⟩⟩ := by
        have hrec : ∀ {a b : {x : Fin N // x ∈ W i j hlt}}
            (r : (H_host.induce (W i j hlt)).Walk a b)
            (hsub : ∀ z ∈ r.support, z.1 ∈ P),
            ∀ z (hz : z ∈ r.support), (H_host.induce P).Reachable ⟨a.1, hsub a r.start_mem_support⟩
              ⟨z.1, hsub z hz⟩ := by
          intro a b r
          induction r with
          | nil =>
            intro hsub z hz
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            subst hz; exact SimpleGraph.Reachable.refl _
          | @cons u1 u2 u3 h12 tail ih =>
            intro hsub z hz
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact SimpleGraph.Reachable.refl _
            · have hsub' : ∀ w ∈ tail.support, w.1 ∈ P := fun w hw =>
                hsub w (by simp [hw])
              have hadjP : (H_host.induce P).Adj ⟨u1.1, hsub u1 (by simp)⟩
                  ⟨u2.1, hsub' u2 tail.start_mem_support⟩ := h12
              exact hadjP.reachable.trans (ih hsub' z hz')
        exact hrec q (fun z hz => ⟨z, hz, rfl⟩)
      have hu' : u = ⟨zu.1, ⟨zu, hzu, rfl⟩⟩ := Subtype.ext hzu_eq.symm
      have hv' : v = ⟨zv.1, ⟨zv, hzv, rfl⟩⟩ := Subtype.ext hzv_eq.symm
      rw [hu', hv']
      exact (hreach_start zu hzu).symm.trans (hreach_start zv hzv)
  choose P_ij hP_sub hP_disj_j hP_meets_i hP_conn hP_adj using hpath_ij
  -- Assemble the `K_h` minor branch sets `U i := B i ∪ ⋃ (j : Fin h) (hlt : i < j), P_ij i j hlt`.
  let U (i : Fin h) : Set (Fin N) :=
    B i ∪ ⋃ (j : Fin h) (hlt : i < j), P_ij i j hlt
  refine ⟨U, ?_, ?_, ?_⟩
  · -- Pairwise disjointness of `U i` and `U j` (`i ≠ j`).
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases hxi with hxBi | hxPi <;> rcases hxj with hxBj | hxPj
    · exact Set.disjoint_left.mp (hB_disj i j hij) hxBi hxBj
    · obtain ⟨j', hlt', hxP⟩ := Set.mem_iUnion₂.mp hxPj
      by_cases h1 : i = j'
      · subst h1; exact Set.disjoint_left.mp (hP_disj_j j i hlt') hxP hxBi
      · exact Set.disjoint_left.mp (hW_disj_B j j' i hlt' hij h1) (hP_sub j j' hlt' hxP) hxBi
    · obtain ⟨i', hlt', hxP⟩ := Set.mem_iUnion₂.mp hxPi
      by_cases h1 : j = i'
      · subst h1; exact Set.disjoint_left.mp (hP_disj_j i j hlt') hxP hxBj
      · exact Set.disjoint_left.mp (hW_disj_B i i' j hlt' hij.symm h1) (hP_sub i i' hlt' hxP) hxBj
    · obtain ⟨i', hlt1, hxP1⟩ := Set.mem_iUnion₂.mp hxPi
      obtain ⟨j', hlt2, hxP2⟩ := Set.mem_iUnion₂.mp hxPj
      have hne_pair : (i, i') ≠ (j, j') := fun h => hij (congrArg Prod.fst h)
      exact Set.disjoint_left.mp (hW_disj_W i i' j j' hlt1 hlt2 hne_pair)
        (hP_sub i i' hlt1 hxP1) (hP_sub j j' hlt2 hxP2)
  · -- Each `U i` is connected: `B i` is connected and each `P_ij` is connected and meets `B i`.
    intro i
    obtain ⟨x0, hx0⟩ := hB_ne i
    haveI : Nonempty (U i) := ⟨⟨x0, Or.inl hx0⟩⟩
    apply SimpleGraph.Connected.mk
    intro a b
    have hreach_x0 : ∀ a : U i, (H_host.induce (U i)).Reachable ⟨x0, Or.inl hx0⟩ a := by
      let fB : (H_host.induce (B i)) →g (H_host.induce (U i)) :=
        ⟨fun z => ⟨z.1, Or.inl z.2⟩, fun h => h⟩
      intro a
      rcases a.2 with haB | haP
      · obtain ⟨p⟩ := hB_conn i ⟨x0, hx0⟩ ⟨a.1, haB⟩
        exact ⟨p.map fB⟩
      · obtain ⟨j, hlt, haPij⟩ := Set.mem_iUnion₂.mp haP
        obtain ⟨z, hzP, hzB⟩ := hP_meets_i i j hlt
        obtain ⟨p1⟩ := hB_conn i ⟨x0, hx0⟩ ⟨z, hzB⟩
        obtain ⟨p2⟩ := hP_conn i j hlt ⟨z, hzP⟩ ⟨a.1, haPij⟩
        let fP : (H_host.induce (P_ij i j hlt)) →g (H_host.induce (U i)) :=
          ⟨fun w => ⟨w.1, Or.inr (Set.mem_iUnion₂.mpr ⟨j, hlt, w.2⟩)⟩, fun h => h⟩
        exact ⟨(p1.map fB).append (p2.map fP)⟩
    exact (hreach_x0 a).symm.trans (hreach_x0 b)
  · -- Pairwise adjacency between `U i` and `U j` (`i ≠ j`).
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨x, hxP, y, hyB, hadj⟩ := hP_adj i j hlt
      exact ⟨x, Or.inr (Set.mem_iUnion₂.mpr ⟨j, hlt, hxP⟩), y, Or.inl hyB, hadj⟩
    · obtain ⟨x, hxP, y, hyB, hadj⟩ := hP_adj j i hgt
      exact ⟨y, Or.inl hyB, x, Or.inr (Set.mem_iUnion₂.mpr ⟨i, hgt, hxP⟩), hadj.symm⟩

/-- Every `K_h^{(1)}`-induced-minor-free graph (`2 ≤ h`) satisfies
`γ_{5/3}(G, π, c) ≤ 80000 · (1536 log(4 h²))² · (2 h²) · C` for any degree-bounded cost `c`. -/
theorem kSubdivInducedMinorFree_gamma_balanced_le {n m h : ℕ} (hh : 2 ≤ h)
    {Γ : SimpleGraph (Fin n)} {G : DSDigraph n m}
    (hbi : IsBidirectedOf G Γ)
    (hsub : IsKSubdivInducedMinorFree h Γ)
    (π : ProbMeasure n) (hpi : ∀ v : Fin n, π v ≤ 1 / 4)
    {c : Fin n → ℝ} (hc : ∀ v, 0 < c v)
    {C : ℝ} (hC : 0 < C) (hdegC : ∀ v : Fin n, (deg Γ v : ℝ) * c v ≤ C) :
    gammaKappa G π (vertexCostCapacities G c hc) (5 / 3) ≤
      80000 * (1536 * Real.log (4 * (h : ℝ) ^ 2)) ^ 2 * (2 * (h : ℝ) ^ 2) * C := by
  classical
  have hgam := inducedMinorFree_gamma_balanced_le hbi hsub π hpi hc hC hdegC
  have hcard_pairs : 2 * Fintype.card {q : Fin h × Fin h // q.1 < q.2} = h * (h - 1) := by
    let Slt : Finset (Fin h × Fin h) := Finset.univ.filter fun p => p.1 < p.2
    let Sgt : Finset (Fin h × Fin h) := Finset.univ.filter fun p => p.2 < p.1
    let Sne : Finset (Fin h × Fin h) := Finset.univ.filter fun p => p.1 ≠ p.2
    let Sdiag : Finset (Fin h × Fin h) := Finset.univ.filter fun p => p.1 = p.2
    have hlt_eq : Fintype.card {q : Fin h × Fin h // q.1 < q.2} = Slt.card :=
      Fintype.card_subtype _
    have hswap : Slt.card = Sgt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun p1 _ p2 _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
        (fun p hp => ⟨(p.2, p.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    have hdisj_lg : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun p h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion_ne : Slt ∪ Sgt = Sne := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Slt, Sgt, Sne]
      exact (ne_iff_lt_or_gt).symm
    have hdisj_nd : Disjoint Sne Sdiag := Finset.disjoint_left.mpr fun p h1 h2 =>
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion_all : Sne ∪ Sdiag = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sne, Sdiag,
        iff_true]
      exact ne_or_eq p.1 p.2
    have hdiag_card : Sdiag.card = h := by
      trans (Finset.univ : Finset (Fin h)).card
      · refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun p1 h1 p2 h2 heq => Prod.ext heq (by
            rw [← (Finset.mem_filter.mp h1).2, ← (Finset.mem_filter.mp h2).2, heq]))
          (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      · simp
    have hne_add : Sne.card + Sdiag.card = h * h := by
      rw [← Finset.card_union_of_disjoint hdisj_nd, hunion_all, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
    have hmul_sub : h * (h - 1) + h = h * h := by
      cases h with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    have hlt_add : Slt.card + Sgt.card = Sne.card := by
      rw [← Finset.card_union_of_disjoint hdisj_lg, hunion_ne]
    omega
  have hsubdiv_card : subdiv1Card h = h + Fintype.card {q : Fin h × Fin h // q.1 < q.2} := by
    unfold subdiv1Card; rw [Fintype.card_sum, Fintype.card_fin]
  have hmul_sub : h + h * (h - 1) = h * h := by
    cases h with
    | zero => omega
    | succ k => simp [Nat.mul_succ]; ring
  have hcard_v : subdiv1Card h ≤ h ^ 2 := by
    rw [sq]; omega
  have hcard_e : (subdiv1Clique h).edgeFinset.card ≤ h ^ 2 := by
    -- Every edge of `subdiv1Clique h` connects an `inl` vertex to one of the `h(h-1)/2` `inr`
    -- vertices, with exactly 2 edges per `inr` vertex, so `|E| ≤ h(h-1) ≤ h²`.
    have hsub_e : (subdiv1Clique h).edgeFinset ⊆
        (Finset.univ.filter fun p : Fin h × {q : Fin h × Fin h // q.1 < q.2} =>
          p.1 = p.2.1.1 ∨ p.1 = p.2.1.2).image
          (fun p => s(subdiv1Equiv h (Sum.inl p.1), subdiv1Equiv h (Sum.inr p.2))) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : (subdiv1Clique h).Adj u v := (SimpleGraph.mem_edgeFinset).mp he
        change (subdiv1CliqueRaw h).Adj ((subdiv1Equiv h).symm u)
          ((subdiv1Equiv h).symm v) at hadj
        rcases h1 : (subdiv1Equiv h).symm u with i | q <;>
          rcases h2 : (subdiv1Equiv h).symm v with j | r
        · simp [h1, h2, subdiv1CliqueRaw] at hadj
        · simp only [h1, h2, subdiv1CliqueRaw] at hadj
          refine Finset.mem_image.mpr ⟨(i, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
          have hu : subdiv1Equiv h (Sum.inl i) = u := by rw [← h1, Equiv.apply_symm_apply]
          have hv : subdiv1Equiv h (Sum.inr r) = v := by rw [← h2, Equiv.apply_symm_apply]
          rw [hu, hv]
        · simp only [h1, h2, subdiv1CliqueRaw] at hadj
          refine Finset.mem_image.mpr ⟨(j, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
          have hu : subdiv1Equiv h (Sum.inr q) = u := by rw [← h1, Equiv.apply_symm_apply]
          have hv : subdiv1Equiv h (Sum.inl j) = v := by rw [← h2, Equiv.apply_symm_apply]
          rw [hu, hv, Sym2.eq_swap]
        · simp [h1, h2, subdiv1CliqueRaw] at hadj
    have hcard_filt : (Finset.univ.filter fun p : Fin h × {q : Fin h × Fin h // q.1 < q.2} =>
          p.1 = p.2.1.1 ∨ p.1 = p.2.1.2).card ≤
        2 * Fintype.card {q : Fin h × Fin h // q.1 < q.2} := by
      let S_q : Finset {q : Fin h × Fin h // q.1 < q.2} := Finset.univ
      have hfib : (Finset.univ.filter fun p : Fin h × {q : Fin h × Fin h // q.1 < q.2} =>
            p.1 = p.2.1.1 ∨ p.1 = p.2.1.2).card ≤
          ∑ q ∈ S_q, (2 : ℕ) := by
        have hfilt_eq : (Finset.univ.filter fun p : Fin h × {q : Fin h × Fin h // q.1 < q.2} =>
            p.1 = p.2.1.1 ∨ p.1 = p.2.1.2).filter (fun p => p.2 ∈ S_q) =
            Finset.univ.filter (fun p : Fin h × {q : Fin h × Fin h // q.1 < q.2} =>
              p.1 = p.2.1.1 ∨ p.1 = p.2.1.2) := by ext p; simp [S_q]
        rw [← hfilt_eq, ← Finset.sum_card_fiberwise_eq_card_filter
          (s := Finset.univ.filter fun p : Fin h × {q : Fin h × Fin h // q.1 < q.2} =>
            p.1 = p.2.1.1 ∨ p.1 = p.2.1.2)
          (t := S_q) (g := Prod.snd)]
        apply Finset.sum_le_sum; intro q _
        have hsub2 : (Finset.univ.filter fun p : Fin h × {q : Fin h × Fin h // q.1 < q.2} =>
              (p.1 = p.2.1.1 ∨ p.1 = p.2.1.2) ∧ p.2 = q) ⊆ {(q.1.1, q), (q.1.2, q)} := by
          intro p hp
          obtain ⟨hor, hq2⟩ := (Finset.mem_filter.mp hp).2
          subst hq2
          rcases hor with h1 | h2
          · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1 rfl))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext h2 rfl)))
        have hfilt2 : (Finset.univ.filter fun p : Fin h × {q : Fin h × Fin h // q.1 < q.2} =>
              p.1 = p.2.1.1 ∨ p.1 = p.2.1.2).filter (fun p => p.2 = q) =
            Finset.univ.filter (fun p : Fin h × {q : Fin h × Fin h // q.1 < q.2} =>
              (p.1 = p.2.1.1 ∨ p.1 = p.2.1.2) ∧ p.2 = q) := by ext p; simp
        rw [hfilt2]
        have hcard2 : ({(q.1.1, q), (q.1.2, q)} :
            Finset (Fin h × {q : Fin h × Fin h // q.1 < q.2})).card ≤ 2 := Finset.card_le_two
        exact (Finset.card_le_card hsub2).trans hcard2
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm] at hfib
      exact hfib
    calc (subdiv1Clique h).edgeFinset.card
        ≤ ((Finset.univ.filter fun p : Fin h × {q : Fin h × Fin h // q.1 < q.2} =>
              p.1 = p.2.1.1 ∨ p.1 = p.2.1.2).image _).card := Finset.card_le_card hsub_e
      _ ≤ _ := Finset.card_image_le
      _ ≤ 2 * Fintype.card {q : Fin h × Fin h // q.1 < q.2} := hcard_filt
      _ = h * (h - 1) := hcard_pairs
      _ ≤ h ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left h (Nat.sub_le h 1)
  have hh2 : (4 : ℝ) ≤ (h : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    nlinarith
  have hmax_le : max (subdiv1Card h : ℝ) (max ((subdiv1Clique h).edgeFinset.card : ℝ) 2) ≤
      (h : ℝ) ^ 2 := by
    refine max_le (by exact_mod_cast hcard_v) (max_le (by exact_mod_cast hcard_e) (by linarith))
  have hsum_le : (subdiv1Card h : ℝ) + ((subdiv1Clique h).edgeFinset.card : ℝ) + 1 ≤
      2 * (h : ℝ) ^ 2 := by
    have hmul2 : 2 ≤ h * (h - 1) := by
      have : 1 ≤ h - 1 := by omega
      exact Nat.mul_le_mul hh this
    have h1 : subdiv1Card h + (subdiv1Clique h).edgeFinset.card + 1 ≤ 2 * h ^ 2 := by
      rw [sq] at hcard_e ⊢; omega
    exact_mod_cast h1
  have hmax_ge2 : (2 : ℝ) ≤ max (subdiv1Card h : ℝ)
      (max ((subdiv1Clique h).edgeFinset.card : ℝ) 2) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hlog_le : Real.log (4 * max (subdiv1Card h : ℝ)
        (max ((subdiv1Clique h).edgeFinset.card : ℝ) 2)) ≤ Real.log (4 * (h : ℝ) ^ 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log (4 * max (subdiv1Card h : ℝ)
      (max ((subdiv1Clique h).edgeFinset.card : ℝ) 2)) :=
    Real.log_nonneg (by linarith)
  have hsq_le : (1536 * Real.log (4 * max (subdiv1Card h : ℝ)
        (max ((subdiv1Clique h).edgeFinset.card : ℝ) 2))) ^ 2 ≤
      (1536 * Real.log (4 * (h : ℝ) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) 2
  refine hgam.trans ?_
  have hsum_nn : (0 : ℝ) ≤ (subdiv1Card h : ℝ) + ((subdiv1Clique h).edgeFinset.card : ℝ) + 1 := by
    have h1 : (0 : ℝ) ≤ (subdiv1Card h : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((subdiv1Clique h).edgeFinset.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hsq2_nn : (0 : ℝ) ≤ (1536 * Real.log (4 * (h : ℝ) ^ 2)) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul hsq_le hsum_le hsum_nn hsq2_nn
  have hmul2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 80000)) (le_of_lt hC)
  linarith

/-- **Unconditional `γ_{5/3}` Bound for `K_h`-Minor-Free Region-Intersection Graphs**:
combines `regionIntersection_isKSubdivInducedMinorFree` with
`kSubdivInducedMinorFree_gamma_balanced_le`, giving `γ_{5/3}(G, π, c) ≤ O(h² · log²(4 h²) · C)`. -/
theorem regionIntersection_gamma_balanced_le {n m N h : ℕ} (hh : 2 ≤ h)
    {H_host : SimpleGraph (Fin N)} {Γ : SimpleGraph (Fin n)} {G : DSDigraph n m}
    (hbi : IsBidirectedOf G Γ)
    (hfree : IsKhMinorFree H_host h)
    (hreg : IsRegionIntersectionGraph H_host Γ)
    (π : ProbMeasure n) (hpi : ∀ v : Fin n, π v ≤ 1 / 4)
    {c : Fin n → ℝ} (hc : ∀ v, 0 < c v)
    {C : ℝ} (hC : 0 < C) (hdegC : ∀ v : Fin n, (deg Γ v : ℝ) * c v ≤ C) :
    gammaKappa G π (vertexCostCapacities G c hc) (5 / 3) ≤
      80000 * (1536 * Real.log (4 * (h : ℝ) ^ 2)) ^ 2 * (2 * (h : ℝ) ^ 2) * C :=
  kSubdivInducedMinorFree_gamma_balanced_le hh hbi
    (regionIntersection_isKSubdivInducedMinorFree hfree hreg) π hpi hc hC hdegC

/-- **Pure-Math Dual-Certificate to Exact Rational Vertex Lengths Bridge**:
given a `DualCertOut` potential `out` accepting `(d, D_ell, wNum, deltaNum, deltaDen)` where
`wNum e / D_ell = sqDist f (tail e) (head e)` on a bidirected graph `Γ` with finite positive
vertex capacities `cV` and infinite arc capacities (`cENum = 0`), the integer vertex lengths
`ellNum v := Nat.sqrt (2 * yNum v * D_y * (M_sq * M_sq)) + 1` (with `ellDen := M_sq * D_y`,
where `yNum w := max_{e : head e = w} max 0 (wNum e * D_phi + D_ell * (phiPos w + phiNeg u) -
D_ell * (phiNeg w + phiPos u))`) satisfy:
1. Exact edge-Lipschitzness: `√(sqDist f (tail e) (head e)) ≤ (ℓ (tail e) + ℓ (head e)) / 2`,
2. Exact dual sum bound:
   `∑ v, ℓ v ≤ √(2 * (2 * embedCost G c f + δ)) * √(∑ v, 1 / cV v) + n / (M_sq * D_y)`. -/
theorem dualCert_to_vertexLengths_spec {n m k : ℕ} {d : DirectedCutData} (hd : d.Valid)
    (_hn : d.n = n) (_hm : d.m = m)
    {Γ : SimpleGraph (Fin d.n)} (hbi : IsBidirectedOf d.toDigraph Γ)
    (hcV_pos : ∀ v : Fin d.n, 0 < d.cVNum v) (hcE_zero : ∀ e : Fin d.m, d.cENum e = 0)
    (f : Fin d.n → Fin k → ℝ)
    (D_ell : ℕ) (hD_ell : 1 ≤ D_ell) (wNum : Fin d.m → ℕ)
    (hw_eq : ∀ e : Fin d.m, (wNum e : ℝ) / (D_ell : ℝ) = sqDist f (d.tail e) (d.head e))
    (deltaNum deltaDen : ℕ) (hdN : 1 ≤ deltaNum) (hdD : 1 ≤ deltaDen)
    (out : DualCertOut)
    (hacc : DualCertData.Accepts (I := ⟨d, D_ell, wNum, deltaNum, deltaDen⟩)
      ⟨hd, hD_ell, hdN, hdD⟩ out)
    (M_sq : ℕ) (hM_sq : 1 ≤ M_sq) :
    let D_phi := out.1.2
    let D_y := D_ell * D_phi
    let gap (e : Fin d.m) : ℕ :=
      (wNum e * D_phi + D_ell * (out.2.1.getD (d.head e).val 0 + out.2.2.getD (d.tail e).val 0)) -
      (D_ell * (out.2.2.getD (d.head e).val 0 + out.2.1.getD (d.tail e).val 0))
    let yNum (v : Fin d.n) : ℕ :=
      (Finset.univ.filter fun e : Fin d.m => d.head e = v).sup gap
    let ellDen := M_sq * D_y
    let ellNum (v : Fin d.n) : ℕ := Nat.sqrt (2 * yNum v * D_y * (M_sq * M_sq)) + 1
    let ℓ (v : Fin d.n) : ℝ := (ellNum v : ℝ) / (ellDen : ℝ)
    (∀ e : Fin d.m, Real.sqrt (sqDist f (d.tail e) (d.head e)) ≤
      (ℓ (d.tail e) + ℓ (d.head e)) / 2) ∧
    (∑ v : Fin d.n, ℓ v) ≤
      Real.sqrt (2 * (2 * embedCost d.toDigraph (d.toCapacities hd) f +
        (deltaNum : ℝ) / (deltaDen : ℝ))) *
        Real.sqrt (∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) +
      (d.n : ℝ) / (ellDen : ℝ) := by
  intro D_phi D_y gap yNum ellDen ellNum ℓ
  obtain ⟨hDphi_pos, _, _, yV, yE, hcert, hobj⟩ := hacc
  have hDell_posR : (0 : ℝ) < (D_ell : ℝ) := by exact_mod_cast hD_ell
  have hDphi_posR : (0 : ℝ) < (D_phi : ℝ) := by exact_mod_cast hDphi_pos
  have hDy_pos : 1 ≤ D_y := Nat.mul_pos hD_ell hDphi_pos
  have hDy_posR : (0 : ℝ) < (D_y : ℝ) := by exact_mod_cast hDy_pos
  have hMsq_posR : (0 : ℝ) < (M_sq : ℝ) := by exact_mod_cast hM_sq
  have hellDen_pos : 1 ≤ ellDen := Nat.mul_pos hM_sq hDy_pos
  have hellDen_posR : (0 : ℝ) < (ellDen : ℝ) := by exact_mod_cast hellDen_pos
  -- Step 1: `gap e / D_y = max 0 (sqDist f u w + φ w - φ u)`.
  have hgap_real : ∀ e : Fin d.m,
      (gap e : ℝ) / (D_y : ℝ) =
        max 0 (sqDist f (d.tail e) (d.head e) + out.phi (d.head e) - out.phi (d.tail e)) := by
    intro e
    set posN := wNum e * D_phi +
      D_ell * (out.2.1.getD (d.head e).val 0 + out.2.2.getD (d.tail e).val 0)
    set negN := D_ell * (out.2.2.getD (d.head e).val 0 + out.2.1.getD (d.tail e).val 0)
    have hdiff_eq : ((posN : ℝ) - (negN : ℝ)) / (D_y : ℝ) =
        sqDist f (d.tail e) (d.head e) + out.phi (d.head e) - out.phi (d.tail e) := by
      rw [← hw_eq e]
      unfold DualCertOut.phi
      dsimp only [posN, negN, D_y, D_phi]
      push_cast
      field_simp [ne_of_gt hDell_posR, ne_of_gt hDphi_posR]
      ring
    by_cases hle : negN ≤ posN
    · have hsub : ((gap e : ℕ) : ℝ) = (posN : ℝ) - (negN : ℝ) := by
        change ((posN - negN : ℕ) : ℝ) = _; exact Nat.cast_sub hle
      rw [hsub, hdiff_eq, max_eq_right]
      rw [← hdiff_eq]
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)) (le_of_lt hDy_posR)
    · have h0 : gap e = 0 := Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hle))
      rw [h0, Nat.cast_zero, zero_div, max_eq_left]
      rw [← hdiff_eq]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (by exact_mod_cast le_of_lt (not_le.mp hle))) (le_of_lt hDy_posR)
  -- Step 2: `yNum v / D_y ≤ yV v` for every vertex `v`, and
  -- `2 * sqDist f u w ≤ yNum u / D_y + yNum w / D_y`.
  have hyE_zero : ∀ e : Fin d.m, yE e = 0 := fun e => by
    apply hcert.yE_zero_of_inf e
    unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
      DirectedCutData.toSpectralData
    simp [hcE_zero e]
  have hy_le_yV : ∀ v : Fin d.n, (yNum v : ℝ) / (D_y : ℝ) ≤ yV v := by
    intro v
    rw [div_le_iff₀ hDy_posR]
    have hsup : ∀ e ∈ Finset.univ.filter (fun e : Fin d.m => d.head e = v),
        (gap e : ℝ) ≤ yV v * (D_y : ℝ) := by
      intro e he
      have hhd : d.head e = v := (Finset.mem_filter.mp he).2
      rw [← div_le_iff₀ hDy_posR, hgap_real e]
      refine max_le (hcert.yV_nonneg v) ?_
      have hcov := hcert.cover e
      rw [hyE_zero e, add_zero] at hcov
      change (wNum e : ℝ) / (D_ell : ℝ) ≤ yV (d.head e) + out.phi (d.tail e) - out.phi (d.head e)
        at hcov
      rw [hw_eq e, hhd] at hcov
      rw [hhd]
      linarith
    by_cases hne : (Finset.univ.filter (fun e : Fin d.m => d.head e = v)).Nonempty
    · obtain ⟨e0, he0, hmax⟩ := Finset.exists_mem_eq_sup _ hne gap
      dsimp only [yNum]; rw [hmax]; exact hsup e0 he0
    · dsimp only [yNum]
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
      exact mul_nonneg (hcert.yV_nonneg v) (le_of_lt hDy_posR)
  have hedge_sum : ∀ e : Fin d.m,
      2 * sqDist f (d.tail e) (d.head e) ≤
        (yNum (d.tail e) : ℝ) / (D_y : ℝ) + (yNum (d.head e) : ℝ) / (D_y : ℝ) := by
    intro e
    have hadj : Γ.Adj (d.tail e) (d.head e) := hbi.adj_of_arc e
    obtain ⟨e', ht', hh'⟩ := hbi.exists_arc (d.head e) (d.tail e) hadj.symm
    have h1 : (gap e : ℝ) / (D_y : ℝ) ≤ (yNum (d.head e) : ℝ) / (D_y : ℝ) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.le_sup (f := gap)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)))
        (le_of_lt hDy_posR)
    have h2 : (gap e' : ℝ) / (D_y : ℝ) ≤ (yNum (d.tail e) : ℝ) / (D_y : ℝ) :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.le_sup (f := gap)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ e', hh'⟩)))
        (le_of_lt hDy_posR)
    have hg1 : sqDist f (d.tail e) (d.head e) + out.phi (d.head e) - out.phi (d.tail e) ≤
        (yNum (d.head e) : ℝ) / (D_y : ℝ) :=
      (le_max_right 0 _).trans (hgap_real e ▸ h1)
    have hg2 : sqDist f (d.head e) (d.tail e) + out.phi (d.tail e) - out.phi (d.head e) ≤
        (yNum (d.tail e) : ℝ) / (D_y : ℝ) := by
      have h := (le_max_right 0 _).trans (hgap_real e' ▸ h2)
      change d.tail e' = d.head e at ht'
      change d.head e' = d.tail e at hh'
      rwa [ht', hh'] at h
    have hsym : sqDist f (d.head e) (d.tail e) = sqDist f (d.tail e) (d.head e) := by
      unfold sqDist; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- Step 3: `2 * (yNum v / D_y) ≤ (ℓ v)^2` and `ℓ v ≤ √(2 * yNum v / D_y) + 1 / ellDen`.
  have hℓ_sq_ge : ∀ v : Fin d.n, 2 * ((yNum v : ℝ) / (D_y : ℝ)) ≤ (ℓ v) ^ 2 := by
    intro v
    have hlt : 2 * yNum v * D_y * (M_sq * M_sq) < (ellNum v) ^ 2 := by
      dsimp only [ellNum]; rw [sq]; exact Nat.lt_succ_sqrt _
    have hleR : ((2 * yNum v * D_y * (M_sq * M_sq) : ℕ) : ℝ) ≤ ((ellNum v : ℝ)) ^ 2 := by
      exact_mod_cast le_of_lt hlt
    dsimp only [ℓ, ellDen]
    rw [div_pow, le_div_iff₀ (pow_pos hellDen_posR 2)]
    have hrew : 2 * ((yNum v : ℝ) / (D_y : ℝ)) * ((M_sq * D_y : ℕ) : ℝ) ^ 2 =
        ((2 * yNum v * D_y * (M_sq * M_sq) : ℕ) : ℝ) := by
      push_cast; field_simp [ne_of_gt hDy_posR]
    rw [hrew]; exact hleR
  have hℓ_le : ∀ v : Fin d.n,
      ℓ v ≤ Real.sqrt (2 * ((yNum v : ℝ) / (D_y : ℝ))) + 1 / (ellDen : ℝ) := by
    intro v
    dsimp only [ℓ, ellNum]
    rw [Nat.cast_add, Nat.cast_one, add_div]
    refine add_le_add ?_ le_rfl
    have hsq_nat : (Nat.sqrt (2 * yNum v * D_y * (M_sq * M_sq))) ^ 2 ≤
        2 * yNum v * D_y * (M_sq * M_sq) := by
      rw [sq]; exact Nat.sqrt_le _
    have hsq_R : ((Nat.sqrt (2 * yNum v * D_y * (M_sq * M_sq)) : ℝ)) ^ 2 ≤
        ((2 * yNum v * D_y * (M_sq * M_sq) : ℕ) : ℝ) := by exact_mod_cast hsq_nat
    have hdiv_sq : ((Nat.sqrt (2 * yNum v * D_y * (M_sq * M_sq)) : ℝ) / (ellDen : ℝ)) ^ 2 ≤
        2 * ((yNum v : ℝ) / (D_y : ℝ)) := by
      rw [div_pow, div_le_iff₀ (pow_pos hellDen_posR 2)]
      have hrew : 2 * ((yNum v : ℝ) / (D_y : ℝ)) * (ellDen : ℝ) ^ 2 =
          ((2 * yNum v * D_y * (M_sq * M_sq) : ℕ) : ℝ) := by
        dsimp only [ellDen]; push_cast; field_simp [ne_of_gt hDy_posR]
      rw [hrew]; exact hsq_R
    calc (Nat.sqrt (2 * yNum v * D_y * (M_sq * M_sq)) : ℝ) / (ellDen : ℝ)
        = Real.sqrt (((Nat.sqrt (2 * yNum v * D_y * (M_sq * M_sq)) : ℝ) / (ellDen : ℝ)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 * ((yNum v : ℝ) / (D_y : ℝ))) := Real.sqrt_le_sqrt hdiv_sq
  constructor
  · -- (1) Edge-Lipschitzness: `sqDist ≤ (ℓ u + ℓ w)² / 4`.
    intro e
    have h1 := hedge_sum e
    have h2 := hℓ_sq_ge (d.tail e)
    have h3 := hℓ_sq_ge (d.head e)
    have hℓ_nn : ∀ v, 0 ≤ ℓ v := fun v => div_nonneg (Nat.cast_nonneg _) (le_of_lt hellDen_posR)
    have hsq : sqDist f (d.tail e) (d.head e) ≤ ((ℓ (d.tail e) + ℓ (d.head e)) / 2) ^ 2 := by
      have hab : (ℓ (d.tail e)) ^ 2 + (ℓ (d.head e)) ^ 2 ≤
          (ℓ (d.tail e) + ℓ (d.head e)) ^ 2 := by
        nlinarith [hℓ_nn (d.tail e), hℓ_nn (d.head e)]
      nlinarith
    calc Real.sqrt (sqDist f (d.tail e) (d.head e))
        ≤ Real.sqrt (((ℓ (d.tail e) + ℓ (d.head e)) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (ℓ (d.tail e) + ℓ (d.head e)) / 2 :=
          Real.sqrt_sq (by linarith [hℓ_nn (d.tail e), hℓ_nn (d.head e)])
  · -- (2) Dual length sum bound by Cauchy–Schwarz!
    have hcirc_eq : circCost d.toDigraph (d.toCapacities hd)
        (fun e => (wNum e : ℝ) / (D_ell : ℝ)) = embedCost d.toDigraph (d.toCapacities hd) f := by
      unfold embedCost; congr 1; funext e; exact hw_eq e
    unfold DualCertData.ellReal DualCertData.deltaReal at hobj
    dsimp only at hobj
    rw [hcirc_eq] at hobj
    have hobj_eq : dualObj d.toDigraph (d.toCapacities hd) yV yE =
        ∑ v : Fin d.n, ((d.cVNum v : ℝ) / (d.U : ℝ)) * yV v := by
      unfold dualObj
      have hE0 : ∑ e : Fin d.m, ((d.toCapacities hd).cE e).toReal * yE e = 0 :=
        Finset.sum_eq_zero fun e _ => by rw [hyE_zero e, mul_zero]
      rw [hE0, add_zero]
      apply Finset.sum_congr rfl; intro v _
      unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
        DirectedCutData.toSpectralData
      simp [Nat.ne_of_gt (hcV_pos v)]
    have hcV_posR : ∀ v : Fin d.n, 0 < (d.cVNum v : ℝ) / (d.U : ℝ) := fun v =>
      div_pos (by exact_mod_cast hcV_pos v) (by exact_mod_cast hd.U_pos)
    have hcs : (∑ v : Fin d.n, Real.sqrt (2 * ((yNum v : ℝ) / (D_y : ℝ)))) ≤
        Real.sqrt (2 * (2 * embedCost d.toDigraph (d.toCapacities hd) f +
          (deltaNum : ℝ) / (deltaDen : ℝ))) *
          Real.sqrt (∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) := by
      let aV : Fin d.n → ℝ := fun v =>
        Real.sqrt (2 * ((d.cVNum v : ℝ) / (d.U : ℝ)) * ((yNum v : ℝ) / (D_y : ℝ)))
      let bV : Fin d.n → ℝ := fun v => Real.sqrt ((d.U : ℝ) / (d.cVNum v : ℝ))
      have hterm_eq : ∀ v : Fin d.n,
          Real.sqrt (2 * ((yNum v : ℝ) / (D_y : ℝ))) = aV v * bV v := fun v => by
        dsimp only [aV, bV]
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        have hc_ne : (d.cVNum v : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hcV_pos v)
        have hU_ne : (d.U : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd.U_pos
        field_simp [hc_ne, hU_ne]
      have hsum_eq : ∑ v : Fin d.n, Real.sqrt (2 * ((yNum v : ℝ) / (D_y : ℝ))) =
          ∑ v : Fin d.n, aV v * bV v := Finset.sum_congr rfl fun v _ => hterm_eq v
      rw [hsum_eq]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ aV bV
      have ha2 : ∑ v : Fin d.n, (aV v) ^ 2 ≤
          2 * (2 * embedCost d.toDigraph (d.toCapacities hd) f +
            (deltaNum : ℝ) / (deltaDen : ℝ)) := by
        have h1 : ∑ v : Fin d.n, (aV v) ^ 2 =
            2 * ∑ v : Fin d.n, ((d.cVNum v : ℝ) / (d.U : ℝ)) * ((yNum v : ℝ) / (D_y : ℝ)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
          dsimp only [aV]; rw [Real.sq_sqrt (by positivity)]; ring
        rw [h1]
        have h2' : ∑ v : Fin d.n, ((d.cVNum v : ℝ) / (d.U : ℝ)) * ((yNum v : ℝ) / (D_y : ℝ)) ≤
            ∑ v : Fin d.n, ((d.cVNum v : ℝ) / (d.U : ℝ)) * yV v :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hy_le_yV v) (le_of_lt (hcV_posR v))
        rw [hobj_eq] at hobj
        linarith
      have hb2 : ∑ v : Fin d.n, (bV v) ^ 2 = ∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp only [bV]; exact Real.sq_sqrt (by positivity)
      have hrhs_nn : 0 ≤ Real.sqrt (2 * (2 * embedCost d.toDigraph (d.toCapacities hd) f +
          (deltaNum : ℝ) / (deltaDen : ℝ))) *
          Real.sqrt (∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ)) := by positivity
      have hsq_le : (∑ v : Fin d.n, aV v * bV v) ^ 2 ≤
          (Real.sqrt (2 * (2 * embedCost d.toDigraph (d.toCapacities hd) f +
            (deltaNum : ℝ) / (deltaDen : ℝ))) *
            Real.sqrt (∑ v : Fin d.n, (d.U : ℝ) / (d.cVNum v : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by
          have := embedCost_nonneg d.toDigraph (d.toCapacities hd) f; positivity),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
        rw [hb2] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right ha2
          (Finset.sum_nonneg fun _ _ => by positivity))
      have hlhs_nn : 0 ≤ ∑ v : Fin d.n, aV v * bV v :=
        Finset.sum_nonneg fun v _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [hsq_le, hlhs_nn, hrhs_nn]
    calc ∑ v : Fin d.n, ℓ v
        ≤ ∑ v : Fin d.n, (Real.sqrt (2 * ((yNum v : ℝ) / (D_y : ℝ))) + 1 / (ellDen : ℝ)) :=
          Finset.sum_le_sum fun v _ => hℓ_le v
      _ = (∑ v : Fin d.n, Real.sqrt (2 * ((yNum v : ℝ) / (D_y : ℝ)))) +
            (d.n : ℝ) / (ellDen : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
      _ ≤ _ := add_le_add hcs le_rfl

end StructuralBridges

/-! ## Section 3: Compiled Word-RAM Pipeline for `tSpectralTaCut` (`UnifiedVertexCutInput`) -/

section CompiledTaPipeline

/-! ### Stage 3.1: `O(m log n)` Bidirectedness Checker (`stBiCheckKeepRegion`) -/

private def stFwdEntryWord (uf : UnifiedVertexCutData.UnifiedFlat) (e : ℕ) : Arith.Entry :=
  let n := uf.1.1
  let u := uf.2.1.getD e 0
  let v := uf.2.2.getD e 0
  (u * n + v, e)

private def stRevEntryWord (uf : UnifiedVertexCutData.UnifiedFlat) (e : ℕ) : Arith.Entry :=
  let n := uf.1.1
  let u := uf.2.1.getD e 0
  let v := uf.2.2.getD e 0
  (v * n + u, e)

private def stEntryWork (uf : UnifiedVertexCutData.UnifiedFlat) : ℕ := 3 * uf.1.2.1 + 4
private instance : Growth stEntryWork := by unfold stEntryWork; infer_instance

private noncomputable def stFwdEntryReg :
    VerifiedRegion (fun uf : UnifiedVertexCutData.UnifiedFlat =>
      (uf, (List.range uf.1.2.1).map (stFwdEntryWord uf))) :=
  verified_bounded(Algorithm.fillRows (fun uf : UnifiedVertexCutData.UnifiedFlat => uf.1.2.1)
    stFwdEntryWord, stEntryWork,
    fill_cost (fun uf : UnifiedVertexCutData.UnifiedFlat => uf.1.2.1) stFwdEntryWord)

private noncomputable def stRevEntryReg :
    VerifiedRegion (fun uf : UnifiedVertexCutData.UnifiedFlat =>
      (uf, (List.range uf.1.2.1).map (stRevEntryWord uf))) :=
  verified_bounded(Algorithm.fillRows (fun uf : UnifiedVertexCutData.UnifiedFlat => uf.1.2.1)
    stRevEntryWord, stEntryWork,
    fill_cost (fun uf : UnifiedVertexCutData.UnifiedFlat => uf.1.2.1) stRevEntryWord)

private abbrev StBiCheckIn :=
  UnifiedVertexCutData.UnifiedFlat × List Arith.Entry × List Arith.Entry

private def stBiStep (z : StBiCheckIn) (acc e : ℕ) : ℕ :=
  let uf := z.1; let m := uf.1.2.1
  let sFwd := z.2.1; let sRev := z.2.2
  let u := uf.2.1.getD e 0; let v := uf.2.2.getD e 0
  let kF := (sFwd.getD e (0, 0)).1
  let kR := (sRev.getD e (0, 0)).1
  let kNext := (sFwd.getD (e + 1) (0, 0)).1
  let okLoop := if u = v then 0 else 1
  let okEq := if kF = kR then 1 else 0
  let okInc := if e + 1 < m then (if kF < kNext then 1 else 0) else 1
  if acc = 1 then (if okLoop = 1 then (if okEq = 1 then okInc else 0) else 0) else 0

private def stBiFoldWork (z : StBiCheckIn × ℕ) : ℕ := 4 * z.1.1.1.2.1 + 3
private instance : Growth stBiFoldWork := by unfold stBiFoldWork; infer_instance

private noncomputable def stBiFoldReg :
    VerifiedRegion (fun z : StBiCheckIn × ℕ =>
      (z.1, (List.range z.1.1.1.2.1).foldl (stBiStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun z : StBiCheckIn => z.1.1.2.1) stBiStep,
    stBiFoldWork, foldPlan_cost (fun z : StBiCheckIn => z.1.1.2.1) stBiStep)

/-- Pure `O(m log n)` bidirectedness check keeping `uf` intact: returns `(ok, uf)` with
`ok = 1` iff `(u.tail, u.head)` is loop-free, arc-injective, and symmetric. -/
def stBiCheckKeepFn (uf : UnifiedVertexCutData.UnifiedFlat) :
    ℕ × UnifiedVertexCutData.UnifiedFlat :=
  let n := uf.1.1; let m := uf.1.2.1
  let fwd := (List.range m).map (stFwdEntryWord uf)
  let rev := (List.range m).map (stRevEntryWord uf)
  let sFwd := Arith.radixSort (n * n) fwd
  let sRev := Arith.radixSort (n * n) rev
  let ok := (List.range m).foldl (stBiStep (uf, sFwd, sRev)) 1
  (ok, uf)

noncomputable def stBiCheckKeepRegion : VerifiedRegion stBiCheckKeepFn :=
  (stFwdEntryReg
    |>.thenDo (verified_moving_action
        (fun z : UnifiedVertexCutData.UnifiedFlat × List Arith.Entry =>
      (z.1, z.2)))
    |>.thenDo (stRevEntryReg.first (List Arith.Entry))
    |>.thenDo (verified_moving_action
      (fun z : (UnifiedVertexCutData.UnifiedFlat × List Arith.Entry) × List Arith.Entry =>
        ((z.1.1.1.1 * z.1.1.1.1, z.2), (z.1.1, z.1.2))))
    |>.thenDo (Arith.radixSortRegion.first (UnifiedVertexCutData.UnifiedFlat × List Arith.Entry))
    |>.thenDo (verified_moving_action
      (fun z : List Arith.Entry × (UnifiedVertexCutData.UnifiedFlat × List Arith.Entry) =>
        ((z.2.1.1.1 * z.2.1.1.1, z.2.2), (z.2.1, z.1))))
    |>.thenDo (Arith.radixSortRegion.first (UnifiedVertexCutData.UnifiedFlat × List Arith.Entry))
    |>.thenDo (verified_moving_action
      (fun z : List Arith.Entry × (UnifiedVertexCutData.UnifiedFlat × List Arith.Entry) =>
        (((z.2.1, z.2.2, z.1) : StBiCheckIn), (1 : ℕ))))
    |>.thenDo stBiFoldReg
    |>.thenDo (verified_moving_action (fun z : StBiCheckIn × ℕ => (z.2, z.1.1))))
    |>.congr (fun _ => rfl)

theorem stBiCheckKeepRegion_cost (uf : UnifiedVertexCutData.UnifiedFlat) :
    stBiCheckKeepRegion.plan.cost uf ≤
      2 * ((uf.1.1 * uf.1.1).log2 + 1) * (11 * uf.1.2.1 + 20) + 10 * uf.1.2.1 + 40 := by
  dsimp only [stBiCheckKeepRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set n := uf.1.1; set m := uf.1.2.1
  have h1 := Arith.radixSortRegion_cost (n * n) ((List.range m).map (stFwdEntryWord uf))
  have h2 := Arith.radixSortRegion_cost (n * n) ((List.range m).map (stRevEntryWord uf))
  simp only [List.length_map, List.length_range] at h1 h2
  change ((((((((((3 * m + 4) + 1) + (3 * m + 4)) + 1) +
    Arith.radixSortRegion.plan.cost (n * n, (List.range m).map (stFwdEntryWord uf))) + 1) +
    Arith.radixSortRegion.plan.cost (n * n, (List.range m).map (stRevEntryWord uf))) + 1) +
    (4 * m + 3)) + 1) ≤ _
  have h2x : 2 * (((n * n).log2 + 1) * (11 * m + 20)) =
      2 * ((n * n).log2 + 1) * (11 * m + 20) := by ring
  omega

private theorem stBiFold_eq_one_iff (z : StBiCheckIn) :
    (List.range z.1.1.2.1).foldl (stBiStep z) 1 = 1 ↔
      ∀ e : ℕ, e < z.1.1.2.1 →
        z.1.2.1.getD e 0 ≠ z.1.2.2.getD e 0 ∧
        (z.2.1.getD e (0, 0)).1 = (z.2.2.getD e (0, 0)).1 ∧
        (e + 1 < z.1.1.2.1 → (z.2.1.getD e (0, 0)).1 < (z.2.1.getD (e + 1) (0, 0)).1) := by
  have hgen : ∀ k : ℕ,
      (List.range k).foldl (stBiStep z) 1 = 1 ↔
        ∀ e : ℕ, e < k →
          z.1.2.1.getD e 0 ≠ z.1.2.2.getD e 0 ∧
          (z.2.1.getD e (0, 0)).1 = (z.2.2.getD e (0, 0)).1 ∧
          (e + 1 < z.1.1.2.1 → (z.2.1.getD e (0, 0)).1 < (z.2.1.getD (e + 1) (0, 0)).1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range k).foldl (stBiStep z) 1
      constructor
      · intro h1
        have hprev : acc = 1 := by
          by_contra hne
          unfold stBiStep at h1; dsimp only at h1; rw [if_neg hne] at h1; omega
        rw [hprev] at h1
        unfold stBiStep at h1; dsimp only at h1; rw [if_pos rfl] at h1
        have hk : z.1.2.1.getD k 0 ≠ z.1.2.2.getD k 0 ∧
            (z.2.1.getD k (0, 0)).1 = (z.2.2.getD k (0, 0)).1 ∧
            (k + 1 < z.1.1.2.1 → (z.2.1.getD k (0, 0)).1 < (z.2.1.getD (k + 1) (0, 0)).1) := by
          split_ifs at h1 <;> simp_all
        intro e he
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | rfl
        · exact (ih.mp hprev) e hlt
        · exact hk
      · intro hall
        have hprev : acc = 1 := ih.mpr fun e he => hall e (Nat.lt_succ_of_lt he)
        have hk := hall k (Nat.lt_succ_self k)
        rw [hprev]; unfold stBiStep; dsimp only; split_ifs <;> simp_all
  exact hgen z.1.1.2.1

/-- Soundness of `stBiCheckKeepFn`: `ok = 1` implies `no_loops ∧ arc_inj ∧ sym_arcs`! -/
theorem stBiCheckKeepFn_sound (u : UnifiedVertexCutData)
    (hok : (stBiCheckKeepFn u.toFlat).1 = 1) :
    (∀ e : Fin u.m, u.tail e ≠ u.head e) ∧
    (∀ e₁ e₂ : Fin u.m, u.tail e₁ = u.tail e₂ → u.head e₁ = u.head e₂ → e₁ = e₂) ∧
    (∀ e : Fin u.m, ∃ e' : Fin u.m, u.tail e' = u.head e ∧ u.head e' = u.tail e) := by
  dsimp only [stBiCheckKeepFn] at hok
  set fwd := (List.range u.m).map (stFwdEntryWord u.toFlat)
  set rev := (List.range u.m).map (stRevEntryWord u.toFlat)
  set sFwd := Arith.radixSort (u.n * u.n) fwd
  set sRev := Arith.radixSort (u.n * u.n) rev
  have hpermF : sFwd.Perm fwd := Arith.radixSort_perm _ _
  have hpermR : sRev.Perm rev := Arith.radixSort_perm _ _
  have hlenF : sFwd.length = u.m := by rw [hpermF.length_eq]; simp [fwd]
  have hlenR : sRev.length = u.m := by rw [hpermR.length_eq]; simp [rev]
  have hall := (stBiFold_eq_one_iff (u.toFlat, sFwd, sRev)).mp hok
  change ∀ e < u.m, u.toFlat.2.1.getD e 0 ≠ u.toFlat.2.2.getD e 0 ∧
    (sFwd.getD e (0, 0)).1 = (sRev.getD e (0, 0)).1 ∧
    (e + 1 < u.m → (sFwd.getD e (0, 0)).1 < (sFwd.getD (e + 1) (0, 0)).1) at hall
  have htail_get : ∀ e : Fin u.m, u.toFlat.2.1.getD e.val 0 = (u.tail e).val := fun e => by
    simp [UnifiedVertexCutData.toFlat]
  have hhead_get : ∀ e : Fin u.m, u.toFlat.2.2.getD e.val 0 = (u.head e).val := fun e => by
    simp [UnifiedVertexCutData.toFlat]
  have hfwd_val : ∀ e : Fin u.m, (stFwdEntryWord u.toFlat e.val).1 =
      (u.tail e).val * u.n + (u.head e).val := fun e => by
    unfold stFwdEntryWord; dsimp only; rw [htail_get e, hhead_get e]; rfl
  have hrev_val : ∀ e : Fin u.m, (stRevEntryWord u.toFlat e.val).1 =
      (u.head e).val * u.n + (u.tail e).val := fun e => by
    unfold stRevEntryWord; dsimp only; rw [htail_get e, hhead_get e]; rfl
  have hno_loops : ∀ e : Fin u.m, u.tail e ≠ u.head e := fun e heq => by
    have h1 := (hall e.val e.isLt).1
    rw [htail_get e, hhead_get e] at h1
    exact h1 (congrArg Fin.val heq)
  have hsFwd_keys_strict : ∀ i j : ℕ, i < j → j < u.m →
      (sFwd.getD i (0, 0)).1 < (sFwd.getD j (0, 0)).1 := by
    intro i j hij hjm
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep := (hall j (by omega)).2.2 hjm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact (ih hlt (by omega)).trans hstep
      · exact hstep
  have hsFwd_nodup : (sFwd.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < u.m := by simpa [hlenF] using i.isLt
    have hj : j.val < u.m := by simpa [hlenF] using j.isLt
    simp only [List.getElem_map] at hij
    have hi_eq : (sFwd[i.val]'(by omega)).1 = (sFwd.getD i.val (0, 0)).1 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
    have hj_eq : (sFwd[j.val]'(by omega)).1 = (sFwd.getD j.val (0, 0)).1 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
    by_contra hne
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have := hsFwd_keys_strict i.val j.val hlt hj; omega
    · have := hsFwd_keys_strict j.val i.val hgt hi; omega
  have hfwd_nodup : (fwd.map Prod.fst).Nodup :=
    (hpermF.map Prod.fst).nodup_iff.mp hsFwd_nodup
  have harc_inj : ∀ e₁ e₂ : Fin u.m, u.tail e₁ = u.tail e₂ → u.head e₁ = u.head e₂ → e₁ = e₂ := by
    intro e₁ e₂ ht hh
    have hidx : (fwd.map Prod.fst)[e₁.val]'(by simp [fwd]) =
        (fwd.map Prod.fst)[e₂.val]'(by simp [fwd]) := by
      simp only [fwd, List.getElem_map, List.getElem_range, hfwd_val, ht, hh]
    have heq := List.nodup_iff_injective_getElem.mp hfwd_nodup
      (a₁ := ⟨e₁.val, by simp [fwd]⟩) (a₂ := ⟨e₂.val, by simp [fwd]⟩) hidx
    have hval : e₁.val = e₂.val := congrArg (fun x : Fin (fwd.map Prod.fst).length => x.val) heq
    exact Fin.ext hval
  have hs_keys_eq : sFwd.map Prod.fst = sRev.map Prod.fst := by
    apply List.ext_getElem (by simp [hlenF, hlenR])
    intro i hi1 _
    have him : i < u.m := by simpa [hlenF] using hi1
    simp only [List.getElem_map]
    have h1 := (hall i him).2.1
    rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h1
  have hsym : ∀ e : Fin u.m, ∃ e' : Fin u.m, u.tail e' = u.head e ∧ u.head e' = u.tail e := by
    intro e
    have hmemF : (u.tail e).val * u.n + (u.head e).val ∈ fwd.map Prod.fst := by
      refine List.mem_map.mpr ⟨stFwdEntryWord u.toFlat e.val,
        List.mem_map.mpr ⟨e.val, List.mem_range.mpr e.isLt, rfl⟩, hfwd_val e⟩
    have hmemS : (u.tail e).val * u.n + (u.head e).val ∈ sFwd.map Prod.fst :=
      (hpermF.map Prod.fst).symm.subset hmemF
    rw [hs_keys_eq] at hmemS
    have hmemR : (u.tail e).val * u.n + (u.head e).val ∈ rev.map Prod.fst :=
      (hpermR.map Prod.fst).subset hmemS
    obtain ⟨p, hp, hkey⟩ := List.mem_map.mp hmemR
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hjm : j < u.m := List.mem_range.mp hj
    let e' : Fin u.m := ⟨j, hjm⟩
    change (stRevEntryWord u.toFlat e'.val).1 = _ at hkey
    rw [hrev_val e'] at hkey
    have hn_pos : 0 < u.n := Nat.pos_of_ne_zero (fun h0 => by have := (u.tail e).isLt; omega)
    have hkey' : u.n * (u.head e').val + (u.tail e').val =
        u.n * (u.tail e).val + (u.head e).val := by linarith
    have hdiv := congrArg (fun x => x / u.n) hkey'
    have hmod := congrArg (fun x => x % u.n) hkey'
    rw [Nat.mul_add_div hn_pos, Nat.mul_add_div hn_pos,
      Nat.div_eq_of_lt (u.tail e').isLt, Nat.div_eq_of_lt (u.head e).isLt,
      add_zero, add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (u.tail e').isLt, Nat.mod_eq_of_lt (u.head e).isLt] at hmod
    exact ⟨e', Fin.ext hmod, Fin.ext hdiv⟩
  exact ⟨hno_loops, harc_inj, hsym⟩

/-- Completeness of `stBiCheckKeepFn`: any bidirected `u` passes with `ok = 1`! -/
theorem stBiCheckKeepFn_complete (u : UnifiedVertexCutData)
    {Γ : SimpleGraph (Fin u.n)} (hbi : IsBidirectedOf u.toDigraph Γ) :
    (stBiCheckKeepFn u.toFlat).1 = 1 := by
  dsimp only [stBiCheckKeepFn]
  set fwd := (List.range u.m).map (stFwdEntryWord u.toFlat)
  set rev := (List.range u.m).map (stRevEntryWord u.toFlat)
  set sFwd := Arith.radixSort (u.n * u.n) fwd
  set sRev := Arith.radixSort (u.n * u.n) rev
  have hpermF : sFwd.Perm fwd := Arith.radixSort_perm _ _
  have hpermR : sRev.Perm rev := Arith.radixSort_perm _ _
  have hlenF : sFwd.length = u.m := by rw [hpermF.length_eq]; simp [fwd]
  have hlenR : sRev.length = u.m := by rw [hpermR.length_eq]; simp [rev]
  have htail_get : ∀ e : Fin u.m, u.toFlat.2.1.getD e.val 0 = (u.tail e).val := fun e => by
    simp [UnifiedVertexCutData.toFlat]
  have hhead_get : ∀ e : Fin u.m, u.toFlat.2.2.getD e.val 0 = (u.head e).val := fun e => by
    simp [UnifiedVertexCutData.toFlat]
  have hfwd_val : ∀ e : Fin u.m, (stFwdEntryWord u.toFlat e.val).1 =
      (u.tail e).val * u.n + (u.head e).val := fun e => by
    unfold stFwdEntryWord; dsimp only; rw [htail_get e, hhead_get e]; rfl
  have hrev_val : ∀ e : Fin u.m, (stRevEntryWord u.toFlat e.val).1 =
      (u.head e).val * u.n + (u.tail e).val := fun e => by
    unfold stRevEntryWord; dsimp only; rw [htail_get e, hhead_get e]; rfl
  have hM_fwd : ∀ p ∈ fwd, p.1 ≤ u.n * u.n := by
    intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    let ef : Fin u.m := ⟨e, List.mem_range.mp he⟩
    change (stFwdEntryWord u.toFlat ef.val).1 ≤ _
    rw [hfwd_val ef]
    have h1 : (u.tail ef).val + 1 ≤ u.n := (u.tail ef).isLt
    have h2 : (u.head ef).val ≤ u.n := le_of_lt (u.head ef).isLt
    nlinarith
  have hM_rev : ∀ p ∈ rev, p.1 ≤ u.n * u.n := by
    intro p hp; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    let ef : Fin u.m := ⟨e, List.mem_range.mp he⟩
    change (stRevEntryWord u.toFlat ef.val).1 ≤ _
    rw [hrev_val ef]
    have h1 : (u.head ef).val + 1 ≤ u.n := (u.head ef).isLt
    have h2 : (u.tail ef).val ≤ u.n := le_of_lt (u.tail ef).isLt
    nlinarith
  have hsortF : (sFwd.map Prod.fst).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (Arith.radixSort_sorted (u.n * u.n) fwd hM_fwd)
  have hsortR : (sRev.map Prod.fst).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (Arith.radixSort_sorted (u.n * u.n) rev hM_rev)
  have hfwd_nodup : (fwd.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < u.m := by simpa [fwd] using i.isLt
    have hj : j.val < u.m := by simpa [fwd] using j.isLt
    let e1 : Fin u.m := ⟨i.val, hi⟩; let e2 : Fin u.m := ⟨j.val, hj⟩
    simp only [fwd, List.getElem_map, List.getElem_range] at hij
    change (stFwdEntryWord u.toFlat e1.val).1 = (stFwdEntryWord u.toFlat e2.val).1 at hij
    rw [hfwd_val e1, hfwd_val e2] at hij
    have hn_pos : 0 < u.n := Nat.pos_of_ne_zero (fun h0 => by have := (u.tail e1).isLt; omega)
    have hij' : u.n * (u.tail e1).val + (u.head e1).val =
        u.n * (u.tail e2).val + (u.head e2).val := by linarith
    have ht : u.tail e1 = u.tail e2 := Fin.ext (by
      have := congrArg (fun x => x / u.n) hij'
      rwa [Nat.mul_add_div hn_pos, Nat.mul_add_div hn_pos,
        Nat.div_eq_of_lt (u.head e1).isLt, Nat.div_eq_of_lt (u.head e2).isLt,
        add_zero, add_zero] at this)
    have hh : u.head e1 = u.head e2 := Fin.ext (by
      have := congrArg (fun x => x % u.n) hij'
      rwa [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (u.head e1).isLt, Nat.mod_eq_of_lt (u.head e2).isLt] at this)
    have hval : i.val = j.val := congrArg (fun x : Fin u.m => x.val) (hbi.injective e1 e2 ht hh)
    exact Fin.ext hval
  have hrev_nodup : (rev.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < u.m := by simpa [rev] using i.isLt
    have hj : j.val < u.m := by simpa [rev] using j.isLt
    let e1 : Fin u.m := ⟨i.val, hi⟩; let e2 : Fin u.m := ⟨j.val, hj⟩
    simp only [rev, List.getElem_map, List.getElem_range] at hij
    change (stRevEntryWord u.toFlat e1.val).1 = (stRevEntryWord u.toFlat e2.val).1 at hij
    rw [hrev_val e1, hrev_val e2] at hij
    have hn_pos : 0 < u.n := Nat.pos_of_ne_zero (fun h0 => by have := (u.tail e1).isLt; omega)
    have hij' : u.n * (u.head e1).val + (u.tail e1).val =
        u.n * (u.head e2).val + (u.tail e2).val := by linarith
    have hh : u.head e1 = u.head e2 := Fin.ext (by
      have := congrArg (fun x => x / u.n) hij'
      rwa [Nat.mul_add_div hn_pos, Nat.mul_add_div hn_pos,
        Nat.div_eq_of_lt (u.tail e1).isLt, Nat.div_eq_of_lt (u.tail e2).isLt,
        add_zero, add_zero] at this)
    have ht : u.tail e1 = u.tail e2 := Fin.ext (by
      have := congrArg (fun x => x % u.n) hij'
      rwa [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (u.tail e1).isLt, Nat.mod_eq_of_lt (u.tail e2).isLt] at this)
    have hval : i.val = j.val := congrArg (fun x : Fin u.m => x.val) (hbi.injective e1 e2 ht hh)
    exact Fin.ext hval
  have hperm_fr : (fwd.map Prod.fst).Perm (rev.map Prod.fst) := by
    refine (List.perm_ext_iff_of_nodup hfwd_nodup hrev_nodup).mpr fun x => ?_
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      let ef : Fin u.m := ⟨e, List.mem_range.mp he⟩
      have hadj : Γ.Adj (u.tail ef) (u.head ef) := hbi.adj_of_arc ef
      obtain ⟨ef', ht', hh'⟩ := hbi.exists_arc (u.head ef) (u.tail ef) hadj.symm
      refine List.mem_map.mpr ⟨stRevEntryWord u.toFlat ef'.val,
        List.mem_map.mpr ⟨ef'.val, List.mem_range.mpr ef'.isLt, rfl⟩, ?_⟩
      change (stRevEntryWord u.toFlat ef'.val).1 = (stFwdEntryWord u.toFlat ef.val).1
      rw [hrev_val ef', hfwd_val ef]
      change u.tail ef' = u.head ef at ht'; change u.head ef' = u.tail ef at hh'
      rw [ht', hh']
    · intro hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      let ef : Fin u.m := ⟨e, List.mem_range.mp he⟩
      have hadj : Γ.Adj (u.tail ef) (u.head ef) := hbi.adj_of_arc ef
      obtain ⟨ef', ht', hh'⟩ := hbi.exists_arc (u.head ef) (u.tail ef) hadj.symm
      refine List.mem_map.mpr ⟨stFwdEntryWord u.toFlat ef'.val,
        List.mem_map.mpr ⟨ef'.val, List.mem_range.mpr ef'.isLt, rfl⟩, ?_⟩
      change (stFwdEntryWord u.toFlat ef'.val).1 = (stRevEntryWord u.toFlat ef.val).1
      rw [hfwd_val ef', hrev_val ef]
      change u.tail ef' = u.head ef at ht'; change u.head ef' = u.tail ef at hh'
      rw [ht', hh']
  have hs_perm : (sFwd.map Prod.fst).Perm (sRev.map Prod.fst) :=
    ((hpermF.map Prod.fst).trans hperm_fr).trans (hpermR.map Prod.fst).symm
  have hs_eq : sFwd.map Prod.fst = sRev.map Prod.fst :=
    hs_perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsortF hsortR
  have hsFwd_nodup : (sFwd.map Prod.fst).Nodup := (hpermF.map Prod.fst).nodup_iff.mpr hfwd_nodup
  refine (stBiFold_eq_one_iff (u.toFlat, sFwd, sRev)).mpr ?_
  intro e hem
  change e < u.m at hem
  let ef : Fin u.m := ⟨e, hem⟩
  refine ⟨?_, ?_, ?_⟩
  · change u.toFlat.2.1.getD ef.val 0 ≠ u.toFlat.2.2.getD ef.val 0
    rw [htail_get ef, hhead_get ef]
    intro heq
    exact (hbi.adj_of_arc ef).ne (Fin.ext heq)
  · have h1 : (sFwd.map Prod.fst).getD e 0 = (sRev.map Prod.fst).getD e 0 :=
      congrArg (fun l => l.getD e 0) hs_eq
    change (sFwd.getD e (0, 0)).1 = (sRev.getD e (0, 0)).1
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    rw [List.getD_eq_getElem _ _ (by simp [hlenF, hem]),
      List.getD_eq_getElem _ _ (by simp [hlenR, hem]),
      List.getElem_map, List.getElem_map] at h1
    exact h1
  · intro he1
    change e + 1 < u.m at he1
    have hle : (sFwd.map Prod.fst)[e]'(by simp [hlenF, hem]) ≤
        (sFwd.map Prod.fst)[e + 1]'(by simp [hlenF, he1]) :=
      List.pairwise_iff_getElem.mp hsortF e (e + 1) (by simp [hlenF, hem]) (by simp [hlenF, he1])
        (Nat.lt_succ_self e)
    have hne : (sFwd.map Prod.fst)[e]'(by simp [hlenF, hem]) ≠
        (sFwd.map Prod.fst)[e + 1]'(by simp [hlenF, he1]) := fun heq => by
      have := List.nodup_iff_injective_getElem.mp hsFwd_nodup
        (a₁ := ⟨e, by simp [hlenF, hem]⟩) (a₂ := ⟨e + 1, by simp [hlenF, he1]⟩) heq
      have : e = e + 1 := congrArg Fin.val this
      omega
    simp only [List.getElem_map] at hle hne
    change (sFwd.getD e (0, 0)).1 < (sFwd.getD (e + 1) (0, 0)).1
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    omega

/-! ### Stage 3.2: Polynomial Caps & 3-Way Tape Slicing (`stCapsRegion`, `stSliceReg`) -/

/-- Compile-time parameters for the 3-stage `tSpectralTaCut` pipeline. -/
structure StParams where
  C_ts : ℕ
  d_ts : ℕ
  C_ms : ℕ
  d_ms : ℕ
  C_ks : ℕ
  d_ks : ℕ
  C_td : ℕ
  d_td : ℕ
  C_md : ℕ
  d_md : ℕ
  C_tt : ℕ
  d_tt : ℕ

/-- Runtime polynomial caps computed in `O(log R)` steps from `(n, m, U)`:
`((L1, k_cap, M_cap), (L2, D_phi_cap, L3))`. -/
abbrev StCaps := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

def stCapsFn (P : StParams) (hdr : ℕ × ℕ × ℕ) : StCaps :=
  let n := hdr.1; let m := hdr.2.1; let U := hdr.2.2
  let K := if 3 ≤ U then U else 3
  let U_d := n * K
  let halfScale := (m + 1) * n * (n + 2) * U_d * U_d * U_d * U_d
  let R_S := 2 * (2 + n + m + U_d * (2 * halfScale))
  let logRS := Nat.clog 2 R_S + 1
  let L1 := P.C_ts * (2187 * (n + m + 1)) * logRS ^ P.d_ts
  let k_cap0 := P.C_ks * (3 * logRS) ^ P.d_ks
  let k_cap := if k_cap0 ≤ 1 then 1 else k_cap0
  let M_cap := P.C_ms * (30 * R_S * R_S + L1 + 4) ^ P.d_ms
  let R_I := 128 + 2 * (2 + n + m + U_d + k_cap + M_cap + M_cap + 2560 + 3 + U_d + U_d)
  let R_I3 := R_I * R_I * R_I
  let qNumCap := 32 * R_I3
  let qDenCap := 33 * R_I3
  let dEllCap := (M_cap * qDenCap) * (M_cap * qDenCap)
  let wMaxCap := qNumCap * qNumCap * (k_cap * (2 * M_cap) * (2 * M_cap) + 1)
  let R_dc_cap := 4 * (128 + n + m + U_d + wMaxCap + dEllCap)
  let logRdc := Nat.clog 2 R_dc_cap + 1
  let L2 := P.C_td * (n + m + 1) * logRdc ^ P.d_td
  let D_phi_cap := P.C_md * (R_dc_cap + 2) ^ P.d_md
  let dYCap := dEllCap * D_phi_cap
  let gapCap := wMaxCap * D_phi_cap + 2 * dEllCap * D_phi_cap
  let ellMaxCap := 2 * gapCap * dYCap * (U_d * U_d) + 2
  let U_ta_cap := 128 + 2 * (2 + n + m + k_cap + 2560 + U_d + M_cap * qDenCap +
    U_d * dYCap + qNumCap * M_cap + ellMaxCap)
  let logRta := Nat.clog 2 U_ta_cap + 1
  let L3 := P.C_tt * (n + m + 1) * (k_cap + 1) * logRta ^ P.d_tt
  ((L1, k_cap, M_cap), (L2, D_phi_cap, L3))

private abbrev StCapsMid :=
  (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (List ℕ × ℕ × ℕ × ℕ)

private def stCaps1Fn (P : StParams) (hdr : ℕ × ℕ × ℕ) : StCapsMid :=
  let n := hdr.1; let m := hdr.2.1; let U := hdr.2.2
  let K := if 3 ≤ U then U else 3
  let U_d := n * K
  let halfScale := (m + 1) * n * (n + 2) * U_d * U_d * U_d * U_d
  let R_S := 2 * (2 + n + m + U_d * (2 * halfScale))
  let logRS := Nat.clog 2 R_S + 1
  let L1 := P.C_ts * (2187 * (n + m + 1)) * logRS ^ P.d_ts
  let k_cap0 := P.C_ks * (3 * logRS) ^ P.d_ks
  let k_cap := if k_cap0 ≤ 1 then 1 else k_cap0
  let M_cap := P.C_ms * (30 * R_S * R_S + L1 + 4) ^ P.d_ms
  let R_I := 128 + 2 * (2 + n + m + U_d + k_cap + M_cap + M_cap + 2560 + 3 + U_d + U_d)
  let R_I3 := R_I * R_I * R_I
  let qNumCap := 32 * R_I3
  let qDenCap := 33 * R_I3
  let dEllCap := (M_cap * qDenCap) * (M_cap * qDenCap)
  let wMaxCap := qNumCap * qNumCap * (k_cap * (2 * M_cap) * (2 * M_cap) + 1)
  let R_dc_cap := 4 * (128 + n + m + U_d + wMaxCap + dEllCap)
  ((L1, k_cap, M_cap, R_dc_cap), (qNumCap, qDenCap, dEllCap, wMaxCap),
    ([P.C_ts, P.C_ms, P.C_ks, P.C_td, P.C_md, P.C_tt], n, m, U_d))

private def stCaps2Fn (P : StParams) (mid : StCapsMid) : StCaps :=
  let L1 := mid.1.1; let k_cap := mid.1.2.1; let M_cap := mid.1.2.2.1
  let R_dc_cap := mid.1.2.2.2
  let qNumCap := mid.2.1.1; let qDenCap := mid.2.1.2.1
  let dEllCap := mid.2.1.2.2.1; let wMaxCap := mid.2.1.2.2.2
  let tbl := mid.2.2.1; let n := mid.2.2.2.1; let m := mid.2.2.2.2.1; let U_d := mid.2.2.2.2.2
  let logRdc := Nat.clog 2 R_dc_cap + 1
  let L2 := tbl.getD 3 0 * (n + m + 1) * logRdc ^ P.d_td
  let D_phi_cap := tbl.getD 4 0 * (R_dc_cap + 2) ^ P.d_md
  let dYCap := dEllCap * D_phi_cap
  let gapCap := wMaxCap * D_phi_cap + 2 * dEllCap * D_phi_cap
  let ellMaxCap := 2 * gapCap * dYCap * (U_d * U_d) + 2
  let U_ta_cap := 128 + 2 * (2 + n + m + k_cap + 2560 + U_d + M_cap * qDenCap +
    U_d * dYCap + qNumCap * M_cap + ellMaxCap)
  let logRta := Nat.clog 2 U_ta_cap + 1
  let L3 := tbl.getD 5 0 * (n + m + 1) * (k_cap + 1) * logRta ^ P.d_tt
  ((L1, k_cap, M_cap), (L2, D_phi_cap, L3))

private noncomputable def stCaps1Region (P : StParams) : VerifiedRegion (stCaps1Fn P) :=
  ((verified_moving_action (fun hdr : ℕ × ℕ × ℕ => ((0 : ℕ), hdr)))
    |>.thenDo ((BlockFlow.MaxFlow.Public.Write.tableRegion
        [P.C_ts, P.C_ms, P.C_ks, P.C_td, P.C_md, P.C_tt]).first (ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (ℕ × ℕ × ℕ) =>
      let n := z.2.1; let m := z.2.2.1; let U := z.2.2.2
      let K := if 3 ≤ U then U else 3
      let U_d := n * K
      let halfScale := (m + 1) * n * (n + 2) * U_d * U_d * U_d * U_d
      let R_S := 2 * (2 + n + m + U_d * (2 * halfScale))
      (R_S, (z.1, n, m, U_d, R_S))))
    |>.thenDo (ceilLogRegion.first (List ℕ × ℕ × ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : ℕ × (List ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (z.1 + 1, (z.1 + 1, z.2))))
    |>.thenDo ((powNatRegion P.d_ts).first (ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let p_ts := z.1; let logRS := z.2.1; let tbl := z.2.2.1
      let n := z.2.2.2.1; let m := z.2.2.2.2.1; let U_d := z.2.2.2.2.2.1
      let R_S := z.2.2.2.2.2.2
      let L1 := tbl.getD 0 0 * (2187 * (n + m + 1)) * p_ts
      (3 * logRS, (L1, tbl, n, m, U_d, R_S))))
    |>.thenDo ((powNatRegion P.d_ks).first (ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let p_ks := z.1; let L1 := z.2.1; let tbl := z.2.2.1
      let n := z.2.2.2.1; let m := z.2.2.2.2.1; let U_d := z.2.2.2.2.2.1
      let R_S := z.2.2.2.2.2.2
      let k_cap0 := tbl.getD 2 0 * p_ks
      let k_cap := if k_cap0 ≤ 1 then 1 else k_cap0
      (30 * R_S * R_S + L1 + 4, (L1, k_cap, tbl, n, m, U_d))))
    |>.thenDo ((powNatRegion P.d_ms).first (ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ) =>
      let p_ms := z.1; let L1 := z.2.1; let k_cap := z.2.2.1; let tbl := z.2.2.2.1
      let n := z.2.2.2.2.1; let m := z.2.2.2.2.2.1; let U_d := z.2.2.2.2.2.2
      let M_cap := tbl.getD 1 0 * p_ms
      let R_I := 128 + 2 * (2 + n + m + U_d + k_cap + M_cap + M_cap + 2560 + 3 + U_d + U_d)
      let R_I3 := R_I * R_I * R_I
      let qNumCap := 32 * R_I3; let qDenCap := 33 * R_I3
      let dEllCap := (M_cap * qDenCap) * (M_cap * qDenCap)
      let wMaxCap := qNumCap * qNumCap * (k_cap * (2 * M_cap) * (2 * M_cap) + 1)
      let R_dc_cap := 4 * (128 + n + m + U_d + wMaxCap + dEllCap)
      (((L1, k_cap, M_cap, R_dc_cap), (qNumCap, qDenCap, dEllCap, wMaxCap),
        (tbl, n, m, U_d)) : StCapsMid))))
    |>.congr (fun _ => rfl)

private noncomputable def stCaps2Region (P : StParams) : VerifiedRegion (stCaps2Fn P) :=
  ((verified_moving_action (fun mid : StCapsMid => (mid.1.2.2.2, mid)))
    |>.thenDo (ceilLogRegion.first StCapsMid)
    |>.thenDo (verified_moving_action (fun z : ℕ × StCapsMid => (z.1 + 1, z.2)))
    |>.thenDo ((powNatRegion P.d_td).first StCapsMid)
    |>.thenDo (verified_moving_action (fun z : ℕ × StCapsMid =>
      let p_td := z.1; let mid := z.2
      let L2 := mid.2.2.1.getD 3 0 * (mid.2.2.2.1 + mid.2.2.2.2.1 + 1) * p_td
      (mid.1.2.2.2 + 2, (L2, mid))))
    |>.thenDo ((powNatRegion P.d_md).first (ℕ × StCapsMid))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × StCapsMid) =>
      let p_md := z.1; let L2 := z.2.1; let mid := z.2.2
      let L1 := mid.1.1; let k_cap := mid.1.2.1; let M_cap := mid.1.2.2.1
      let qNumCap := mid.2.1.1; let qDenCap := mid.2.1.2.1
      let dEllCap := mid.2.1.2.2.1; let wMaxCap := mid.2.1.2.2.2
      let tbl := mid.2.2.1; let n := mid.2.2.2.1; let m := mid.2.2.2.2.1; let U_d := mid.2.2.2.2.2
      let D_phi_cap := tbl.getD 4 0 * p_md
      let dYCap := dEllCap * D_phi_cap
      let gapCap := wMaxCap * D_phi_cap + 2 * dEllCap * D_phi_cap
      let ellMaxCap := 2 * gapCap * dYCap * (U_d * U_d) + 2
      let U_ta_cap := 128 + 2 * (2 + n + m + k_cap + 2560 + U_d + M_cap * qDenCap +
        U_d * dYCap + qNumCap * M_cap + ellMaxCap)
      (U_ta_cap, (L1, k_cap, M_cap, L2, D_phi_cap, tbl, n, m))))
    |>.thenDo (ceilLogRegion.first (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ) =>
      (z.1 + 1, z.2)))
    |>.thenDo ((powNatRegion P.d_tt).first (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ))
    |>.thenDo (verified_moving_action (fun z : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ) =>
      let p_tt := z.1; let L1 := z.2.1; let k_cap := z.2.2.1; let M_cap := z.2.2.2.1
      let L2 := z.2.2.2.2.1; let D_phi_cap := z.2.2.2.2.2.1
      let tbl := z.2.2.2.2.2.2.1; let n := z.2.2.2.2.2.2.2.1; let m := z.2.2.2.2.2.2.2.2
      let L3 := tbl.getD 5 0 * (n + m + 1) * (k_cap + 1) * p_tt
      (((L1, k_cap, M_cap), (L2, D_phi_cap, L3)) : StCaps))))
    |>.congr (fun _ => rfl)

noncomputable def stCapsRegion (P : StParams) : VerifiedRegion (stCapsFn P) :=
  ((stCaps1Region P).thenDo (stCaps2Region P)).congr (fun _ => rfl)

private def stSliceWord (z : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ :=
  if z.2.getD (z.1.1 + i) 0 = 0 then 0 else 1

private def stSliceWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.2 + 4
private instance : Growth stSliceWork := by unfold stSliceWork; infer_instance

noncomputable def stSliceReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ => (z, dcSliceBits z.1.1 z.1.2 z.2)) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.2) stSliceWord,
    stSliceWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.2) stSliceWord)

/-! ### Stage 3.3: Embedding Extraction, Verification & Normalization (`stVerifyEmbedRegion`) -/

def stMin (a b : ℕ) : ℕ := if a ≤ b then a else b
def stMax (a b : ℕ) : ℕ := if a ≤ b then b else a

theorem stMin_eq (a b : ℕ) : stMin a b = min a b := by
  unfold stMin; split_ifs <;> omega

theorem stMax_eq (a b : ℕ) : stMax a b = max a b := by
  unfold stMax; split_ifs <;> omega

private theorem stSizeOK_list_set {m : ℕ} {l : List ℕ} (idx : ℕ) {val : ℕ}
    (hl : SizeOK m l) (hv : SizeOK m val) : SizeOK m (l.set idx val) := by
  rw [SizeOK.list_iff] at hl ⊢
  refine ⟨by simp [hl.1], fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [List.length_set] at hi
  rw [List.getElem_set]
  split_ifs
  · exact SizeOK.nat_iff.mp hv
  · exact hl.2 _ (List.getElem_mem hi)

private def stExtractPosWord (z : ℕ × List (ℕ × ℕ)) (i : ℕ) : ℕ := (z.2.getD i (0, 0)).1
private def stExtractNegWord (z : ℕ × List (ℕ × ℕ)) (i : ℕ) : ℕ := (z.2.getD i (0, 0)).2
private def stExtractWork (z : ℕ × List (ℕ × ℕ)) : ℕ := 3 * z.1 + 4
private instance : Growth stExtractWork := by unfold stExtractWork; infer_instance

private noncomputable def stExtractPosReg :
    VerifiedRegion (fun z : ℕ × List (ℕ × ℕ) => (z, (List.range z.1).map (stExtractPosWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List (ℕ × ℕ) => z.1) stExtractPosWord,
    stExtractWork, fill_cost (fun z : ℕ × List (ℕ × ℕ) => z.1) stExtractPosWord)

private noncomputable def stExtractNegReg :
    VerifiedRegion (fun z : ℕ × List (ℕ × ℕ) => (z, (List.range z.1).map (stExtractNegWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : ℕ × List (ℕ × ℕ) => z.1) stExtractNegWord,
    stExtractWork, fill_cost (fun z : ℕ × List (ℕ × ℕ) => z.1) stExtractNegWord)

private def stEMaxStep (z : ℕ × List ℕ × List ℕ) (acc i : ℕ) : ℕ :=
  stMax acc (stMax (z.2.1.getD i 0) (z.2.2.getD i 0))

private def stEMaxWork (z : (ℕ × List ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth stEMaxWork := by unfold stEMaxWork; infer_instance

private noncomputable def stEMaxFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1).foldl (stEMaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ × List ℕ => u.1) stEMaxStep,
    stEMaxWork, foldPlan_cost (fun u : ℕ × List ℕ × List ℕ => u.1) stEMaxStep)

private def stZeroWord (_n _i : ℕ) : ℕ := 0
private def stZeroWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth stZeroWork := by unfold stZeroWork; infer_instance

private noncomputable def stZeroArrReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (stZeroWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) stZeroWord,
    stZeroWork, fill_cost (fun n : ℕ => n) stZeroWord)

/-- State for `n * k`-step centering accumulator:
`((rem, idx, j, k, cap), (ePos, eNeg, sumPos, sumNeg))`. -/
private abbrev StCentState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)

private def stCentRem (s : StCentState) : ℕ := s.1.1
private def stCentFlag (_s : StCentState) : ℕ := 0

private def stCentStep (s : StCentState) : StCentState :=
  let rem := s.1.1; let idx := s.1.2.1; let j := s.1.2.2.1
  let k := s.1.2.2.2.1; let cap := s.1.2.2.2.2
  let ePos := s.2.1; let eNeg := s.2.2.1; let sP := s.2.2.2.1; let sN := s.2.2.2.2
  let sp' := stMin cap (sP.getD j 0 + ePos.getD idx 0)
  let sn' := stMin cap (sN.getD j 0 + eNeg.getD idx 0)
  let j' := if j + 1 = k then 0 else j + 1
  ((rem - 1, idx + 1, j', k, cap), (ePos, eNeg, sP.set j sp', sN.set j sn'))

private noncomputable def stCentStepReg : VerifiedRegion stCentStep :=
  verified_moving_action (fun s : StCentState => stCentStep s)

private noncomputable def stCentProbe : CheckedProbe (Countdown.more stCentRem stCentFlag) :=
  compile_checked_probe(Countdown.more stCentRem stCentFlag)

private def stCentBound : IterationBound (Kernel.call stCentStep stCentStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧
    SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
    SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧
    SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hr, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨hi, h13⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨hj, h14⟩ := SizeOK.pair_iff.mp h13
    obtain ⟨hk, hcap⟩ := SizeOK.pair_iff.mp h14
    obtain ⟨heP, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨heN, h23⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨hsP, hsN⟩ := SizeOK.pair_iff.mp h23
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hcap; omega
    exact ⟨hm, hr.widen (by omega), hi.widen (by omega), hj.widen (by omega),
      hk, hcap, heP, heN, hsP, hsN⟩
  step := by
    intro m t s y _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hi, hj, hk, hcap, heP, heN, hsP, hsN⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hiv := SizeOK.nat_iff.mp hi
    have hjv := SizeOK.nat_iff.mp hj
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold stCentStep; dsimp only
    have hsp_ok :
        SizeOK m (stMin s.1.2.2.2.2 (s.2.2.2.1.getD s.1.2.2.1 0 + s.2.1.getD s.1.2.1 0)) := by
      rw [stMin_eq, SizeOK.nat_iff]
      have := Nat.min_le_left s.1.2.2.2.2 (s.2.2.2.1.getD s.1.2.2.1 0 + s.2.1.getD s.1.2.1 0)
      omega
    have hsn_ok :
        SizeOK m (stMin s.1.2.2.2.2 (s.2.2.2.2.getD s.1.2.2.1 0 + s.2.2.1.getD s.1.2.1 0)) := by
      rw [stMin_eq, SizeOK.nat_iff]
      have := Nat.min_le_left s.1.2.2.2.2 (s.2.2.2.2.getD s.1.2.2.1 0 + s.2.2.1.getD s.1.2.1 0)
      omega
    have hsP' := stSizeOK_list_set s.1.2.2.1 hsP hsp_ok
    have hsN' := stSizeOK_list_set s.1.2.2.1 hsN hsn_ok
    refine ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      SizeOK.nat_iff.mpr (by split_ifs <;> omega), hk, hcap, heP, heN, hsP', hsN'⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, hi, hj, hk, hcap, heP, heN, hsP, hsN⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega), SizeOK.pair_iff.mpr ⟨hi.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hj.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hk.widen (by omega), hcap.widen (by omega)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨heP.widen (by omega), SizeOK.pair_iff.mpr ⟨heN.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hsP.widen (by omega), hsN.widen (by omega)⟩⟩⟩⟩

private instance : Growth stCentRem := by unfold stCentRem; infer_instance

private noncomputable def stCentLoopReg :
    VerifiedRegion (Countdown.output stCentRem stCentFlag stCentStep) :=
  VerifiedRegion.countdown stCentRem stCentFlag stCentStep stCentStepReg stCentProbe
    (fun _ _ => rfl) stCentBound

private def stCentEqStep (z : ℕ × List ℕ × List ℕ) (acc j : ℕ) : ℕ :=
  if acc = 1 then (if z.2.1.getD j 0 = z.2.2.getD j 0 then 1 else 0) else 0

private def stCentEqWork (z : (ℕ × List ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth stCentEqWork := by unfold stCentEqWork; infer_instance

private noncomputable def stCentEqFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1).foldl (stCentEqStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ × List ℕ => u.1) stCentEqStep,
    stCentEqWork, foldPlan_cost (fun u : ℕ × List ℕ × List ℕ => u.1) stCentEqStep)

/-- State for `n * k`-step norm & max-row-norm loop (pure scalars + read-only `ePos, eNeg`):
`((rem, idx, j, k), (curSq, normNum, vSqMax, cap), (ePos, eNeg))`. -/
private abbrev StNormState :=
  (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)

private def stNormRem (s : StNormState) : ℕ := s.1.1
private def stNormFlag (_s : StNormState) : ℕ := 0

private def stNormStep (s : StNormState) : StNormState :=
  let rem := s.1.1; let idx := s.1.2.1; let j := s.1.2.2.1; let k := s.1.2.2.2
  let curSq := s.2.1.1; let normNum := s.2.1.2.1; let vSqMax := s.2.1.2.2.1
  let cap := s.2.1.2.2.2
  let ePos := s.2.2.1; let eNeg := s.2.2.2
  let p := ePos.getD idx 0; let q := eNeg.getD idx 0
  let diff := if q ≤ p then p - q else q - p
  let curSq' := stMin cap (curSq + diff * diff)
  if j + 1 = k then
    let normNum' := stMin cap (normNum + curSq')
    let vSqMax' := stMax vSqMax curSq'
    ((rem - 1, idx + 1, 0, k), (0, normNum', vSqMax', cap), (ePos, eNeg))
  else
    ((rem - 1, idx + 1, j + 1, k), (curSq', normNum, vSqMax, cap), (ePos, eNeg))

private noncomputable def stNormStepReg : VerifiedRegion stNormStep :=
  verified_moving_action (fun s : StNormState => stNormStep s)

private noncomputable def stNormProbe : CheckedProbe (Countdown.more stNormRem stNormFlag) :=
  compile_checked_probe(Countdown.more stNormRem stNormFlag)

private def stNormBound : IterationBound (Kernel.call stNormStep stNormStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧
    SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
    SizeOK m s.1.2.2.2 ∧
    SizeOK m s.2.1.1 ∧ SizeOK m s.2.1.2.1 ∧ SizeOK m s.2.1.2.2.1 ∧ SizeOK m s.2.1.2.2.2 ∧
    SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hr, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨hi, h13⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨hj, hk⟩ := SizeOK.pair_iff.mp h13
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hc, h212⟩ := SizeOK.pair_iff.mp h21
    obtain ⟨hn, h213⟩ := SizeOK.pair_iff.mp h212
    obtain ⟨hv, hcap⟩ := SizeOK.pair_iff.mp h213
    obtain ⟨heP, heN⟩ := SizeOK.pair_iff.mp h22
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hcap; omega
    exact ⟨hm, hr.widen (by omega), hi.widen (by omega), hj.widen (by omega), hk,
      hc, hn, hv, hcap, heP, heN⟩
  step := by
    intro m t s y _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hi, hj, hk, hc, hn, hv, hcap, heP, heN⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hiv := SizeOK.nat_iff.mp hi
    have hjv := SizeOK.nat_iff.mp hj
    have hvv := SizeOK.nat_iff.mp hv
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold stNormStep; dsimp only
    set p := s.2.2.1.getD s.1.2.1 0
    set q := s.2.2.2.getD s.1.2.1 0
    set diff := if q ≤ p then p - q else q - p
    set curSq' := stMin s.2.1.2.2.2 (s.2.1.1 + diff * diff)
    have hcur_le : curSq' ≤ s.2.1.2.2.2 := by
      dsimp only [curSq']; rw [stMin_eq]; exact Nat.min_le_left _ _
    have hcur_ok : SizeOK m curSq' := SizeOK.nat_iff.mpr (by omega)
    split_ifs with hjk <;> dsimp only
    · have hnn_ok : SizeOK m (stMin s.2.1.2.2.2 (s.2.1.2.1 + curSq')) := by
        rw [stMin_eq, SizeOK.nat_iff]
        have := Nat.min_le_left s.2.1.2.2.2 (s.2.1.2.1 + curSq'); omega
      have hvm_ok : SizeOK m (stMax s.2.1.2.2.1 curSq') := by
        rw [stMax_eq, SizeOK.nat_iff]; omega
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hk, SizeOK.nat_iff.mpr (by omega),
        hnn_ok, hvm_ok, hcap, heP, heN⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hk, hcur_ok, hn, hv, hcap, heP, heN⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, hi, hj, hk, hc, hn, hv, hcap, heP, heN⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega), SizeOK.pair_iff.mpr ⟨hi.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hj.widen (by omega), hk.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr
        ⟨SizeOK.pair_iff.mpr ⟨hc.widen (by omega), SizeOK.pair_iff.mpr ⟨hn.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hv.widen (by omega), hcap.widen (by omega)⟩⟩⟩,
         SizeOK.pair_iff.mpr ⟨heP.widen (by omega), heN.widen (by omega)⟩⟩⟩

private instance : Growth stNormRem := by unfold stNormRem; infer_instance

private noncomputable def stNormLoopReg :
    VerifiedRegion (Countdown.output stNormRem stNormFlag stNormStep) :=
  VerifiedRegion.countdown stNormRem stNormFlag stNormStep stNormStepReg stNormProbe
    (fun s _ => by unfold stNormRem stNormStep; dsimp only; split_ifs <;> rfl) stNormBound

/-! ### Stage 3.4: Exact Edge Squared-Length Loop (`stEdgeSqLenRegion`) -/

/-- State for `m * k`-step edge squared-length computation:
`((rem, e, j, k, curSum, qNumSq, cap), (tail, head, ePos, eNeg, wOut))`. -/
private abbrev StEdgeSqState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def stEdgeSqRem (s : StEdgeSqState) : ℕ := s.1.1
private def stEdgeSqFlag (_s : StEdgeSqState) : ℕ := 0

private def stEdgeSqStep (s : StEdgeSqState) : StEdgeSqState :=
  let rem := s.1.1; let e := s.1.2.1; let j := s.1.2.2.1; let k := s.1.2.2.2.1
  let curSum := s.1.2.2.2.2.1; let qNumSq := s.1.2.2.2.2.2.1; let cap := s.1.2.2.2.2.2.2
  let tail := s.2.1; let head := s.2.2.1; let ePos := s.2.2.2.1
  let eNeg := s.2.2.2.2.1; let wOut := s.2.2.2.2.2
  let u := tail.getD e 0; let w := head.getD e 0
  let lhs := ePos.getD (u * k + j) 0 + eNeg.getD (w * k + j) 0
  let rhs := eNeg.getD (u * k + j) 0 + ePos.getD (w * k + j) 0
  let diff := if rhs ≤ lhs then lhs - rhs else rhs - lhs
  let curSum' := stMin cap (curSum + diff * diff)
  if j + 1 = k then
    let val := stMin cap (qNumSq * curSum')
    ((rem - 1, e + 1, 0, k, 0, qNumSq, cap), (tail, head, ePos, eNeg, wOut.set e val))
  else
    ((rem - 1, e, j + 1, k, curSum', qNumSq, cap), (tail, head, ePos, eNeg, wOut))

private noncomputable def stEdgeSqStepReg : VerifiedRegion stEdgeSqStep :=
  verified_moving_action (fun s : StEdgeSqState => stEdgeSqStep s)

private noncomputable def stEdgeSqProbe : CheckedProbe (Countdown.more stEdgeSqRem stEdgeSqFlag) :=
  compile_checked_probe(Countdown.more stEdgeSqRem stEdgeSqFlag)

private def stEdgeSqBound :
    IterationBound (Kernel.call stEdgeSqStep stEdgeSqStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧
    SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧ SizeOK (m + t) s.1.2.2.1 ∧
    SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.1 ∧
    SizeOK m s.1.2.2.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
    SizeOK m s.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hr, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨he, h13⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨hj, h14⟩ := SizeOK.pair_iff.mp h13
    obtain ⟨hk, h15⟩ := SizeOK.pair_iff.mp h14
    obtain ⟨hcs, h16⟩ := SizeOK.pair_iff.mp h15
    obtain ⟨hq, hcap⟩ := SizeOK.pair_iff.mp h16
    obtain ⟨ht, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hh, h23⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨heP, h24⟩ := SizeOK.pair_iff.mp h23
    obtain ⟨heN, hwO⟩ := SizeOK.pair_iff.mp h24
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hcap; omega
    exact ⟨hm, hr.widen (by omega), he.widen (by omega), hj.widen (by omega),
      hk, hcs, hq, hcap, ht, hh, heP, heN, hwO⟩
  step := by
    intro m t s y _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, he, hj, hk, hcs, hq, hcap, ht, hh, heP, heN, hwO⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hev := SizeOK.nat_iff.mp he
    have hjv := SizeOK.nat_iff.mp hj
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold stEdgeSqStep; dsimp only
    set u := s.2.1.getD s.1.2.1 0
    set w := s.2.2.1.getD s.1.2.1 0
    set lhs := s.2.2.2.1.getD (u * s.1.2.2.2.1 + s.1.2.2.1) 0 +
      s.2.2.2.2.1.getD (w * s.1.2.2.2.1 + s.1.2.2.1) 0
    set rhs := s.2.2.2.2.1.getD (u * s.1.2.2.2.1 + s.1.2.2.1) 0 +
      s.2.2.2.1.getD (w * s.1.2.2.2.1 + s.1.2.2.1) 0
    set diff := if rhs ≤ lhs then lhs - rhs else rhs - lhs
    set curSum' := stMin s.1.2.2.2.2.2.2 (s.1.2.2.2.2.1 + diff * diff)
    have hcs_ok : SizeOK m curSum' := by
      dsimp only [curSum']; rw [stMin_eq, SizeOK.nat_iff]
      have := Nat.min_le_left s.1.2.2.2.2.2.2 (s.1.2.2.2.2.1 + diff * diff); omega
    split_ifs with hjk <;> dsimp only
    · have hval_ok : SizeOK m (stMin s.1.2.2.2.2.2.2 (s.1.2.2.2.2.2.1 * curSum')) := by
        rw [stMin_eq, SizeOK.nat_iff]
        have := Nat.min_le_left s.1.2.2.2.2.2.2 (s.1.2.2.2.2.2.1 * curSum'); omega
      have hwO' := stSizeOK_list_set s.1.2.1 hwO hval_ok
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hk, SizeOK.nat_iff.mpr (by omega),
        hq, hcap, ht, hh, heP, heN, hwO'⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hk, hcs_ok, hq, hcap, ht, hh, heP, heN, hwO⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, he, hj, hk, hcs, hq, hcap, ht, hh, heP, heN, hwO⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega), SizeOK.pair_iff.mpr ⟨he.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hj.widen (by omega), SizeOK.pair_iff.mpr ⟨hk.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hcs.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hq.widen (by omega), hcap.widen (by omega)⟩⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨ht.widen (by omega), SizeOK.pair_iff.mpr ⟨hh.widen (by omega),
        SizeOK.pair_iff.mpr ⟨heP.widen (by omega),
          SizeOK.pair_iff.mpr ⟨heN.widen (by omega), hwO.widen (by omega)⟩⟩⟩⟩⟩

private instance : Growth stEdgeSqRem := by unfold stEdgeSqRem; infer_instance

private noncomputable def stEdgeSqLoopReg :
    VerifiedRegion (Countdown.output stEdgeSqRem stEdgeSqFlag stEdgeSqStep) :=
  VerifiedRegion.countdown stEdgeSqRem stEdgeSqFlag stEdgeSqStep stEdgeSqStepReg stEdgeSqProbe
    (fun s _ => by unfold stEdgeSqRem stEdgeSqStep; dsimp only; split_ifs <;> rfl) stEdgeSqBound

/-! ### Stage 3.5: Dual Potential → Vertex Lengths (`stYNumLoopReg`, `stEllSqrtLoopReg`) -/

private def stListMaxStep (z : ℕ × List ℕ) (acc i : ℕ) : ℕ := stMax acc (z.2.getD i 0)
private def stListMaxWork (z : (ℕ × List ℕ) × ℕ) : ℕ := 4 * z.1.1 + 3
private instance : Growth stListMaxWork := by unfold stListMaxWork; infer_instance

private noncomputable def stListMaxFoldReg :
    VerifiedRegion (fun z : (ℕ × List ℕ) × ℕ =>
      (z.1, (List.range z.1.1).foldl (stListMaxStep z.1) z.2)) :=
  verified_bounded(foldPlan (fun u : ℕ × List ℕ => u.1) stListMaxStep,
    stListMaxWork, foldPlan_cost (fun u : ℕ × List ℕ => u.1) stListMaxStep)

/-- State for `m`-step `yNum[head e] := max yNum[head e] (gap e)` loop:
`((rem, e, D_ell, D_phi, cap), (tail, head, wNum, phiPos, phiNeg, yOut))`. -/
private abbrev StYNumState :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def stYNumRem (s : StYNumState) : ℕ := s.1.1
private def stYNumFlag (_s : StYNumState) : ℕ := 0

private def stYNumStep (s : StYNumState) : StYNumState :=
  let rem := s.1.1; let e := s.1.2.1; let D_ell := s.1.2.2.1
  let D_phi := s.1.2.2.2.1; let cap := s.1.2.2.2.2
  let tail := s.2.1; let head := s.2.2.1; let wNum := s.2.2.2.1
  let phiP := s.2.2.2.2.1; let phiN := s.2.2.2.2.2.1; let yOut := s.2.2.2.2.2.2
  let u := tail.getD e 0; let w := head.getD e 0
  let posN := wNum.getD e 0 * D_phi + D_ell * (phiP.getD w 0 + phiN.getD u 0)
  let negN := D_ell * (phiN.getD w 0 + phiP.getD u 0)
  let g := stMin cap (posN - negN)
  let cur := yOut.getD w 0
  ((rem - 1, e + 1, D_ell, D_phi, cap),
   (tail, head, wNum, phiP, phiN, yOut.set w (stMax cur g)))

private noncomputable def stYNumStepReg : VerifiedRegion stYNumStep :=
  verified_moving_action (fun s : StYNumState => stYNumStep s)

private noncomputable def stYNumProbe : CheckedProbe (Countdown.more stYNumRem stYNumFlag) :=
  compile_checked_probe(Countdown.more stYNumRem stYNumFlag)

private def stYNumBound : IterationBound (Kernel.call stYNumStep stYNumStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧
    SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧
    SizeOK m s.1.2.2.1 ∧ SizeOK m s.1.2.2.2.1 ∧ SizeOK m s.1.2.2.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
    SizeOK m s.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2.1 ∧ SizeOK m s.2.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hr, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨he, h13⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨hDe, h14⟩ := SizeOK.pair_iff.mp h13
    obtain ⟨hDp, hcap⟩ := SizeOK.pair_iff.mp h14
    obtain ⟨ht, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨hh, h23⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨hw, h24⟩ := SizeOK.pair_iff.mp h23
    obtain ⟨hpP, h25⟩ := SizeOK.pair_iff.mp h24
    obtain ⟨hpN, hyO⟩ := SizeOK.pair_iff.mp h25
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hcap; omega
    exact ⟨hm, hr.widen (by omega), he.widen (by omega), hDe, hDp, hcap,
      ht, hh, hw, hpP, hpN, hyO⟩
  step := by
    intro m t s y _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, he, hDe, hDp, hcap, ht, hh, hw, hpP, hpN, hyO⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hev := SizeOK.nat_iff.mp he
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold stYNumStep; dsimp only
    set u := s.2.1.getD s.1.2.1 0
    set w := s.2.2.1.getD s.1.2.1 0
    set posN := s.2.2.2.1.getD s.1.2.1 0 * s.1.2.2.2.1 +
      s.1.2.2.1 * (s.2.2.2.2.1.getD w 0 + s.2.2.2.2.2.1.getD u 0)
    set negN := s.1.2.2.1 * (s.2.2.2.2.2.1.getD w 0 + s.2.2.2.2.1.getD u 0)
    set g := stMin s.1.2.2.2.2 (posN - negN)
    have hg_lt : g < m := by
      dsimp only [g]; rw [stMin_eq]; have := Nat.min_le_left s.1.2.2.2.2 (posN - negN); omega
    have hcur_lt : s.2.2.2.2.2.2.getD w 0 < m := by
      by_cases hlt : w < s.2.2.2.2.2.2.length
      · rw [List.getD_eq_getElem _ _ hlt]
        exact (SizeOK.list_iff.mp hyO).2 _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; omega
    have hmx_ok : SizeOK m (stMax (s.2.2.2.2.2.2.getD w 0) g) := by
      rw [stMax_eq, SizeOK.nat_iff]; omega
    have hyO' := stSizeOK_list_set w hyO hmx_ok
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      hDe, hDp, hcap, ht, hh, hw, hpP, hpN, hyO'⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, he, hDe, hDp, hcap, ht, hh, hw, hpP, hpN, hyO⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega), SizeOK.pair_iff.mpr ⟨he.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hDe.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hDp.widen (by omega), hcap.widen (by omega)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨ht.widen (by omega), SizeOK.pair_iff.mpr ⟨hh.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hw.widen (by omega), SizeOK.pair_iff.mpr ⟨hpP.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hpN.widen (by omega), hyO.widen (by omega)⟩⟩⟩⟩⟩⟩

private instance : Growth stYNumRem := by unfold stYNumRem; infer_instance

private noncomputable def stYNumLoopReg :
    VerifiedRegion (Countdown.output stYNumRem stYNumFlag stYNumStep) :=
  VerifiedRegion.countdown stYNumRem stYNumFlag stYNumStep stYNumStepReg stYNumProbe
    (fun _ _ => rfl) stYNumBound

/-- State for `n`-step `ellNum[v] := Nat.sqrt (yNum[v] * factor) + 1` loop:
`((rem, v, factor, cap), (yNumL, ellOut))`. -/
private abbrev StEllState := (ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ)

private def stEllRem (s : StEllState) : ℕ := s.1.1
private def stEllFlag (_s : StEllState) : ℕ := 0

private def stEllStep (s : StEllState) : StEllState :=
  let rem := s.1.1; let v := s.1.2.1; let factor := s.1.2.2.1; let cap := s.1.2.2.2
  let yNumL := s.2.1; let ellOut := s.2.2
  let arg := stMin cap (yNumL.getD v 0 * factor)
  let val := stMin cap (Nat.sqrt arg + 1)
  ((rem - 1, v + 1, factor, cap), (yNumL, ellOut.set v val))

private noncomputable def stEllStepReg : VerifiedRegion stEllStep :=
  ((verified_moving_action (fun s : StEllState =>
      (stMin s.1.2.2.2 (s.2.1.getD s.1.2.1 0 * s.1.2.2.1), s)))
    |>.thenDo (natIntSqrtRegion.first StEllState)
    |>.thenDo (verified_moving_action (fun z : ℕ × StEllState =>
      let sq := z.1; let s := z.2
      let val := stMin s.1.2.2.2 (sq + 1)
      (((s.1.1 - 1, s.1.2.1 + 1, s.1.2.2.1, s.1.2.2.2),
        (s.2.1, s.2.2.set s.1.2.1 val)) : StEllState))))
    |>.congr (fun _ => rfl)

private theorem stEllStepReg_cost (s : StEllState) :
    stEllStepReg.plan.cost s ≤ 5 * (s.1.2.2.2 + 1).log2 + 27 := by
  dsimp only [stEllStepReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set arg := stMin s.1.2.2.2 (s.2.1.getD s.1.2.1 0 * s.1.2.2.1)
  have hsq := natIntSqrtRegion_cost arg
  have harg_le : arg ≤ s.1.2.2.2 := by
    dsimp only [arg]; rw [stMin_eq]; exact Nat.min_le_left _ _
  have hlog_le : (arg + 1).log2 ≤ (s.1.2.2.2 + 1).log2 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  change (1 + natIntSqrtRegion.plan.cost arg) + 1 ≤ _
  omega

private noncomputable def stEllProbe : CheckedProbe (Countdown.more stEllRem stEllFlag) :=
  compile_checked_probe(Countdown.more stEllRem stEllFlag)

private def stEllBound : IterationBound (Kernel.call stEllStep stEllStepReg.plan.cost) where
  cap := Envelope.linear 2
  inv m t s :=
    0 < m ∧
    SizeOK (m + t) s.1.1 ∧ SizeOK (m + t) s.1.2.1 ∧
    SizeOK m s.1.2.2.1 ∧ SizeOK m s.1.2.2.2 ∧
    SizeOK m s.2.1 ∧ SizeOK m s.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨hr, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨hv, h13⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨hf, hcap⟩ := SizeOK.pair_iff.mp h13
    obtain ⟨hy, he⟩ := SizeOK.pair_iff.mp h2
    have hm : 0 < m := by have := SizeOK.nat_iff.mp hcap; omega
    exact ⟨hm, hr.widen (by omega), hv.widen (by omega), hf, hcap, hy, he⟩
  step := by
    intro m t s y _ hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hr, hv, hf, hcap, hy, he⟩ := hst
    have hrv := SizeOK.nat_iff.mp hr
    have hvv := SizeOK.nat_iff.mp hv
    have hcapv := SizeOK.nat_iff.mp hcap
    unfold stEllStep; dsimp only
    have hval_ok : SizeOK m (stMin s.1.2.2.2
        (Nat.sqrt (stMin s.1.2.2.2 (s.2.1.getD s.1.2.1 0 * s.1.2.2.1)) + 1)) := by
      rw [stMin_eq, SizeOK.nat_iff]
      have := Nat.min_le_left s.1.2.2.2
        (Nat.sqrt (stMin s.1.2.2.2 (s.2.1.getD s.1.2.1 0 * s.1.2.2.1)) + 1)
      omega
    have he' := stSizeOK_list_set s.1.2.1 he hval_ok
    exact ⟨hm, SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
      hf, hcap, hy, he'⟩
  fits := by
    intro m t s _ hst
    obtain ⟨_, hr, hv, hf, hcap, hy, he⟩ := hst
    change SizeOK (m + 2 * t) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hr.widen (by omega), SizeOK.pair_iff.mpr ⟨hv.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hf.widen (by omega), hcap.widen (by omega)⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hy.widen (by omega), he.widen (by omega)⟩⟩

private instance : Growth stEllRem := by unfold stEllRem; infer_instance

private noncomputable def stEllLoopReg :
    VerifiedRegion (Countdown.output stEllRem stEllFlag stEllStep) :=
  VerifiedRegion.countdown stEllRem stEllFlag stEllStep stEllStepReg stEllProbe
    (fun _ _ => rfl) stEllBound

private def stScaleWord (z : (ℕ × ℕ) × List ℕ) (i : ℕ) : ℕ := z.1.2 * z.2.getD i 0
private def stScaleWork (z : (ℕ × ℕ) × List ℕ) : ℕ := 3 * z.1.1 + 4
private instance : Growth stScaleWork := by unfold stScaleWork; infer_instance

private noncomputable def stScaleArrReg :
    VerifiedRegion (fun z : (ℕ × ℕ) × List ℕ => (z, (List.range z.1.1).map (stScaleWord z))) :=
  verified_bounded(Algorithm.fillRows (fun z : (ℕ × ℕ) × List ℕ => z.1.1) stScaleWord,
    stScaleWork, fill_cost (fun z : (ℕ × ℕ) × List ℕ => z.1.1) stScaleWord)

/-! ### Loop Specifications & Cost Lemmas for Stages 3.3–3.5 -/

private theorem stCountdown_run_add {σ : Type} (flag : σ → ℕ) (step : σ → σ)
    (h0 : ∀ s, flag s = 0) (a b : ℕ) (s : σ) :
    Countdown.run flag step (a + b) s =
      Countdown.run flag step b (Countdown.run flag step a s) := by
  induction a generalizing s with
  | zero => simp [Countdown.run]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [Countdown.run, h0, ↓reduceIte]
    exact ih (step s)

private theorem stListMaxFold_eq (n : ℕ) (l : List ℕ) :
    (List.range n).foldl (stListMaxStep (n, l)) 0 =
      (List.range n).foldl (fun acc i => max acc (l.getD i 0)) 0 :=
  congrArg (fun f => (List.range n).foldl f 0)
    (funext fun acc => funext fun i => by unfold stListMaxStep; exact stMax_eq _ _)

private theorem stListMaxFold_ge (n : ℕ) (l : List ℕ) (i : ℕ) (hi : i < n) :
    l.getD i 0 ≤ (List.range n).foldl (stListMaxStep (n, l)) 0 := by
  rw [stListMaxFold_eq]
  have hgen : ∀ k : ℕ, i < k →
      l.getD i 0 ≤ (List.range k).foldl (fun acc t => max acc (l.getD t 0)) 0 := by
    intro k; induction k with
    | zero => omega
    | succ k ih =>
      intro hik
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
      · exact (ih hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  exact hgen n hi

private theorem stListMaxFold_le (n : ℕ) (l : List ℕ) (B : ℕ)
    (hB : ∀ i < n, l.getD i 0 ≤ B) :
    (List.range n).foldl (stListMaxStep (n, l)) 0 ≤ B := by
  rw [stListMaxFold_eq]
  have hgen : ∀ k : ℕ, k ≤ n →
      (List.range k).foldl (fun acc t => max acc (l.getD t 0)) 0 ≤ B := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact max_le (ih (by omega)) (hB k (by omega))
  exact hgen n le_rfl

private theorem stEMaxFold_ge (N : ℕ) (eP eN : List ℕ) (i : ℕ) (hi : i < N) :
    eP.getD i 0 ≤ (List.range N).foldl (stEMaxStep (N, eP, eN)) 0 ∧
    eN.getD i 0 ≤ (List.range N).foldl (stEMaxStep (N, eP, eN)) 0 := by
  have heq : (List.range N).foldl (stEMaxStep (N, eP, eN)) 0 =
      (List.range N).foldl (fun acc t => max acc (max (eP.getD t 0) (eN.getD t 0))) 0 :=
    congrArg (fun f => (List.range N).foldl f 0)
      (funext fun acc => funext fun t => by unfold stEMaxStep; rw [stMax_eq, stMax_eq])
  rw [heq]
  have hgen : ∀ k : ℕ, i < k →
      max (eP.getD i 0) (eN.getD i 0) ≤
        (List.range k).foldl (fun acc t => max acc (max (eP.getD t 0) (eN.getD t 0))) 0 := by
    intro k; induction k with
    | zero => omega
    | succ k ih =>
      intro hik
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
      · exact (ih hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  have h := hgen N hi
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

private theorem stEMaxFold_le (N : ℕ) (eP eN : List ℕ) (B : ℕ)
    (hB : ∀ i < N, eP.getD i 0 ≤ B ∧ eN.getD i 0 ≤ B) :
    (List.range N).foldl (stEMaxStep (N, eP, eN)) 0 ≤ B := by
  have heq : (List.range N).foldl (stEMaxStep (N, eP, eN)) 0 =
      (List.range N).foldl (fun acc t => max acc (max (eP.getD t 0) (eN.getD t 0))) 0 :=
    congrArg (fun f => (List.range N).foldl f 0)
      (funext fun acc => funext fun t => by unfold stEMaxStep; rw [stMax_eq, stMax_eq])
  rw [heq]
  have hgen : ∀ k : ℕ, k ≤ N →
      (List.range k).foldl (fun acc t => max acc (max (eP.getD t 0) (eN.getD t 0))) 0 ≤ B := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkN
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact max_le (ih (by omega)) (max_le (hB k (by omega)).1 (hB k (by omega)).2)
  exact hgen N le_rfl

private theorem stCentEqFold_eq_one_iff (k : ℕ) (sP sN : List ℕ) :
    (List.range k).foldl (stCentEqStep (k, sP, sN)) 1 = 1 ↔
      ∀ j < k, sP.getD j 0 = sN.getD j 0 := by
  have hgen : ∀ r : ℕ,
      (List.range r).foldl (stCentEqStep (k, sP, sN)) 1 = 1 ↔
        ∀ j < r, sP.getD j 0 = sN.getD j 0 := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range r).foldl (stCentEqStep (k, sP, sN)) 1
      constructor
      · intro h1
        have hprev : acc = 1 := by
          by_contra hne; unfold stCentEqStep at h1; dsimp only at h1; rw [if_neg hne] at h1; omega
        rw [hprev] at h1; unfold stCentEqStep at h1; dsimp only at h1; rw [if_pos rfl] at h1
        have hr : sP.getD r 0 = sN.getD r 0 := by
          by_contra hne; rw [if_neg hne] at h1; omega
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact (ih.mp hprev) j hlt
        · exact hr
      · intro hall
        have hprev := ih.mpr fun j hj => hall j (Nat.lt_succ_of_lt hj)
        have hr := hall r (Nat.lt_succ_self r)
        rw [hprev]; unfold stCentEqStep; dsimp only; split_ifs <;> simp_all
  exact hgen k

/-- Exact specification of `stCentLoopReg`: after `n * k` steps with `cap ≥ n * eMax`,
`sumPos[j] = ∑ v : Fin n, ePos[v * k + j]` and `sumNeg[j] = ∑ v : Fin n, eNeg[v * k + j]`. -/
private theorem stCentLoop_spec (n k cap : ℕ) (hk : 1 ≤ k) (eP eN : List ℕ)
    (hcapP : ∀ j : Fin k, (∑ v : Fin n, eP.getD (v.val * k + j.val) 0) ≤ cap)
    (hcapN : ∀ j : Fin k, (∑ v : Fin n, eN.getD (v.val * k + j.val) 0) ≤ cap) :
    let out := Countdown.output stCentRem stCentFlag stCentStep
      ((n * k, 0, 0, k, cap), (eP, eN, (List.range k).map (stZeroWord k),
        (List.range k).map (stZeroWord k)))
    ∀ j : Fin k,
      out.2.2.2.1.getD j.val 0 = (∑ v : Fin n, eP.getD (v.val * k + j.val) 0) ∧
      out.2.2.2.2.getD j.val 0 = (∑ v : Fin n, eN.getD (v.val * k + j.val) 0) := by
  intro out
  set s0 : StCentState := ((n * k, 0, 0, k, cap),
    (eP, eN, (List.range k).map (stZeroWord k), (List.range k).map (stZeroWord k)))
  have hinv : ∀ (t : ℕ), t ≤ n * k →
      let s := Countdown.run stCentFlag stCentStep t s0
      s.1.1 = n * k - t ∧ s.1.2.1 = t ∧ s.1.2.2.1 = t % k ∧
      s.1.2.2.2.1 = k ∧ s.1.2.2.2.2 = cap ∧
      s.2.1 = eP ∧ s.2.2.1 = eN ∧
      s.2.2.2.1.length = k ∧ s.2.2.2.2.length = k ∧
      (∀ j : Fin k,
        s.2.2.2.1.getD j.val 0 =
          ∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val * k + j.val < t),
            eP.getD (v.val * k + j.val) 0) ∧
      (∀ j : Fin k,
        s.2.2.2.2.getD j.val 0 =
          ∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val * k + j.val < t),
            eN.getD (v.val * k + j.val) 0) := by
    intro t; induction t with
    | zero =>
      intro _
      refine ⟨by simp [Countdown.run, s0], rfl, by simp [Countdown.run, s0], rfl, rfl, rfl, rfl,
        by simp [Countdown.run, s0], by simp [Countdown.run, s0], fun j => ?_, fun j => ?_⟩
      · dsimp only [Countdown.run, s0]
        rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]; simp [stZeroWord]
      · dsimp only [Countdown.run, s0]
        rw [List.getD_eq_getElem _ _ (by simp [j.isLt])]; simp [stZeroWord]
    | succ t ih =>
      intro ht
      obtain ⟨hr, hi, hj, hk', hc', heP', heN', hlP, hlN, hP, hN⟩ := ih (by omega)
      have hstep : Countdown.run stCentFlag stCentStep (t + 1) s0 =
          stCentStep (Countdown.run stCentFlag stCentStep t s0) := by
        rw [stCountdown_run_add stCentFlag stCentStep (fun _ => rfl) t 1 s0]
        simp [Countdown.run, stCentFlag]
      set s := Countdown.run stCentFlag stCentStep t s0
      dsimp only
      rw [hstep]; unfold stCentStep; dsimp only
      rw [hr, hi, hj, hk', hc', heP', heN']
      have hmod_step : (if t % k + 1 = k then 0 else t % k + 1) = (t + 1) % k := by
        have hlt : t % k < k := Nat.mod_lt t (by omega)
        split_ifs with heq
        · have hdvd : k ∣ t + 1 := by
            have hdm := Nat.div_add_mod t k
            refine ⟨t / k + 1, ?_⟩
            have hmul : k * (t / k + 1) = k * (t / k) + k := by ring
            omega
          exact (Nat.mod_eq_zero_of_dvd hdvd).symm
        · have hlt2 : t % k + 1 < k := by omega
          have h1 : t + 1 = k * (t / k) + (t % k + 1) := by have := Nat.div_add_mod t k; omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
      have hv0_lt : t / k < n := by
        have := Nat.div_mul_le_self t k; nlinarith
      let v0 : Fin n := ⟨t / k, hv0_lt⟩
      let j0 : Fin k := ⟨t % k, Nat.mod_lt t (by omega)⟩
      have ht_eq : v0.val * k + j0.val = t := by
        dsimp only [v0, j0]; have := Nat.div_add_mod t k; linarith
      have hP_le : s.2.2.2.1.getD j0.val 0 + eP.getD t 0 ≤ cap := by
        rw [hP j0, add_comm]
        have hnot : v0 ∉ Finset.univ.filter (fun v : Fin n => v.val * k + j0.val < t) := by
          simp [ht_eq]
        have ht' : eP.getD t 0 = eP.getD (v0.val * k + j0.val) 0 := by rw [ht_eq]
        rw [ht', ← Finset.sum_insert (f := fun v : Fin n => eP.getD (v.val * k + j0.val) 0) hnot]
        exact (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (hcapP j0)
      have hN_le : s.2.2.2.2.getD j0.val 0 + eN.getD t 0 ≤ cap := by
        rw [hN j0, add_comm]
        have hnot : v0 ∉ Finset.univ.filter (fun v : Fin n => v.val * k + j0.val < t) := by
          simp [ht_eq]
        have ht' : eN.getD t 0 = eN.getD (v0.val * k + j0.val) 0 := by rw [ht_eq]
        rw [ht', ← Finset.sum_insert (f := fun v : Fin n => eN.getD (v.val * k + j0.val) 0) hnot]
        exact (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (hcapN j0)
      refine ⟨by omega, rfl, hmod_step, rfl, rfl, rfl, rfl, by simp [hlP], by simp [hlN],
        fun j => ?_, fun j => ?_⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hlP, j.isLt]), List.getElem_set]
        by_cases hjeq : t % k = j.val
        · rw [if_pos hjeq, stMin_eq, Nat.min_eq_right (by convert hP_le)]
          have hjeq' : j0 = j := Fin.ext hjeq
          subst hjeq'
          rw [hP j0]
          have hfilt : Finset.univ.filter (fun v : Fin n => v.val * k + j0.val < t + 1) =
              insert v0 (Finset.univ.filter (fun v : Fin n => v.val * k + j0.val < t)) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hlt
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
              · exact Or.inr hlt'
              · left; apply Fin.ext; dsimp only [v0]
                have hdiv := congrArg (fun x => x / k) heq
                rw [Nat.mul_comm v.val k, Nat.mul_add_div (by omega),
                  Nat.div_eq_of_lt j0.isLt, add_zero] at hdiv
                exact hdiv
            · rintro (rfl | hlt') <;> omega
          have hnot : v0 ∉ Finset.univ.filter (fun v : Fin n => v.val * k + j0.val < t) := by
            simp [ht_eq]
          rw [hfilt, Finset.sum_insert hnot, add_comm, ht_eq]
        · rw [if_neg hjeq, ← List.getD_eq_getElem _ _ (by omega), hP j]
          congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hlt; omega
          · intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact hlt'
            · exfalso; apply hjeq
              have hmod := congrArg (fun x => x % k) heq
              rw [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at hmod
              exact hmod.symm
      · rw [List.getD_eq_getElem _ _ (by simp [hlN, j.isLt]), List.getElem_set]
        by_cases hjeq : t % k = j.val
        · rw [if_pos hjeq, stMin_eq, Nat.min_eq_right (by convert hN_le)]
          have hjeq' : j0 = j := Fin.ext hjeq
          subst hjeq'
          rw [hN j0]
          have hfilt : Finset.univ.filter (fun v : Fin n => v.val * k + j0.val < t + 1) =
              insert v0 (Finset.univ.filter (fun v : Fin n => v.val * k + j0.val < t)) := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hlt
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
              · exact Or.inr hlt'
              · left; apply Fin.ext; dsimp only [v0]
                have hdiv := congrArg (fun x => x / k) heq
                rw [Nat.mul_comm v.val k, Nat.mul_add_div (by omega),
                  Nat.div_eq_of_lt j0.isLt, add_zero] at hdiv
                exact hdiv
            · rintro (rfl | hlt') <;> omega
          have hnot : v0 ∉ Finset.univ.filter (fun v : Fin n => v.val * k + j0.val < t) := by
            simp [ht_eq]
          rw [hfilt, Finset.sum_insert hnot, add_comm, ht_eq]
        · rw [if_neg hjeq, ← List.getD_eq_getElem _ _ (by omega), hN j]
          congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hlt; omega
          · intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact hlt'
            · exfalso; apply hjeq
              have hmod := congrArg (fun x => x % k) heq
              rw [Nat.mul_comm v.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt] at hmod
              exact hmod.symm
  have hfin := hinv (n * k) le_rfl
  intro j
  have hall_lt : Finset.univ.filter (fun v : Fin n => v.val * k + j.val < n * k) = Finset.univ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have h1 : (v.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k v.isLt
    have h2 : (v.val + 1) * k = v.val * k + k := by ring
    omega
  have hP' := hfin.2.2.2.2.2.2.2.2.2.1 j
  have hN' := hfin.2.2.2.2.2.2.2.2.2.2 j
  rw [hall_lt] at hP' hN'
  exact ⟨hP', hN'⟩

/-- Exact specification of `stNormLoopReg`: computes `normNum = ∑_v vSq[v]` and
`vSqMax = max_v vSq[v]` where `vSq[v] = ∑_j |ePos[v, j] - eNeg[v, j]|²`. -/
private theorem stNormLoop_spec (n k cap : ℕ) (hk : 1 ≤ k) (eP eN : List ℕ)
    (vSq : Fin n → ℕ)
    (hvSq : ∀ v : Fin n, vSq v = ∑ j : Fin k,
      let p := eP.getD (v.val * k + j.val) 0
      let q := eN.getD (v.val * k + j.val) 0
      let d := if q ≤ p then p - q else q - p
      d * d)
    (hcap : (∑ v : Fin n, vSq v) ≤ cap) :
    let out := Countdown.output stNormRem stNormFlag stNormStep
      ((n * k, 0, 0, k), (0, 0, 0, cap), (eP, eN))
    out.2.1.2.1 = (∑ v : Fin n, vSq v) ∧
    out.2.1.2.2.1 = Finset.univ.sup vSq := by
  let cell (v j : ℕ) : ℕ :=
    let p := eP.getD (v * k + j) 0; let q := eN.getD (v * k + j) 0
    let d := if q ≤ p then p - q else q - p; d * d
  have hrow : ∀ (v r : ℕ) (hv : v < n) (hr : r ≤ k) (nn vm : ℕ)
      (hnn : nn + vSq ⟨v, hv⟩ ≤ cap),
      let s0 : StNormState := ((n * k - v * k, v * k, 0, k), (0, nn, vm, cap), (eP, eN))
      let sr := Countdown.run stNormFlag stNormStep r s0
      (r < k → sr = ((n * k - (v * k + r), v * k + r, r, k),
        ((∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), cell v j.val), nn, vm, cap),
        (eP, eN))) ∧
      (r = k → sr = ((n * k - (v + 1) * k, (v + 1) * k, 0, k),
        (0, nn + vSq ⟨v, hv⟩, max vm (vSq ⟨v, hv⟩), cap), (eP, eN))) := by
    intro v r hv hr nn vm hnn
    induction r with
    | zero =>
      refine ⟨fun _ => by simp [Countdown.run], fun h0 => by omega⟩
    | succ r ih =>
      have hprev := (ih (by omega)).1 (by omega)
      have hstep : Countdown.run stNormFlag stNormStep (r + 1)
          ((n * k - v * k, v * k, 0, k), (0, nn, vm, cap), (eP, eN)) =
          stNormStep (Countdown.run stNormFlag stNormStep r
            ((n * k - v * k, v * k, 0, k), (0, nn, vm, cap), (eP, eN))) := by
        rw [stCountdown_run_add stNormFlag stNormStep (fun _ => rfl) r 1]
        simp [Countdown.run, stNormFlag]
      dsimp only
      rw [hstep, hprev]; unfold stNormStep; dsimp only
      let jr : Fin k := ⟨r, by omega⟩
      have hfilt : Finset.univ.filter (fun j : Fin k => j.val < r + 1) =
          insert jr (Finset.univ.filter (fun j : Fin k => j.val < r)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inr hlt'
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt')
          · simp [jr]
          · omega
      have hnot : jr ∉ Finset.univ.filter (fun j : Fin k => j.val < r) := by simp [jr]
      have hsum_add : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), cell v j.val) +
            cell v r =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r + 1), cell v j.val := by
        rw [hfilt, Finset.sum_insert hnot, add_comm]
      have hsum_le_vSq : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r + 1), cell v j.val) ≤
          vSq ⟨v, hv⟩ := by
        rw [hvSq ⟨v, hv⟩]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hcur_eq : stMin cap
          ((∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), cell v j.val) +
          cell v r) = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r + 1), cell v j.val := by
        rw [hsum_add, stMin_eq, Nat.min_eq_right (by omega)]
      have hcur_eq' : stMin cap
          ((∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), cell v j.val) +
            (if eN.getD (v * k + r) 0 ≤ eP.getD (v * k + r) 0 then
                eP.getD (v * k + r) 0 - eN.getD (v * k + r) 0
              else eN.getD (v * k + r) 0 - eP.getD (v * k + r) 0) *
            (if eN.getD (v * k + r) 0 ≤ eP.getD (v * k + r) 0 then
                eP.getD (v * k + r) 0 - eN.getD (v * k + r) 0
              else eN.getD (v * k + r) 0 - eP.getD (v * k + r) 0)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r + 1), cell v j.val := hcur_eq
      constructor
      · intro hlt
        rw [if_neg (by omega), hcur_eq']
        refine Prod.ext (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl)) rfl
      · intro heq
        rw [if_pos heq, hcur_eq']
        have hall : Finset.univ.filter (fun j : Fin k => j.val < r + 1) = Finset.univ := by
          ext j; simp [heq]
        rw [hall]
        have hfull : (∑ j : Fin k, cell v j.val) = vSq ⟨v, hv⟩ := (hvSq ⟨v, hv⟩).symm
        rw [hfull, stMin_eq, Nat.min_eq_right hnn, stMax_eq]
        have hvk : (v + 1) * k = v * k + k := by ring
        refine Prod.ext (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl)) rfl
  have houter : ∀ v : ℕ, v ≤ n →
      Countdown.run stNormFlag stNormStep (v * k) ((n * k, 0, 0, k), (0, 0, 0, cap), (eP, eN)) =
        ((n * k - v * k, v * k, 0, k),
          (0, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < v), vSq i,
            (Finset.univ.filter (fun i : Fin n => i.val < v)).sup vSq, cap), (eP, eN)) := by
    intro v; induction v with
    | zero => intro _; simp [Countdown.run]
    | succ v ih =>
      intro hv
      have hadd : (v + 1) * k = v * k + k := by ring
      rw [hadd, stCountdown_run_add stNormFlag stNormStep (fun _ => rfl) (v * k) k, ih (by omega)]
      let vf : Fin n := ⟨v, by omega⟩
      have hnot : vf ∉ Finset.univ.filter (fun i : Fin n => i.val < v) := by simp [vf]
      have hfilt : Finset.univ.filter (fun i : Fin n => i.val < v + 1) =
          insert vf (Finset.univ.filter (fun i : Fin n => i.val < v)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inr hlt'
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt') <;> simp [vf]; omega
      have hnn : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < v), vSq i) + vSq vf ≤ cap := by
        rw [add_comm, ← Finset.sum_insert hnot]
        exact (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hcap
      have hstep := (hrow v k (by omega) le_rfl
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < v), vSq i)
        ((Finset.univ.filter (fun i : Fin n => i.val < v)).sup vSq) hnn).2 rfl
      rw [hstep, hfilt, Finset.sum_insert hnot, Finset.sup_insert]
      refine Prod.ext (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl))
        (Prod.ext (Prod.ext rfl (Prod.ext (add_comm _ _) (Prod.ext (max_comm _ _) rfl))) rfl)
  have hfin := houter n le_rfl
  have hall : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  change (Countdown.run stNormFlag stNormStep (n * k) _).2.1.2.1 = _ ∧
    (Countdown.run stNormFlag stNormStep (n * k) _).2.1.2.2.1 = _
  rw [hfin, hall]
  exact ⟨rfl, rfl⟩

/-- Exact specification of `stEdgeSqLoopReg`: computes `wOut[e] = qNum² * ∑_j |diff(e, j)|²`. -/
private theorem stEdgeSqLoop_spec (m k qNumSq cap : ℕ) (hk : 1 ≤ k)
    (tailL headL eP eN : List ℕ)
    (wVal : Fin m → ℕ)
    (hwVal : ∀ e : Fin m, wVal e = qNumSq * ∑ j : Fin k,
      let u := tailL.getD e.val 0; let w := headL.getD e.val 0
      let lhs := eP.getD (u * k + j.val) 0 + eN.getD (w * k + j.val) 0
      let rhs := eN.getD (u * k + j.val) 0 + eP.getD (w * k + j.val) 0
      let d := if rhs ≤ lhs then lhs - rhs else rhs - lhs
      d * d)
    (hcap_raw : ∀ e : Fin m, (∑ j : Fin k,
      let u := tailL.getD e.val 0; let w := headL.getD e.val 0
      let lhs := eP.getD (u * k + j.val) 0 + eN.getD (w * k + j.val) 0
      let rhs := eN.getD (u * k + j.val) 0 + eP.getD (w * k + j.val) 0
      let d := if rhs ≤ lhs then lhs - rhs else rhs - lhs
      d * d) ≤ cap)
    (hcap_w : ∀ e : Fin m, wVal e ≤ cap) :
    let out := Countdown.output stEdgeSqRem stEdgeSqFlag stEdgeSqStep
      ((m * k, 0, 0, k, 0, qNumSq, cap),
        (tailL, headL, eP, eN, (List.range m).map (stZeroWord m)))
    out.2.2.2.2.2 = List.ofFn wVal := by
  let cell (e j : ℕ) : ℕ :=
    let u := tailL.getD e 0; let w := headL.getD e 0
    let lhs := eP.getD (u * k + j) 0 + eN.getD (w * k + j) 0
    let rhs := eN.getD (u * k + j) 0 + eP.getD (w * k + j) 0
    let d := if rhs ≤ lhs then lhs - rhs else rhs - lhs; d * d
  have hrow : ∀ (e r : ℕ) (he : e < m) (hr : r ≤ k) (wOut : List ℕ),
      let s0 : StEdgeSqState :=
        ((m * k - e * k, e, 0, k, 0, qNumSq, cap), (tailL, headL, eP, eN, wOut))
      let sr := Countdown.run stEdgeSqFlag stEdgeSqStep r s0
      (r < k → sr = ((m * k - (e * k + r), e, r, k,
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), cell e j.val), qNumSq, cap),
        (tailL, headL, eP, eN, wOut))) ∧
      (r = k → sr = ((m * k - (e + 1) * k, e + 1, 0, k, 0, qNumSq, cap),
        (tailL, headL, eP, eN, wOut.set e (wVal ⟨e, he⟩)))) := by
    intro e r he hr wOut
    induction r with
    | zero => refine ⟨fun _ => by simp [Countdown.run], fun h0 => by omega⟩
    | succ r ih =>
      have hprev := (ih (by omega)).1 (by omega)
      have hstep : Countdown.run stEdgeSqFlag stEdgeSqStep (r + 1)
          ((m * k - e * k, e, 0, k, 0, qNumSq, cap), (tailL, headL, eP, eN, wOut)) =
          stEdgeSqStep (Countdown.run stEdgeSqFlag stEdgeSqStep r
            ((m * k - e * k, e, 0, k, 0, qNumSq, cap), (tailL, headL, eP, eN, wOut))) := by
        rw [stCountdown_run_add stEdgeSqFlag stEdgeSqStep (fun _ => rfl) r 1]
        simp [Countdown.run, stEdgeSqFlag]
      dsimp only
      rw [hstep, hprev]; unfold stEdgeSqStep; dsimp only
      let jr : Fin k := ⟨r, by omega⟩
      have hfilt : Finset.univ.filter (fun j : Fin k => j.val < r + 1) =
          insert jr (Finset.univ.filter (fun j : Fin k => j.val < r)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt; rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inr hlt'
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt')
          · simp [jr]
          · omega
      have hnot : jr ∉ Finset.univ.filter (fun j : Fin k => j.val < r) := by simp [jr]
      have hsum_add : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), cell e j.val) +
            cell e r =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r + 1), cell e j.val := by
        rw [hfilt, Finset.sum_insert hnot, add_comm]
      have hsum_le : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r + 1), cell e j.val) ≤
          cap :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (hcap_raw ⟨e, he⟩)
      have hcur_eq : stMin cap
          ((∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), cell e j.val) +
          cell e r) = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r + 1), cell e j.val := by
        rw [hsum_add, stMin_eq, Nat.min_eq_right hsum_le]
      have hcur_eq' : stMin cap
          ((∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), cell e j.val) +
            cell e r) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r + 1), cell e j.val := hcur_eq
      constructor
      · intro hlt
        rw [if_neg (by omega)]
        change ((m * k - (e * k + r) - 1, e, r + 1, k,
            stMin cap ((∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), cell e j.val) +
              cell e r), qNumSq, cap), _) = _
        rw [hcur_eq']
        refine Prod.ext (Prod.ext (by dsimp only; omega) rfl) rfl
      · intro heq
        rw [if_pos heq]
        change ((m * k - (e * k + r) - 1, e + 1, 0, k, 0, qNumSq, cap),
            (tailL, headL, eP, eN, wOut.set e (stMin cap (qNumSq *
              stMin cap ((∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < r), cell e j.val) +
                cell e r))))) = _
        rw [hcur_eq']
        have hall : Finset.univ.filter (fun j : Fin k => j.val < r + 1) = Finset.univ := by
          ext j; simp [heq]
        rw [hall]
        have hfull : qNumSq * (∑ j : Fin k, cell e j.val) = wVal ⟨e, he⟩ := (hwVal ⟨e, he⟩).symm
        rw [hfull, stMin_eq, Nat.min_eq_right (hcap_w ⟨e, he⟩)]
        have hek : (e + 1) * k = e * k + k := by ring
        refine Prod.ext (Prod.ext (by dsimp only; omega) rfl) rfl
  set s0E : StEdgeSqState := ((m * k, 0, 0, k, 0, qNumSq, cap),
    (tailL, headL, eP, eN, (List.range m).map (stZeroWord m)))
  have houter : ∀ e : ℕ, e ≤ m →
      let s := Countdown.run stEdgeSqFlag stEdgeSqStep (e * k) s0E
      s.1 = (m * k - e * k, e, 0, k, 0, qNumSq, cap) ∧
      s.2.1 = tailL ∧ s.2.2.1 = headL ∧ s.2.2.2.1 = eP ∧ s.2.2.2.2.1 = eN ∧
      s.2.2.2.2.2.length = m ∧
      (∀ i : Fin m, i.val < e → s.2.2.2.2.2.getD i.val 0 = wVal i) := by
    intro e; induction e with
    | zero =>
      intro _
      simp [Countdown.run, s0E]
    | succ e ih =>
      intro he
      obtain ⟨h1, ht, hh, heP, heN, hlen, hget⟩ := ih (by omega)
      have hadd : (e + 1) * k = e * k + k := by ring
      set sPrev := Countdown.run stEdgeSqFlag stEdgeSqStep (e * k) s0E
      have hsPrev_eq : sPrev =
          ((m * k - e * k, e, 0, k, 0, qNumSq, cap), (tailL, headL, eP, eN, sPrev.2.2.2.2.2)) :=
        Prod.ext h1 (Prod.ext ht (Prod.ext hh (Prod.ext heP (Prod.ext heN rfl))))
      have hsNext : Countdown.run stEdgeSqFlag stEdgeSqStep ((e + 1) * k) s0E =
          ((m * k - (e + 1) * k, e + 1, 0, k, 0, qNumSq, cap),
            (tailL, headL, eP, eN, sPrev.2.2.2.2.2.set e (wVal ⟨e, by omega⟩))) := by
        rw [hadd, stCountdown_run_add stEdgeSqFlag stEdgeSqStep (fun _ => rfl) (e * k) k s0E]
        change Countdown.run stEdgeSqFlag stEdgeSqStep k sPrev = _
        rw [hsPrev_eq, ← hadd]
        exact (hrow e k (by omega) le_rfl sPrev.2.2.2.2.2).2 rfl
      dsimp only
      rw [hsNext]
      refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [hlen], fun i hi => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hlen, i.isLt]), List.getElem_set]
      by_cases hie : e = i.val
      · rw [if_pos hie]; congr 1; exact Fin.ext hie
      · rw [if_neg hie, ← List.getD_eq_getElem _ _ (by omega)]; exact hget i (by omega)
  have hfin := houter m le_rfl
  change (Countdown.run stEdgeSqFlag stEdgeSqStep (m * k) _).2.2.2.2.2 = List.ofFn wVal
  apply List.ext_getElem (by rw [hfin.2.2.2.2.2.1, List.length_ofFn])
  intro i hi1 _
  have him : i < m := by simpa [hfin.2.2.2.2.2.1] using hi1
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ _ hi1]
  exact hfin.2.2.2.2.2.2 ⟨i, him⟩ him

/-- Exact specification of `stYNumLoopReg`: computes
`yOut[v] = (Finset.univ.filter fun e => head e = v).sup gap`. -/
private theorem stYNumLoop_spec {n m : ℕ} (tail head : Fin m → Fin n)
    (D_ell D_phi cap : ℕ) (wNumL phiPL phiNL : List ℕ)
    (gap : Fin m → ℕ)
    (hgap : ∀ e : Fin m, gap e =
      (wNumL.getD e.val 0 * D_phi +
        D_ell * (phiPL.getD (head e).val 0 + phiNL.getD (tail e).val 0)) -
      (D_ell * (phiNL.getD (head e).val 0 + phiPL.getD (tail e).val 0)))
    (hcap : ∀ e : Fin m, gap e ≤ cap) :
    let out := Countdown.output stYNumRem stYNumFlag stYNumStep
      ((m, 0, D_ell, D_phi, cap),
        (List.ofFn (fun e => (tail e).val), List.ofFn (fun e => (head e).val),
          wNumL, phiPL, phiNL, (List.range n).map (stZeroWord n)))
    ∀ v : Fin n,
      out.2.2.2.2.2.2.getD v.val 0 = (Finset.univ.filter fun e : Fin m => head e = v).sup gap := by
  intro out
  set tL := List.ofFn (fun e : Fin m => (tail e).val)
  set hL := List.ofFn (fun e : Fin m => (head e).val)
  set s0 : StYNumState := ((m, 0, D_ell, D_phi, cap),
    (tL, hL, wNumL, phiPL, phiNL, (List.range n).map (stZeroWord n)))
  have hinv : ∀ k : ℕ, k ≤ m →
      let s := Countdown.run stYNumFlag stYNumStep k s0
      s.1 = (m - k, k, D_ell, D_phi, cap) ∧
      s.2.1 = tL ∧ s.2.2.1 = hL ∧ s.2.2.2.1 = wNumL ∧
      s.2.2.2.2.1 = phiPL ∧ s.2.2.2.2.2.1 = phiNL ∧
      s.2.2.2.2.2.2.length = n ∧
      (∀ v : Fin n, s.2.2.2.2.2.2.getD v.val 0 =
        (Finset.univ.filter fun e : Fin m => e.val < k ∧ head e = v).sup gap) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨by simp [Countdown.run, s0], rfl, rfl, rfl, rfl, rfl, by simp [Countdown.run, s0],
        fun v => ?_⟩
      dsimp only [Countdown.run, s0]
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt])]; simp [stZeroWord]
    | succ k ih =>
      intro hk
      obtain ⟨h1, ht, hh, hw, hpP, hpN, hlen, hget⟩ := ih (by omega)
      have hstep : Countdown.run stYNumFlag stYNumStep (k + 1) s0 =
          stYNumStep (Countdown.run stYNumFlag stYNumStep k s0) := by
        rw [stCountdown_run_add stYNumFlag stYNumStep (fun _ => rfl) k 1 s0]
        simp [Countdown.run, stYNumFlag]
      set sPrev := Countdown.run stYNumFlag stYNumStep k s0
      dsimp only; rw [hstep]; unfold stYNumStep; dsimp only
      rw [h1, ht, hh, hw, hpP, hpN]; dsimp only
      let ek : Fin m := ⟨k, by omega⟩
      have ht_k : tL.getD k 0 = (tail ek).val := by
        rw [List.getD_eq_getElem _ _ (by simp [tL]; omega)]; simp [tL, ek]
      have hh_k : hL.getD k 0 = (head ek).val := by
        rw [List.getD_eq_getElem _ _ (by simp [hL]; omega)]; simp [hL, ek]
      rw [ht_k, hh_k]
      have hg_eq : stMin cap
          ((wNumL.getD k 0 * D_phi +
              D_ell * (phiPL.getD (head ek).val 0 + phiNL.getD (tail ek).val 0)) -
           D_ell * (phiNL.getD (head ek).val 0 + phiPL.getD (tail ek).val 0)) = gap ek := by
        rw [← hgap ek, stMin_eq, Nat.min_eq_right (hcap ek)]
      refine ⟨Prod.ext (by omega) rfl, rfl, rfl, rfl, rfl, rfl, by simp [hlen], fun v => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hlen, v.isLt]), List.getElem_set]
      by_cases hveq : (head ek).val = v.val
      · rw [if_pos hveq, stMax_eq, hg_eq, hveq, hget v]
        have hheq : head ek = v := Fin.ext hveq
        have hfilt : Finset.univ.filter (fun e : Fin m => e.val < k + 1 ∧ head e = v) =
            insert ek (Finset.univ.filter (fun e : Fin m => e.val < k ∧ head e = v)) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hhv⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inr ⟨hlt', hhv⟩
            · exact Or.inl (Fin.ext heq)
          · rintro (rfl | ⟨hlt', hhv⟩)
            · exact ⟨Nat.lt_succ_self k, hheq⟩
            · exact ⟨Nat.lt_succ_of_lt hlt', hhv⟩
        rw [hfilt, Finset.sup_insert, max_comm]
      · rw [if_neg hveq, ← List.getD_eq_getElem _ _ (by omega), hget v]
        congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hhv⟩; exact ⟨Nat.lt_succ_of_lt hlt, hhv⟩
        · rintro ⟨hlt, hhv⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact ⟨hlt', hhv⟩
          · exfalso; apply hveq; have he_eq : e = ek := Fin.ext heq; rw [← he_eq, hhv]
  have hfin := hinv m le_rfl
  intro v
  have hall : (Finset.univ.filter fun e : Fin m => e.val < m ∧ head e = v) =
      Finset.univ.filter fun e : Fin m => head e = v := by ext e; simp
  have h := hfin.2.2.2.2.2.2.2 v
  rwa [hall] at h

/-- Exact specification of `stEllLoopReg`: computes
`ellOut[v] = Nat.sqrt (yNumL[v] * factor) + 1`. -/
private theorem stEllLoop_spec (n factor cap : ℕ) (yNumL : List ℕ)
    (hcap : ∀ v : Fin n, yNumL.getD v.val 0 * factor ≤ cap ∧
      Nat.sqrt (yNumL.getD v.val 0 * factor) + 1 ≤ cap) :
    let out := Countdown.output stEllRem stEllFlag stEllStep
      ((n, 0, factor, cap), (yNumL, (List.range n).map (stZeroWord n)))
    out.2.2 = List.ofFn (fun v : Fin n => Nat.sqrt (yNumL.getD v.val 0 * factor) + 1) := by
  set s0 : StEllState := ((n, 0, factor, cap), (yNumL, (List.range n).map (stZeroWord n)))
  have hinv : ∀ k : ℕ, k ≤ n →
      let s := Countdown.run stEllFlag stEllStep k s0
      s.1 = (n - k, k, factor, cap) ∧ s.2.1 = yNumL ∧ s.2.2.length = n ∧
      (∀ v : Fin n, v.val < k →
        s.2.2.getD v.val 0 = Nat.sqrt (yNumL.getD v.val 0 * factor) + 1) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨by simp [Countdown.run, s0], rfl, by simp [Countdown.run, s0], fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, hy, hlen, hget⟩ := ih (by omega)
      have hstep : Countdown.run stEllFlag stEllStep (k + 1) s0 =
          stEllStep (Countdown.run stEllFlag stEllStep k s0) := by
        rw [stCountdown_run_add stEllFlag stEllStep (fun _ => rfl) k 1 s0]
        simp [Countdown.run, stEllFlag]
      set sPrev := Countdown.run stEllFlag stEllStep k s0
      dsimp only; rw [hstep]; unfold stEllStep; dsimp only
      rw [h1, hy]; dsimp only
      let vk : Fin n := ⟨k, by omega⟩
      have h1_eq : stMin cap (yNumL.getD k 0 * factor) = yNumL.getD k 0 * factor := by
        rw [stMin_eq, Nat.min_eq_right (hcap vk).1]
      have h2_eq : stMin cap (Nat.sqrt (stMin cap (yNumL.getD k 0 * factor)) + 1) =
          Nat.sqrt (yNumL.getD k 0 * factor) + 1 := by
        rw [h1_eq, stMin_eq, Nat.min_eq_right (hcap vk).2]
      refine ⟨Prod.ext (by omega) rfl, rfl, by simp [hlen], fun v hv => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hlen, v.isLt]), List.getElem_set]
      by_cases hvk : k = v.val
      · rw [if_pos hvk, h2_eq, hvk]
      · rw [if_neg hvk, ← List.getD_eq_getElem _ _ (by omega)]; exact hget v (by omega)
  have hfin := hinv n le_rfl
  change (Countdown.run stEllFlag stEllStep n _).2.2 = _
  apply List.ext_getElem (by rw [hfin.2.2.1, List.length_ofFn])
  intro i hi1 _
  have hin : i < n := by simpa [hfin.2.2.1] using hi1
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ _ hi1]
  exact hfin.2.2.2 ⟨i, hin⟩ hin

/-! ### Stage 3.6: Assembling the Full Compiled 3-Stage Pipeline (`stFullRegionImpl`) -/

private theorem stCountdown_charge_le_const_one {σ : Type} (flag : σ → ℕ) (step : σ → σ)
    (t : ℕ) (s : σ) (h0 : ∀ x, flag x = 0) :
    Countdown.charge flag step (fun _ => 1) t s ≤ 3 * t + 1 := by
  induction t generalizing s with
  | zero => simp [Countdown.charge]
  | succ t ih =>
    simp only [Countdown.charge, h0, ↓reduceIte]
    have := ih (step s)
    omega

private def stEmptyPairWord (_n _i : ℕ) : ℕ × ℕ := (0, 0)
private def stEmptyPairWork (n : ℕ) : ℕ := 3 * n + 4
private instance : Growth stEmptyPairWork := by unfold stEmptyPairWork; infer_instance

private noncomputable def stEmptyPairReg :
    VerifiedRegion (fun n : ℕ => (n, (List.range n).map (stEmptyPairWord n))) :=
  verified_bounded(Algorithm.fillRows (fun n : ℕ => n) stEmptyPairWord,
    stEmptyPairWork, fill_cost (fun n : ℕ => n) stEmptyPairWord)

private noncomputable def stFailOutFromZeroReg :
    VerifiedRegion (fun _ : ℕ => ((0, 1, [], []) : Output)) :=
  ((verified_moving_action (fun _ : ℕ => (0 : ℕ)))
    |>.thenDo stEmptyPairReg
    |>.thenDo (verified_moving_action (fun z : ℕ × List (ℕ × ℕ) => ((0 : ℕ), z.2)))
    |>.thenDo (stEmptyPairReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
      ((0, 1, z.2, z.1.2) : Output))))
    |>.congr (fun _ => rfl)

private noncomputable def stTrivOutFromZeroReg :
    VerifiedRegion (fun _ : ℕ => ((1, 1, [], []) : Output)) :=
  ((verified_moving_action (fun _ : ℕ => (0 : ℕ)))
    |>.thenDo stEmptyPairReg
    |>.thenDo (verified_moving_action (fun z : ℕ × List (ℕ × ℕ) => ((0 : ℕ), z.2)))
    |>.thenDo (stEmptyPairReg.first (List (ℕ × ℕ)))
    |>.thenDo (verified_moving_action (fun z : (ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
      ((1, 1, z.2, z.1.2) : Output))))
    |>.congr (fun _ => rfl)

private theorem stFailOutFromZeroReg_cost (n : ℕ) :
    stFailOutFromZeroReg.plan.cost n ≤ 12 := by
  dsimp only [stFailOutFromZeroReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((1 + (3 * 0 + 4)) + 1) + (3 * 0 + 4)) + 1) ≤ 12
  omega

private theorem stTrivOutFromZeroReg_cost (n : ℕ) :
    stTrivOutFromZeroReg.plan.cost n ≤ 12 := by
  dsimp only [stTrivOutFromZeroReg]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((1 + (3 * 0 + 4)) + 1) + (3 * 0 + 4)) + 1) ≤ 12
  omega

/-- Copy a `List ℕ` of length `l.length` in `3 * l.length + 4` steps (zero aliasing!). -/
private def stCopyWord (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0
private def stCopyWork (l : List ℕ) : ℕ := 3 * l.length + 4
private instance : Growth stCopyWork := by unfold stCopyWork; infer_instance

private noncomputable def stCopyArrReg :
    VerifiedRegion (fun l : List ℕ => (l, (List.range l.length).map (stCopyWord l))) :=
  verified_bounded(Algorithm.fillRows (fun l : List ℕ => l.length) stCopyWord,
    stCopyWork, fill_cost (fun l : List ℕ => l.length) stCopyWord)

private theorem stCopyArr_eq (l : List ℕ) :
    (List.range l.length).map (stCopyWord l) = l := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi : i < l.length := by simpa using hi1
  simp only [List.getElem_map, List.getElem_range, stCopyWord, List.getD_eq_getElem _ _ hi]

/-- Minimal linear-ownership context carried from Stage 2a into Stage 3 (ZERO aliased arrays!):
`((n, m, U_d, k, D, deltaNum, deltaDen, qNum, qDen, D_ell), (tail, head, ePos, eNeg, wNum))`. -/
abbrev StDcCtx :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) ×
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

def stBuildDualCertFn (I_flat : RoundCoreFlat) : StDcCtx × DualCertFlat :=
  let norm := roundComputeNorm I_flat
  let n := I_flat.1.1.1; let m := I_flat.1.1.2.1; let U_d := I_flat.1.1.2.2.1
  let k := I_flat.1.1.2.2.2.1; let D := I_flat.1.1.2.2.2.2
  let deltaNum := I_flat.1.2.2.2.1; let deltaDen := I_flat.1.2.2.2.2
  let qNum := norm.1.2.2.2.1; let qDen := norm.1.2.2.2.2.1
  let eMax := norm.1.2.2.2.2.2.2.2
  let qNumSq := qNum * qNum
  let D_ell := (D * qDen) * (D * qDen)
  let cap := qNumSq * (k * (2 * eMax) * (2 * eMax) + 1) + k * (2 * eMax) * (2 * eMax) + 2
  let tail := I_flat.2.1; let head := I_flat.2.2.1
  let cVNum := I_flat.2.2.2.2.1; let cENum := I_flat.2.2.2.2.2.1
  let ePos := I_flat.2.2.2.2.2.2.1; let eNeg := I_flat.2.2.2.2.2.2.2
  let wZero := (List.range m).map (stZeroWord m)
  let wOut := (Countdown.output stEdgeSqRem stEdgeSqFlag stEdgeSqStep
    ((m * k, 0, 0, k, 0, qNumSq, cap), (tail, head, ePos, eNeg, wZero))).2.2.2.2.2
  let ctx : StDcCtx :=
    (((n, m, U_d, k, D), (deltaNum, deltaDen, qNum, qDen, D_ell)),
      (tail, head, ePos, eNeg, wOut))
  let dcFlat : DualCertFlat :=
    ((n, m, U_d, D_ell, deltaNum, deltaDen), (tail, head, cVNum, cENum, wOut))
  (ctx, dcFlat)

private theorem stEdgeSq_preserves_arrays (s : StEdgeSqState) :
    let out := Countdown.output stEdgeSqRem stEdgeSqFlag stEdgeSqStep s
    out.2.1 = s.2.1 ∧ out.2.2.1 = s.2.2.1 ∧ out.2.2.2.1 = s.2.2.2.1 ∧
      out.2.2.2.2.1 = s.2.2.2.2.1 := by
  have hgen : ∀ (t : ℕ) (st : StEdgeSqState),
      let r := Countdown.run stEdgeSqFlag stEdgeSqStep t st
      r.2.1 = st.2.1 ∧ r.2.2.1 = st.2.2.1 ∧ r.2.2.2.1 = st.2.2.2.1 ∧
        r.2.2.2.2.1 = st.2.2.2.2.1 := by
    intro t; induction t with
    | zero => intro st; simp [Countdown.run]
    | succ t ih =>
      intro st
      simp only [Countdown.run, stEdgeSqFlag, ↓reduceIte]
      have h := ih (stEdgeSqStep st)
      have hs : (stEdgeSqStep st).2.1 = st.2.1 ∧ (stEdgeSqStep st).2.2.1 = st.2.2.1 ∧
          (stEdgeSqStep st).2.2.2.1 = st.2.2.2.1 ∧ (stEdgeSqStep st).2.2.2.2.1 = st.2.2.2.2.1 := by
        unfold stEdgeSqStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨h.1.trans hs.1, h.2.1.trans hs.2.1, h.2.2.1.trans hs.2.2.1, h.2.2.2.trans hs.2.2.2⟩
  exact hgen s.1.1 s

noncomputable def stBuildDualCertRegion : VerifiedRegion stBuildDualCertFn :=
  let s1 := roundComputeNormKeepRegion
    |>.thenDo (verified_moving_action (fun z : RoundCoreFlat × RoundNormData =>
      let I_flat := z.1; let norm := z.2
      (I_flat.1.1.2.1, (I_flat.1, norm.1.2.2.2.1, norm.1.2.2.2.2.1, norm.1.2.2.2.2.2.2.2,
        I_flat.2.1, I_flat.2.2.1, I_flat.2.2.2.2.1, I_flat.2.2.2.2.2.1,
        I_flat.2.2.2.2.2.2.1, I_flat.2.2.2.2.2.2.2))))
    |>.thenDo (stZeroArrReg.first
      (RoundCoreMeta × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) ×
          (RoundCoreMeta × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let wZero := z.1.2; let md := z.2.1
        let qNum := z.2.2.1; let qDen := z.2.2.2.1; let eMax := z.2.2.2.2.1
        let tail := z.2.2.2.2.2.1; let head := z.2.2.2.2.2.2.1
        let cV := z.2.2.2.2.2.2.2.1; let cE := z.2.2.2.2.2.2.2.2.1
        let ePos := z.2.2.2.2.2.2.2.2.2.1; let eNeg := z.2.2.2.2.2.2.2.2.2.2
        let m := md.1.2.1; let k := md.1.2.2.2.1
        let qNumSq := qNum * qNum
        let cap := qNumSq * (k * (2 * eMax) * (2 * eMax) + 1) + k * (2 * eMax) * (2 * eMax) + 2
        ((((m * k, 0, 0, k, 0, qNumSq, cap), (tail, head, ePos, eNeg, wZero)) : StEdgeSqState),
          (md, qNum, qDen, cV, cE))))
    |>.thenDo (stEdgeSqLoopReg.first (RoundCoreMeta × ℕ × ℕ × List ℕ × List ℕ))
  let s2 := s1
    |>.thenDo (verified_moving_action
      (fun z : StEdgeSqState × (RoundCoreMeta × ℕ × ℕ × List ℕ × List ℕ) =>
        (z.1.2.1, (z.1.2.2.1, z.1.2.2.2.1, z.1.2.2.2.2.1, z.1.2.2.2.2.2, z.2))))
    |>.thenDo (stCopyArrReg.first
      (List ℕ × List ℕ × List ℕ × List ℕ × RoundCoreMeta × ℕ × ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × RoundCoreMeta × ℕ × ℕ × List ℕ × List ℕ) =>
        (z.2.1, (z.1.1, z.1.2, z.2.2))))
    |>.thenDo (stCopyArrReg.first
      (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × RoundCoreMeta × ℕ × ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × RoundCoreMeta × ℕ × ℕ × List ℕ × List ℕ) =>
        let head1 := z.1.1; let head2 := z.1.2; let tail1 := z.2.1; let tail2 := z.2.2.1
        let ePos := z.2.2.2.1; let eNeg := z.2.2.2.2.1; let wOut := z.2.2.2.2.2.1
        (wOut, (tail1, tail2, head1, head2, ePos, eNeg, z.2.2.2.2.2.2))))
    |>.thenDo (stCopyArrReg.first
      (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
        RoundCoreMeta × ℕ × ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) ×
          (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
            RoundCoreMeta × ℕ × ℕ × List ℕ × List ℕ) =>
        let w1 := z.1.1; let w2 := z.1.2
        let tail1 := z.2.1; let tail2 := z.2.2.1
        let head1 := z.2.2.2.1; let head2 := z.2.2.2.2.1
        let ePos := z.2.2.2.2.2.1; let eNeg := z.2.2.2.2.2.2.1
        let md := z.2.2.2.2.2.2.2.1; let qNum := z.2.2.2.2.2.2.2.2.1
        let qDen := z.2.2.2.2.2.2.2.2.2.1
        let cV := z.2.2.2.2.2.2.2.2.2.2.1; let cE := z.2.2.2.2.2.2.2.2.2.2.2
        let n := md.1.1; let m := md.1.2.1; let U_d := md.1.2.2.1
        let k := md.1.2.2.2.1; let D := md.1.2.2.2.2
        let deltaNum := md.2.2.2.1; let deltaDen := md.2.2.2.2
        let D_ell := (D * qDen) * (D * qDen)
        let ctx : StDcCtx :=
          (((n, m, U_d, k, D), (deltaNum, deltaDen, qNum, qDen, D_ell)),
            (tail1, head1, ePos, eNeg, w1))
        let dcFlat : DualCertFlat :=
          ((n, m, U_d, D_ell, deltaNum, deltaDen), (tail2, head2, cV, cE, w2))
        (ctx, dcFlat)))
  s2.congr (fun I_flat => by
    dsimp only [stBuildDualCertFn]
    have hp := stEdgeSq_preserves_arrays
      ((I_flat.1.1.2.1 * I_flat.1.1.2.2.2.1, 0, 0, I_flat.1.1.2.2.2.1, 0,
        (roundComputeNorm I_flat).1.2.2.2.1 * (roundComputeNorm I_flat).1.2.2.2.1,
        (roundComputeNorm I_flat).1.2.2.2.1 * (roundComputeNorm I_flat).1.2.2.2.1 *
          (I_flat.1.1.2.2.2.1 * (2 * (roundComputeNorm I_flat).1.2.2.2.2.2.2.2) *
            (2 * (roundComputeNorm I_flat).1.2.2.2.2.2.2.2) + 1) +
          I_flat.1.1.2.2.2.1 * (2 * (roundComputeNorm I_flat).1.2.2.2.2.2.2.2) *
            (2 * (roundComputeNorm I_flat).1.2.2.2.2.2.2.2) + 2),
        (I_flat.2.1, I_flat.2.2.1, I_flat.2.2.2.2.2.2.1, I_flat.2.2.2.2.2.2.2,
          (List.range I_flat.1.1.2.1).map (stZeroWord I_flat.1.1.2.1)))
    simp only [stCopyArr_eq, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2])

private theorem stEdgeSq_wOut_len (s : StEdgeSqState) :
    (Countdown.output stEdgeSqRem stEdgeSqFlag stEdgeSqStep s).2.2.2.2.2.length =
      s.2.2.2.2.2.length := by
  have hgen : ∀ (t : ℕ) (st : StEdgeSqState),
      (Countdown.run stEdgeSqFlag stEdgeSqStep t st).2.2.2.2.2.length = st.2.2.2.2.2.length := by
    intro t; induction t with
    | zero => intro st; simp [Countdown.run]
    | succ t ih =>
      intro st
      simp only [Countdown.run, stEdgeSqFlag, ↓reduceIte]
      refine (ih (stEdgeSqStep st)).trans ?_
      unfold stEdgeSqStep; dsimp only; split_ifs <;> simp
  exact hgen s.1.1 s

private theorem stBuildDualCertRegion_cost (I_flat : RoundCoreFlat)
    (htLen : I_flat.2.1.length = I_flat.1.1.2.1)
    (hhLen : I_flat.2.2.1.length = I_flat.1.1.2.1) :
    let norm := roundComputeNorm I_flat
    stBuildDualCertRegion.plan.cost I_flat ≤
      20 * I_flat.1.1.1 + 10 * (I_flat.1.1.1 * I_flat.1.1.2.2.2.1) +
      12 * I_flat.1.1.2.1 + 3 * (I_flat.1.1.2.1 * I_flat.1.1.2.2.2.1) +
      5 * (1024 * norm.1.2.2.1 + 1).log2 + 5 * (1024 * norm.1.2.1 + 1).log2 + 120 := by
  intro norm
  have hnc := roundComputeNormKeepRegion_cost I_flat
  dsimp only [stBuildDualCertRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set m := I_flat.1.1.2.1; set k := I_flat.1.1.2.2.2.1
  set s0E : StEdgeSqState :=
    ((m * k, 0, 0, k, 0, norm.1.2.2.2.1 * norm.1.2.2.2.1,
      norm.1.2.2.2.1 * norm.1.2.2.2.1 *
        (k * (2 * norm.1.2.2.2.2.2.2.2) * (2 * norm.1.2.2.2.2.2.2.2) + 1) +
        k * (2 * norm.1.2.2.2.2.2.2.2) * (2 * norm.1.2.2.2.2.2.2.2) + 2),
      (I_flat.2.1, I_flat.2.2.1, I_flat.2.2.2.2.2.2.1, I_flat.2.2.2.2.2.2.2,
        (List.range m).map (stZeroWord m)))
  have hlp : stEdgeSqLoopReg.plan.cost s0E ≤ 3 * (m * k) + 1 := by
    change Countdown.charge stEdgeSqFlag stEdgeSqStep (fun _ => 1) (m * k) s0E ≤ _
    exact stCountdown_charge_le_const_one stEdgeSqFlag stEdgeSqStep (m * k) s0E (fun _ => rfl)
  have hp := stEdgeSq_preserves_arrays s0E
  have hwl : (Countdown.output stEdgeSqRem stEdgeSqFlag stEdgeSqStep s0E).2.2.2.2.2.length = m := by
    rw [stEdgeSq_wOut_len s0E]; simp [s0E]
  change ((((((((((roundComputeNormKeepRegion.plan.cost I_flat + 1) + (3 * m + 4)) + 1) +
    stEdgeSqLoopReg.plan.cost s0E) + 1) +
    (3 * (Countdown.output stEdgeSqRem stEdgeSqFlag stEdgeSqStep s0E).2.1.length + 4)) + 1) +
    (3 * (Countdown.output stEdgeSqRem stEdgeSqFlag stEdgeSqStep s0E).2.2.1.length + 4)) + 1) +
    (3 * (Countdown.output stEdgeSqRem stEdgeSqFlag stEdgeSqStep s0E).2.2.2.2.2.length + 4)) + 1 ≤ _
  rw [hp.1, hp.2.1, hwl]
  have h1 : s0E.2.1.length = m := htLen
  have h2 : s0E.2.2.1.length = m := hhLen
  rw [h1, h2]
  dsimp only [norm] at hnc ⊢
  omega

/-- Stage 3a: build `yNum` and `ellNum` from `(ctx, out)`, returning
`(ctx_meta, tail, head, ePos, eNeg, ellNum)`
with ZERO aliased arrays! -/
private abbrev StEllOut :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) ×
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def stBuildEllFn (p : StDcCtx × DualCertOut) : StEllOut :=
  let meta1 := p.1.1.1; let meta2 := p.1.1.2
  let n := meta1.1; let m := meta1.2.1; let U_d := meta1.2.2.1
  let D_ell := meta2.2.2.2.2
  let tail := p.1.2.1; let head := p.1.2.2.1
  let ePos := p.1.2.2.2.1; let eNeg := p.1.2.2.2.2.1; let wNum := p.1.2.2.2.2.2
  let out := p.2; let D_phi := out.1.2
  let wMax := (List.range m).foldl (stListMaxStep (m, wNum)) 0
  let pPMax := (List.range n).foldl (stListMaxStep (n, out.2.1)) 0
  let pNMax := (List.range n).foldl (stListMaxStep (n, out.2.2)) 0
  let phiMax := stMax pPMax pNMax
  let gapCap := wMax * D_phi + 2 * D_ell * phiMax + 2
  let yZero := (List.range n).map (stZeroWord n)
  let yNumL := (Countdown.output stYNumRem stYNumFlag stYNumStep
    ((m, 0, D_ell, D_phi, gapCap), (tail, head, wNum, out.2.1, out.2.2, yZero))).2.2.2.2.2.2
  let yMax := (List.range n).foldl (stListMaxStep (n, yNumL)) 0
  let factor := 2 * (D_ell * D_phi) * (U_d * U_d)
  let ellCap := yMax * factor + 2
  let ellZero := (List.range n).map (stZeroWord n)
  let ellNumL := (Countdown.output stEllRem stEllFlag stEllStep
    ((n, 0, factor, ellCap), (yNumL, ellZero))).2.2
  ((meta1, meta2, D_phi), (tail, head, ePos, eNeg, ellNumL))

private theorem stYNum_preserves_th (s : StYNumState) :
    let out := Countdown.output stYNumRem stYNumFlag stYNumStep s
    out.2.1 = s.2.1 ∧ out.2.2.1 = s.2.2.1 := by
  have hgen : ∀ (t : ℕ) (st : StYNumState),
      let r := Countdown.run stYNumFlag stYNumStep t st
      r.2.1 = st.2.1 ∧ r.2.2.1 = st.2.2.1 := by
    intro t; induction t with
    | zero => intro st; simp [Countdown.run]
    | succ t ih =>
      intro st; simp only [Countdown.run, stYNumFlag, ↓reduceIte]; exact ih (stYNumStep st)
  exact hgen s.1.1 s

private abbrev StYNumMid :=
  ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) ×
  (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def stBuildYNumFn (p : StDcCtx × DualCertOut) : StYNumMid :=
  let meta1 := p.1.1.1; let meta2 := p.1.1.2
  let n := meta1.1; let m := meta1.2.1; let D_ell := meta2.2.2.2.2
  let tail := p.1.2.1; let head := p.1.2.2.1
  let ePos := p.1.2.2.2.1; let eNeg := p.1.2.2.2.2.1; let wNum := p.1.2.2.2.2.2
  let out := p.2; let D_phi := out.1.2
  let wMax := (List.range m).foldl (stListMaxStep (m, wNum)) 0
  let pPMax := (List.range n).foldl (stListMaxStep (n, out.2.1)) 0
  let pNMax := (List.range n).foldl (stListMaxStep (n, out.2.2)) 0
  let phiMax := stMax pPMax pNMax
  let gapCap := wMax * D_phi + 2 * D_ell * phiMax + 2
  let yZero := (List.range n).map (stZeroWord n)
  let yNumL := (Countdown.output stYNumRem stYNumFlag stYNumStep
    ((m, 0, D_ell, D_phi, gapCap), (tail, head, wNum, out.2.1, out.2.2, yZero))).2.2.2.2.2.2
  ((meta1, meta2, D_phi), (tail, head, ePos, eNeg, yNumL))

private def stBuildEllFromYFn (q : StYNumMid) : StEllOut :=
  let meta1 := q.1.1; let meta2 := q.1.2.1; let D_phi := q.1.2.2
  let n := meta1.1; let U_d := meta1.2.2.1; let D_ell := meta2.2.2.2.2
  let tail := q.2.1; let head := q.2.2.1
  let ePos := q.2.2.2.1; let eNeg := q.2.2.2.2.1; let yNumL := q.2.2.2.2.2
  let yMax := (List.range n).foldl (stListMaxStep (n, yNumL)) 0
  let factor := 2 * (D_ell * D_phi) * (U_d * U_d)
  let ellCap := yMax * factor + 2
  let ellZero := (List.range n).map (stZeroWord n)
  let ellNumL := (Countdown.output stEllRem stEllFlag stEllStep
    ((n, 0, factor, ellCap), (yNumL, ellZero))).2.2
  ((meta1, meta2, D_phi), (tail, head, ePos, eNeg, ellNumL))

private noncomputable def stBuildYNumRegion : VerifiedRegion stBuildYNumFn :=
  ((verified_moving_action (fun p : StDcCtx × DualCertOut =>
      let meta1 := p.1.1.1; let meta2 := p.1.1.2
      let tail := p.1.2.1; let head := p.1.2.2.1
      let ePos := p.1.2.2.2.1; let eNeg := p.1.2.2.2.2.1; let wNum := p.1.2.2.2.2.2
      (((meta1.2.1, wNum), (0 : ℕ)),
        (meta1, meta2, p.2.1.2, tail, head, ePos, eNeg, p.2.2.1, p.2.2.2))))
    |>.thenDo (stListMaxFoldReg.first
      ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ×
        List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ×
            List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let wNum := z.1.1.2; let wMax := z.1.2
        let meta1 := z.2.1; let meta2 := z.2.2.1; let D_phi := z.2.2.2.1
        let tail := z.2.2.2.2.1; let head := z.2.2.2.2.2.1
        let ePos := z.2.2.2.2.2.2.1; let eNeg := z.2.2.2.2.2.2.2.1
        let phiP := z.2.2.2.2.2.2.2.2.1; let phiN := z.2.2.2.2.2.2.2.2.2
        (((meta1.1, phiP), (0 : ℕ)),
          (wMax, meta1, meta2, D_phi, tail, head, ePos, eNeg, wNum, phiN))))
    |>.thenDo (stListMaxFoldReg.first
      (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ×
        List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          (ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ×
            List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let phiP := z.1.1.2; let pPMax := z.1.2; let wMax := z.2.1
        let meta1 := z.2.2.1; let meta2 := z.2.2.2.1; let D_phi := z.2.2.2.2.1
        let tail := z.2.2.2.2.2.1; let head := z.2.2.2.2.2.2.1
        let ePos := z.2.2.2.2.2.2.2.1; let eNeg := z.2.2.2.2.2.2.2.2.1
        let wNum := z.2.2.2.2.2.2.2.2.2.1; let phiN := z.2.2.2.2.2.2.2.2.2.2
        (((meta1.1, phiN), (0 : ℕ)),
          (wMax, pPMax, meta1, meta2, D_phi, tail, head, ePos, eNeg, wNum, phiP))))
    |>.thenDo (stListMaxFoldReg.first
      (ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ×
        List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          (ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ ×
            List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let phiN := z.1.1.2; let pNMax := z.1.2; let wMax := z.2.1; let pPMax := z.2.2.1
        let meta1 := z.2.2.2.1
        let phiMax := stMax pPMax pNMax
        (meta1.1, (wMax, phiMax, meta1, z.2.2.2.2, phiN))))
    |>.thenDo (stZeroArrReg.first
      (ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) ×
        ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) ×
          (ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) ×
            ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) ×
            List ℕ) =>
        let yZero := z.1.2; let wMax := z.2.1; let phiMax := z.2.2.1
        let meta1 := z.2.2.2.1; let rest := z.2.2.2.2.1; let phiN := z.2.2.2.2.2
        let meta2 := rest.1; let D_phi := rest.2.1
        let tail := rest.2.2.1; let head := rest.2.2.2.1
        let ePos := rest.2.2.2.2.1; let eNeg := rest.2.2.2.2.2.1
        let wNum := rest.2.2.2.2.2.2.1; let phiP := rest.2.2.2.2.2.2.2
        let D_ell := meta2.2.2.2.2
        let gapCap := wMax * D_phi + 2 * D_ell * phiMax + 2
        ((((meta1.2.1, 0, D_ell, D_phi, gapCap), (tail, head, wNum, phiP, phiN, yZero)) :
            StYNumState), (meta1, meta2, D_phi, ePos, eNeg))))
    |>.thenDo (stYNumLoopReg.first
      ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : StYNumState ×
          ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ × List ℕ × List ℕ) =>
        let tail := z.1.2.1; let head := z.1.2.2.1; let yNumL := z.1.2.2.2.2.2.2
        let meta1 := z.2.1; let meta2 := z.2.2.1; let D_phi := z.2.2.2.1
        let ePos := z.2.2.2.2.1; let eNeg := z.2.2.2.2.2
        (((meta1, meta2, D_phi), (tail, head, ePos, eNeg, yNumL)) : StYNumMid))))
    |>.congr (fun p => by
      dsimp only [stBuildYNumFn]
      have hp := stYNum_preserves_th
        ((p.1.1.1.2.1, 0, p.1.1.2.2.2.2.2, p.2.1.2,
          (List.range p.1.1.1.2.1).foldl (stListMaxStep (p.1.1.1.2.1, p.1.2.2.2.2.2)) 0 * p.2.1.2 +
            2 * p.1.1.2.2.2.2.2 *
              stMax ((List.range p.1.1.1.1).foldl (stListMaxStep (p.1.1.1.1, p.2.2.1)) 0)
                ((List.range p.1.1.1.1).foldl (stListMaxStep (p.1.1.1.1, p.2.2.2)) 0) + 2),
          (p.1.2.1, p.1.2.2.1, p.1.2.2.2.2.2, p.2.2.1, p.2.2.2,
            (List.range p.1.1.1.1).map (stZeroWord p.1.1.1.1)))
      simp only [hp.1, hp.2])

private noncomputable def stBuildEllFromYRegion : VerifiedRegion stBuildEllFromYFn :=
  ((verified_moving_action (fun q : StYNumMid =>
      (((q.1.1.1, q.2.2.2.2.2), (0 : ℕ)),
        (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1))))
    |>.thenDo (stListMaxFoldReg.first
      (((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ) =>
        (z.2.1.1.1, (z.1.2, z.1.1.2, z.2))))
    |>.thenDo (stZeroArrReg.first
      (ℕ × List ℕ × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) ×
        List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) ×
          (ℕ × List ℕ × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) ×
            List ℕ × List ℕ × List ℕ × List ℕ) =>
        let ellZero := z.1.2; let yMax := z.2.1; let yNumL := z.2.2.1
        let md := z.2.2.2.1; let U_d := md.1.2.2.1; let D_ell := md.2.1.2.2.2.2; let D_phi := md.2.2
        let factor := 2 * (D_ell * D_phi) * (U_d * U_d)
        let ellCap := yMax * factor + 2
        ((((md.1.1, 0, factor, ellCap), (yNumL, ellZero)) : StEllState), z.2.2.2)))
    |>.thenDo (stEllLoopReg.first
      (((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : StEllState ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let ellNumL := z.1.2.2; let md := z.2.1
        let tail := z.2.2.1; let head := z.2.2.2.1; let ePos := z.2.2.2.2.1; let eNeg := z.2.2.2.2.2
        ((md, (tail, head, ePos, eNeg, ellNumL)) : StEllOut))))
    |>.congr (fun _ => rfl)

private noncomputable def stBuildEllRegion : VerifiedRegion stBuildEllFn :=
  (stBuildYNumRegion.thenDo stBuildEllFromYRegion).congr (fun _ => rfl)

/-- Stage 3b: scale `(ePos, eNeg)` by `qNum` and assemble `TaRoundFlat` (zero aliased arrays!). -/
def stBuildTaFlatFn (p : StDcCtx × DualCertOut) : TaRoundFlat :=
  let ellRes := stBuildEllFn p
  let meta1 := ellRes.1.1; let meta2 := ellRes.1.2.1; let D_phi := ellRes.1.2.2
  let n := meta1.1; let m := meta1.2.1; let U_d := meta1.2.2.1
  let k := meta1.2.2.2.1; let D := meta1.2.2.2.2
  let deltaNum := meta2.1; let deltaDen := meta2.2.1
  let qNum := meta2.2.2.1; let qDen := meta2.2.2.2.1; let D_ell := meta2.2.2.2.2
  let tail := ellRes.2.1; let head := ellRes.2.2.1
  let ePos := ellRes.2.2.2.1; let eNeg := ellRes.2.2.2.2.1; let ellNumL := ellRes.2.2.2.2.2
  let embedDen_ta := D * qDen
  let ellDen := U_d * (D_ell * D_phi)
  let ePos_ta := (List.range (n * k)).map (stScaleWord ((n * k, qNum), ePos))
  let eNeg_ta := (List.range (n * k)).map (stScaleWord ((n * k, qNum), eNeg))
  let ellMax := (List.range n).foldl (stListMaxStep (n, ellNumL)) 0
  let eMax_ta := (List.range (n * k)).foldl (stEMaxStep (n * k, ePos_ta, eNeg_ta)) 0
  let U_ta := stMax 2560 (stMax U_d (stMax embedDen_ta (stMax ellDen (stMax ellMax eMax_ta))))
  (((n, m, k, U_ta, embedDen_ta), (ellDen, 2560, 3, deltaNum, deltaDen)),
    (tail, head, ellNumL, ePos_ta, eNeg_ta))

noncomputable def stBuildTaFlatRegion : VerifiedRegion stBuildTaFlatFn :=
  (stBuildEllRegion
    |>.thenDo (verified_moving_action (fun z : StEllOut =>
      let meta1 := z.1.1; let meta2 := z.1.2.1
      (((meta1.1 * meta1.2.2.2.1, meta2.2.2.1), z.2.2.2.1),
        (z.1, z.2.1, z.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2))))
    |>.thenDo (stScaleArrReg.first
      (((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let ePos_ta := z.1.2; let md := z.2.1
        let tail := z.2.2.1; let head := z.2.2.2.1
        let eNeg := z.2.2.2.2.1; let ellNumL := z.2.2.2.2.2
        (((md.1.1 * md.1.2.2.2.1, md.2.1.2.2.1), eNeg),
          (md, tail, head, ePos_ta, ellNumL))))
    |>.thenDo (stScaleArrReg.first
      (((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let eNeg_ta := z.1.2; let md := z.2.1
        let tail := z.2.2.1; let head := z.2.2.2.1
        let ePos_ta := z.2.2.2.2.1; let ellNumL := z.2.2.2.2.2
        (((md.1.1, ellNumL), (0 : ℕ)), (md, tail, head, ePos_ta, eNeg_ta))))
    |>.thenDo (stListMaxFoldReg.first
      (((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ) × ℕ) ×
          (((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ × List ℕ) =>
        let ellNumL := z.1.1.2; let ellMax := z.1.2; let md := z.2.1
        let tail := z.2.2.1; let head := z.2.2.2.1
        let ePos_ta := z.2.2.2.2.1; let eNeg_ta := z.2.2.2.2.2
        (((md.1.1 * md.1.2.2.2.1, ePos_ta, eNeg_ta), (0 : ℕ)),
          (ellMax, md, tail, head, ellNumL))))
    |>.thenDo (stEMaxFoldReg.first
      (ℕ × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) ×
          (ℕ × ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) × List ℕ × List ℕ × List ℕ) =>
        let ePos_ta := z.1.1.2.1; let eNeg_ta := z.1.1.2.2; let eMax_ta := z.1.2
        let ellMax := z.2.1; let md := z.2.2.1
        let tail := z.2.2.2.1; let head := z.2.2.2.2.1; let ellNumL := z.2.2.2.2.2
        let n := md.1.1; let m := md.1.2.1; let U_d := md.1.2.2.1
        let k := md.1.2.2.2.1; let D := md.1.2.2.2.2
        let deltaNum := md.2.1.1; let deltaDen := md.2.1.2.1
        let qDen := md.2.1.2.2.2.1; let D_ell := md.2.1.2.2.2.2; let D_phi := md.2.2
        let embedDen_ta := D * qDen
        let ellDen := U_d * (D_ell * D_phi)
        let U_ta := stMax 2560 (stMax U_d (stMax embedDen_ta (stMax ellDen (stMax ellMax eMax_ta))))
        ((((n, m, k, U_ta, embedDen_ta), (ellDen, 2560, 3, deltaNum, deltaDen)),
          (tail, head, ellNumL, ePos_ta, eNeg_ta)) : TaRoundFlat))))
    |>.congr (fun _ => rfl)

/-- Cost bound for `stEllLoopReg` given an upper bound on `cap`. -/
private theorem stEllLoopReg_cost (s : StEllState) :
    stEllLoopReg.plan.cost s ≤ s.1.1 * (5 * (s.1.2.2.2 + 1).log2 + 29) + 1 := by
  have hgen : ∀ (t : ℕ) (st : StEllState),
      Countdown.charge stEllFlag stEllStep stEllStepReg.plan.cost t st ≤
        t * (5 * (st.1.2.2.2 + 1).log2 + 29) + 1 := by
    intro t; induction t with
    | zero => intro st; simp [Countdown.charge]
    | succ t ih =>
      intro st
      simp only [Countdown.charge, stEllFlag, ↓reduceIte]
      have hst := stEllStepReg_cost st
      have hcap_eq : (stEllStep st).1.2.2.2 = st.1.2.2.2 := rfl
      have hih := ih (stEllStep st)
      rw [hcap_eq] at hih
      have hmul : (t + 1) * (5 * (st.1.2.2.2 + 1).log2 + 29) =
          t * (5 * (st.1.2.2.2 + 1).log2 + 29) + (5 * (st.1.2.2.2 + 1).log2 + 29) := by ring
      omega
  exact hgen s.1.1 s

private theorem stBuildTaFlatRegion_cost (p : StDcCtx × DualCertOut) :
    let meta1 := p.1.1.1; let meta2 := p.1.1.2; let out := p.2
    let n := meta1.1; let m := meta1.2.1; let U_d := meta1.2.2.1; let k := meta1.2.2.2.1
    let D_ell := meta2.2.2.2.2; let wNum := p.1.2.2.2.2.2
    let wMax := (List.range m).foldl (stListMaxStep (m, wNum)) 0
    let phiMax := stMax ((List.range n).foldl (stListMaxStep (n, out.2.1)) 0)
      ((List.range n).foldl (stListMaxStep (n, out.2.2)) 0)
    let gapCap := wMax * out.1.2 + 2 * D_ell * phiMax + 2
    let ellCapBound := gapCap * (2 * (D_ell * out.1.2) * (U_d * U_d)) + 2
    stBuildTaFlatRegion.plan.cost p ≤
      22 * n + 7 * m + 10 * (n * k) + n * (5 * (ellCapBound + 1).log2 + 29) + 60 := by
  intro meta1 meta2 out n m U_d k D_ell wNum wMax phiMax gapCap ellCapBound
  set yZero := (List.range n).map (stZeroWord n)
  set s0Y : StYNumState := ((m, 0, D_ell, out.1.2, gapCap),
    (p.1.2.1, p.1.2.2.1, wNum, out.2.1, out.2.2, yZero))
  set yNumL := (Countdown.output stYNumRem stYNumFlag stYNumStep s0Y).2.2.2.2.2.2
  set yMax := (List.range n).foldl (stListMaxStep (n, yNumL)) 0
  set factor := 2 * (D_ell * out.1.2) * (U_d * U_d)
  have hy_le : yMax ≤ gapCap := by
    refine stListMaxFold_le n yNumL gapCap fun i hi => ?_
    have hinv : ∀ t : ℕ,
        ∀ j < (Countdown.run stYNumFlag stYNumStep t s0Y).2.2.2.2.2.2.length,
        (Countdown.run stYNumFlag stYNumStep t s0Y).2.2.2.2.2.2.getD j 0 ≤ gapCap := by
      intro t; induction t with
      | zero =>
        intro j hj
        simp only [Countdown.run, s0Y, yZero, List.length_map, List.length_range] at hj ⊢
        rw [List.getD_eq_getElem _ _ (by simp [hj])]; simp [stZeroWord]
      | succ t ih =>
        intro j hj
        have hstep : Countdown.run stYNumFlag stYNumStep (t + 1) s0Y =
            stYNumStep (Countdown.run stYNumFlag stYNumStep t s0Y) := by
          rw [stCountdown_run_add stYNumFlag stYNumStep (fun _ => rfl) t 1 s0Y]
          simp [Countdown.run, stYNumFlag]
        have hcap_t : (Countdown.run stYNumFlag stYNumStep t s0Y).1.2.2.2.2 = gapCap := by
          clear ih hj hstep; induction t with
          | zero => rfl
          | succ r ihr =>
            rw [stCountdown_run_add stYNumFlag stYNumStep (fun _ => rfl) r 1 s0Y]
            simpa [Countdown.run, stYNumFlag, stYNumStep] using ihr
        set sPrev := Countdown.run stYNumFlag stYNumStep t s0Y
        rw [hstep] at hj ⊢; unfold stYNumStep at hj ⊢; dsimp only at hj ⊢
        rw [List.length_set] at hj
        rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_set]
        split_ifs with heq
        · rw [stMax_eq, stMin_eq, hcap_t]
          refine max_le ?_ (Nat.min_le_left _ _)
          by_cases hlt : sPrev.2.2.1.getD sPrev.1.2.1 0 < sPrev.2.2.2.2.2.2.length
          · exact ih _ hlt
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
        · rw [← List.getD_eq_getElem _ _ hj]; exact ih j hj
    by_cases hlt : i < yNumL.length
    · exact hinv m i hlt
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
  have hlog_le : (yMax * factor + 2 + 1).log2 ≤ (ellCapBound + 1).log2 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_right factor hy_le) 2) 1)
  have hy_cost : stYNumLoopReg.plan.cost s0Y ≤ 3 * m + 1 := by
    change Countdown.charge stYNumFlag stYNumStep (fun _ => 1) m s0Y ≤ _
    exact stCountdown_charge_le_const_one stYNumFlag stYNumStep m s0Y (fun _ => rfl)
  set s0Ell : StEllState := ((n, 0, factor, yMax * factor + 2),
    (yNumL, (List.range n).map (stZeroWord n)))
  have he_cost := stEllLoopReg_cost s0Ell
  dsimp only [s0Ell] at he_cost
  have he_cost' : stEllLoopReg.plan.cost s0Ell ≤ n * (5 * (ellCapBound + 1).log2 + 29) + 1 :=
    he_cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 1)
  dsimp only [stBuildTaFlatRegion, stBuildEllRegion, stBuildYNumRegion, stBuildEllFromYRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  have h1 : stBuildEllRegion.plan.cost p ≤
      18 * n + 7 * m + n * (5 * (ellCapBound + 1).log2 + 29) + 38 := by
    dsimp only [stBuildEllRegion, stBuildYNumRegion, stBuildEllFromYRegion]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    have hY : stYNumLoopReg.plan.cost s0Y ≤ 3 * m + 1 := hy_cost
    have hE : stEllLoopReg.plan.cost s0Ell ≤ n * (5 * (ellCapBound + 1).log2 + 29) + 1 := he_cost'
    change ((((((((((1 + (4 * m + 3)) + 1) + (4 * n + 3)) + 1) + (4 * n + 3)) + 1) +
      (3 * n + 4)) + 1) + stYNumLoopReg.plan.cost s0Y) + 1) +
      ((((((1 + (4 * n + 3)) + 1) + (3 * n + 4)) + 1) + stEllLoopReg.plan.cost s0Ell) + 1) ≤ _
    omega
  change (((((((((stBuildEllRegion.plan.cost p + 1) + (3 * (n * k) + 4)) + 1) +
    (3 * (n * k) + 4)) + 1) + (4 * n + 3)) + 1) + (4 * (n * k) + 3)) + 1) ≤ _
  omega

/-- Gate predicate checking that `DualCertOut` is well-formed and within `D_phi_cap`. -/
abbrev StDcGateIn := (StDcCtx × DualCertOut) × (ℕ × List ℕ)

def stDcGatePred (z : StDcGateIn) : Prop :=
  let n := z.1.1.1.1.1; let out := z.1.2; let D_phi_cap := z.2.1
  out.1.1 = 1 ∧ 1 ≤ out.1.2 ∧ out.1.2 ≤ D_phi_cap ∧
    out.2.1.length = n ∧ out.2.2.length = n

private instance : DecidablePred stDcGatePred := fun z => by
  unfold stDcGatePred; infer_instance

private noncomputable def stDcGateProbe : CheckedProbe stDcGatePred :=
  compile_checked_probe(stDcGatePred)

/-- Stages 2 + 3 combined: given `(I_flat, D_phi_cap, xs2, xs3)`, builds `dcFlat`, runs `dcRun`,
gates `DualCertOut`, builds `taFlat`, and runs `taRun`. -/
def stStage23Fn
    (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (taRun : TaRoundFlat × List ℕ → Output)
    (z : RoundCoreFlat × ℕ × List ℕ × List ℕ) : Output :=
  let I_flat := z.1; let D_phi_cap := z.2.1; let xs2 := z.2.2.1; let xs3 := z.2.2.2
  let built := stBuildDualCertFn I_flat
  let out := dcRun (built.2, xs2)
  let gIn : StDcGateIn := ((built.1, out), (D_phi_cap, xs3))
  if stDcGatePred gIn then taRun (stBuildTaFlatFn gIn.1, xs3) else (0, 1, [], [])

noncomputable def stStage23Region
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun)
    {taRun : TaRoundFlat × List ℕ → Output} (taReg : VerifiedRegion taRun) :
    VerifiedRegion (stStage23Fn dcRun taRun) :=
  let rOk : VerifiedRegion (fun z : StDcGateIn => taRun (stBuildTaFlatFn z.1, z.2.2)) :=
    ((verified_moving_action (fun z : StDcGateIn => (z.1, z.2.2)))
      |>.thenDo (stBuildTaFlatRegion.first (List ℕ))
      |>.thenDo taReg).congr (fun _ => rfl)
  let rFail : VerifiedRegion (fun _ : StDcGateIn => ((0, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : StDcGateIn => (0 : ℕ)))
      |>.thenDo stFailOutFromZeroReg).congr (fun _ => rfl)
  ((stBuildDualCertRegion.first (ℕ × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (StDcCtx × DualCertFlat) × (ℕ × List ℕ × List ℕ) =>
        ((z.1.2, z.2.2.1), (z.1.1, z.2.1, z.2.2.2))))
    |>.thenDo (dcReg.first (StDcCtx × ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : DualCertOut × (StDcCtx × ℕ × List ℕ) =>
        (((z.2.1, z.1), (z.2.2.1, z.2.2.2)) : StDcGateIn)))
    |>.thenDo (VerifiedRegion.branch stDcGatePred stDcGateProbe rOk rFail))
    |>.congr (fun _ => rfl)

/-- Input to Stage 1.5 embedding verifier + Stages 2–3 dispatch. -/
abbrev StVerIn := DirectedCutFlat × Output × StCaps × List ℕ × List ℕ

/-- Scalar-unpacked state for `stPreCheckPred` (so `compile_checked_probe` reads scalar fields). -/
abbrev StPreState := (ℕ × ℕ × ℕ × ℕ) × StVerIn

def stPreCheckPred (s : StPreState) : Prop :=
  let flag := s.1.1; let D := s.1.2.1; let k := s.1.2.2.1; let lenE := s.1.2.2.2
  let n := s.2.1.1.1; let caps := s.2.2.2.1
  flag = 1 ∧ 1 ≤ D ∧ D ≤ caps.1.2.2 ∧ 1 ≤ k ∧ k ≤ caps.1.2.1 ∧ lenE = n * k

private instance : DecidablePred stPreCheckPred := fun s => by
  unfold stPreCheckPred; infer_instance

private noncomputable def stPreCheckProbe : CheckedProbe stPreCheckPred :=
  compile_checked_probe(stPreCheckPred)

/-- Linear-ownership output of `stExtractFn` (no copy of `y.2.2.2` left behind!):
`((k, D, eMax), (ePos, eNeg), (dFlat, caps, xs2, xs3))`. -/
abbrev StExtOut :=
  (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (DirectedCutFlat × StCaps × List ℕ × List ℕ)

def stExtractFn (s : StPreState) : StExtOut :=
  let k := s.1.2.2.1; let D := s.1.2.1
  let dFlat := s.2.1; let y := s.2.2.1; let caps := s.2.2.2.1
  let xs2 := s.2.2.2.2.1; let xs3 := s.2.2.2.2.2
  let nk := dFlat.1.1 * k
  let ePos := (List.range nk).map (stExtractPosWord (nk, y.2.2.2))
  let eNeg := (List.range nk).map (stExtractNegWord (nk, y.2.2.2))
  let eMax := (List.range nk).foldl (stEMaxStep (nk, ePos, eNeg)) 0
  ((k, D, eMax), (ePos, eNeg), (dFlat, caps, xs2, xs3))

noncomputable def stExtractRegion : VerifiedRegion stExtractFn :=
  ((verified_moving_action (fun s : StPreState =>
      let k := s.1.2.2.1; let D := s.1.2.1
      let dFlat := s.2.1; let y := s.2.2.1; let caps := s.2.2.2.1
      let xs2 := s.2.2.2.2.1; let xs3 := s.2.2.2.2.2
      ((dFlat.1.1 * k, y.2.2.2), (k, D, dFlat, caps, xs2, xs3))))
    |>.thenDo (stExtractPosReg.first (ℕ × ℕ × DirectedCutFlat × StCaps × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × List ℕ) ×
          (ℕ × ℕ × DirectedCutFlat × StCaps × List ℕ × List ℕ) =>
        (z.1.1, (z.1.2, z.2))))
    |>.thenDo (stExtractNegReg.first
      (List ℕ × ℕ × ℕ × DirectedCutFlat × StCaps × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List (ℕ × ℕ)) × List ℕ) ×
          (List ℕ × ℕ × ℕ × DirectedCutFlat × StCaps × List ℕ × List ℕ) =>
        (((z.1.1.1, z.2.1, z.1.2), (0 : ℕ)), z.2.2)))
    |>.thenDo (stEMaxFoldReg.first (ℕ × ℕ × DirectedCutFlat × StCaps × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) ×
          (ℕ × ℕ × DirectedCutFlat × StCaps × List ℕ × List ℕ) =>
        (((z.2.1, z.2.2.1, z.1.2), (z.1.1.2.1, z.1.1.2.2), z.2.2.2) : StExtOut))))
    |>.congr (fun _ => rfl)

def stEMaxPred (u : StExtOut) : Prop := u.1.2.2 ≤ u.2.2.2.1.1.2.2
private instance : DecidablePred stEMaxPred := fun u => by unfold stEMaxPred; infer_instance
private noncomputable def stEMaxProbe : CheckedProbe stEMaxPred :=
  compile_checked_probe(stEMaxPred)

abbrev StChkOut :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ) × (DirectedCutFlat × StCaps × List ℕ × List ℕ)

private theorem stCent_preserves_e (s : StCentState) :
    let out := Countdown.output stCentRem stCentFlag stCentStep s
    out.2.1 = s.2.1 ∧ out.2.2.1 = s.2.2.1 := by
  have hgen : ∀ (t : ℕ) (st : StCentState),
      let r := Countdown.run stCentFlag stCentStep t st
      r.2.1 = st.2.1 ∧ r.2.2.1 = st.2.2.1 := by
    intro t; induction t with
    | zero => intro st; simp [Countdown.run]
    | succ t ih =>
      intro st; simp only [Countdown.run, stCentFlag, ↓reduceIte]; exact ih (stCentStep st)
  exact hgen s.1.1 s

private theorem stNorm_preserves_e (s : StNormState) :
    let out := Countdown.output stNormRem stNormFlag stNormStep s
    out.2.2.1 = s.2.2.1 ∧ out.2.2.2 = s.2.2.2 := by
  have hgen : ∀ (t : ℕ) (st : StNormState),
      let r := Countdown.run stNormFlag stNormStep t st
      r.2.2.1 = st.2.2.1 ∧ r.2.2.2 = st.2.2.2 := by
    intro t; induction t with
    | zero => intro st; simp [Countdown.run]
    | succ t ih =>
      intro st; simp only [Countdown.run, stNormFlag, ↓reduceIte]
      have h := ih (stNormStep st)
      have hs : (stNormStep st).2.2.1 = st.2.2.1 ∧ (stNormStep st).2.2.2 = st.2.2.2 := by
        unfold stNormStep; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
      exact ⟨h.1.trans hs.1, h.2.trans hs.2⟩
  exact hgen s.1.1 s

def stCentNormFn (u : StExtOut) : StChkOut :=
  let k := u.1.1; let D := u.1.2.1; let eMax := u.1.2.2
  let ePos := u.2.1.1; let eNeg := u.2.1.2
  let dFlat := u.2.2.1; let n := dFlat.1.1
  let cCap := n * eMax + 2
  let sP0 := (List.range k).map (stZeroWord k)
  let sN0 := (List.range k).map (stZeroWord k)
  let cOut := Countdown.output stCentRem stCentFlag stCentStep
    ((n * k, 0, 0, k, cCap), (ePos, eNeg, sP0, sN0))
  let centOk := (List.range k).foldl (stCentEqStep (k, cOut.2.2.2.1, cOut.2.2.2.2)) 1
  let nCap := n * k * eMax * eMax + 2
  let nOut := Countdown.output stNormRem stNormFlag stNormStep
    ((n * k, 0, 0, k), (0, 0, 0, nCap), (ePos, eNeg))
  ((k, D, centOk, nOut.2.1.2.1, nOut.2.1.2.2.1), (ePos, eNeg), u.2.2)

noncomputable def stCentNormRegion : VerifiedRegion stCentNormFn :=
  ((verified_moving_action (fun u : StExtOut => (u.1.1, u)))
    |>.thenDo (stZeroArrReg.first StExtOut)
    |>.thenDo (verified_moving_action (fun z : (ℕ × List ℕ) × StExtOut =>
      (z.1.1, (z.1.2, z.2))))
    |>.thenDo (stZeroArrReg.first (List ℕ × StExtOut))
    |>.thenDo (verified_moving_action (fun z : (ℕ × List ℕ) × (List ℕ × StExtOut) =>
      let sN0 := z.1.2; let sP0 := z.2.1; let u := z.2.2
      let n := u.2.2.1.1.1; let k := u.1.1; let eMax := u.1.2.2
      let cCap := n * eMax + 2
      ((((n * k, 0, 0, k, cCap), (u.2.1.1, u.2.1.2, sP0, sN0)) : StCentState),
        (u.1, u.2.2))))
    |>.thenDo (stCentLoopReg.first
      ((ℕ × ℕ × ℕ) × (DirectedCutFlat × StCaps × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : StCentState × ((ℕ × ℕ × ℕ) × (DirectedCutFlat × StCaps × List ℕ × List ℕ)) =>
        (((z.2.1.1, z.1.2.2.2.1, z.1.2.2.2.2), (1 : ℕ)),
          (z.2.1, z.1.2.1, z.1.2.2.1, z.2.2))))
    |>.thenDo (stCentEqFoldReg.first
      ((ℕ × ℕ × ℕ) × List ℕ × List ℕ × (DirectedCutFlat × StCaps × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : ((ℕ × List ℕ × List ℕ) × ℕ) ×
          ((ℕ × ℕ × ℕ) × List ℕ × List ℕ × (DirectedCutFlat × StCaps × List ℕ × List ℕ)) =>
        let centOk := z.1.2; let k := z.2.1.1; let D := z.2.1.2.1; let eMax := z.2.1.2.2
        let ePos := z.2.2.1; let eNeg := z.2.2.2.1; let rest := z.2.2.2.2
        let n := rest.1.1.1; let nCap := n * k * eMax * eMax + 2
        ((((n * k, 0, 0, k), (0, 0, 0, nCap), (ePos, eNeg)) : StNormState),
          (k, D, centOk, rest))))
    |>.thenDo (stNormLoopReg.first
      (ℕ × ℕ × ℕ × (DirectedCutFlat × StCaps × List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : StNormState × (ℕ × ℕ × ℕ × (DirectedCutFlat × StCaps × List ℕ × List ℕ)) =>
        let nOut := z.1; let k := z.2.1; let D := z.2.2.1; let centOk := z.2.2.2.1
        let rest := z.2.2.2.2
        (((k, D, centOk, nOut.2.1.2.1, nOut.2.1.2.2.1),
          (nOut.2.2.1, nOut.2.2.2), rest) : StChkOut))))
    |>.congr (fun u => by
      dsimp only [stCentNormFn]
      have hc := stCent_preserves_e
        ((u.2.2.1.1.1 * u.1.1, 0, 0, u.1.1, u.2.2.1.1.1 * u.1.2.2 + 2),
          (u.2.1.1, u.2.1.2, (List.range u.1.1).map (stZeroWord u.1.1),
            (List.range u.1.1).map (stZeroWord u.1.1)))
      have hn := stNorm_preserves_e
        ((u.2.2.1.1.1 * u.1.1, 0, 0, u.1.1),
          (0, 0, 0, u.2.2.1.1.1 * u.1.1 * u.1.2.2 * u.1.2.2 + 2),
          (u.2.1.1, u.2.1.2))
      simp only [hc.1, hc.2, hn.1, hn.2])

def stFinalPred (w : StChkOut) : Prop :=
  let centOk := w.1.2.2.1; let normNum := w.1.2.2.2.1; let vSqMax := w.1.2.2.2.2
  let n := w.2.2.1.1.1
  centOk = 1 ∧ 1 ≤ normNum ∧ 3 * n * vSqMax ≤ 2560 * normNum

private instance : DecidablePred stFinalPred := fun w => by unfold stFinalPred; infer_instance
private noncomputable def stFinalProbe : CheckedProbe stFinalPred :=
  compile_checked_probe(stFinalPred)

def stAssembleRoundFlat (w : StChkOut) : RoundCoreFlat :=
  let k := w.1.1; let D := w.1.2.1
  let ePos := w.2.1.1; let eNeg := w.2.1.2; let dFlat := w.2.2.1
  let n := dFlat.1.1; let m := dFlat.1.2.1; let U_d := dFlat.1.2.2.1
  let delta := dFlat.1.2.2.2.1
  (((n, m, U_d, k, D), (2560, 3, delta, U_d)),
    (dFlat.2.1, dFlat.2.2.1, dFlat.2.2.2.2.1, dFlat.2.2.2.2.2, dFlat.2.2.2.1, ePos, eNeg))

def stVerifyAndRunFn
    (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (taRun : TaRoundFlat × List ℕ → Output)
    (z : StVerIn) : Output :=
  let s : StPreState := ((z.2.1.1, z.2.1.2.1, (z.2.1.2.2.1.getD 1 (0, 0)).1, z.2.1.2.2.2.length), z)
  if stPreCheckPred s then
    let u := stExtractFn s
    if stEMaxPred u then
      let w := stCentNormFn u
      if stFinalPred w then
        stStage23Fn dcRun taRun (stAssembleRoundFlat w, w.2.2.2.1.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2)
      else (0, 1, [], [])
    else (0, 1, [], [])
  else (0, 1, [], [])

noncomputable def stVerifyAndRunRegion
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun)
    {taRun : TaRoundFlat × List ℕ → Output} (taReg : VerifiedRegion taRun) :
    VerifiedRegion (stVerifyAndRunFn dcRun taRun) :=
  let rUnpack : VerifiedRegion (fun z : StVerIn =>
      (((z.2.1.1, z.2.1.2.1, (z.2.1.2.2.1.getD 1 (0, 0)).1, z.2.1.2.2.2.length), z) :
        StPreState)) :=
    verified_moving_action (fun z : StVerIn =>
      (((z.2.1.1, z.2.1.2.1, (z.2.1.2.2.1.getD 1 (0, 0)).1, z.2.1.2.2.2.length), z) :
        StPreState))
  let rFinalOk : VerifiedRegion (fun w : StChkOut =>
      stStage23Fn dcRun taRun
        (stAssembleRoundFlat w, w.2.2.2.1.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2)) :=
    ((verified_moving_action (fun w : StChkOut =>
        (stAssembleRoundFlat w, w.2.2.2.1.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2)))
      |>.thenDo (stStage23Region dcReg taReg)).congr (fun _ => rfl)
  let rFailChk : VerifiedRegion (fun _ : StChkOut => ((0, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : StChkOut => (0 : ℕ)))
      |>.thenDo stFailOutFromZeroReg).congr (fun _ => rfl)
  let rFailExt : VerifiedRegion (fun _ : StExtOut => ((0, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : StExtOut => (0 : ℕ)))
      |>.thenDo stFailOutFromZeroReg).congr (fun _ => rfl)
  let rFailPre : VerifiedRegion (fun _ : StPreState => ((0, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : StPreState => (0 : ℕ)))
      |>.thenDo stFailOutFromZeroReg).congr (fun _ => rfl)
  let rEMaxOk :=
    (stCentNormRegion
      |>.thenDo (VerifiedRegion.branch stFinalPred stFinalProbe rFinalOk rFailChk)).congr
      (fun _ => rfl)
  let rPreOk :=
    (stExtractRegion
      |>.thenDo (VerifiedRegion.branch stEMaxPred stEMaxProbe rEMaxOk rFailExt)).congr
      (fun _ => rfl)
  (rUnpack |>.thenDo (VerifiedRegion.branch stPreCheckPred stPreCheckProbe rPreOk rFailPre)).congr
    (fun _ => rfl)

def stIsBiPred (z : (ℕ × UnifiedVertexCutData.UnifiedFlat) × List ℕ) : Prop := z.1.1 = 1
private instance : DecidablePred stIsBiPred := fun z => by unfold stIsBiPred; infer_instance
private noncomputable def stIsBiProbe : CheckedProbe stIsBiPred :=
  compile_checked_probe(stIsBiPred)

/-- Pure Stage 0–3 pipeline on `(uf, xs)` assuming `uf` passed `stBiCheckKeepFn`. -/
def stBiBranchFn (P : StParams)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (taRun : TaRoundFlat × List ℕ → Output)
    (z : (ℕ × UnifiedVertexCutData.UnifiedFlat) × List ℕ) : Output :=
  let uf := z.1.2; let xs := z.2
  let dFlat := (unifiedBuildInvDegKeepFn uf).1
  let specFlat := cutToSpectralFlat dFlat
  let caps := stCapsFn P (uf.1.1, uf.1.2.1, uf.1.2.2.1)
  let xs1 := dcSliceBits 0 caps.1.1 xs
  let xs2 := dcSliceBits caps.1.1 caps.2.1 xs
  let xs3 := dcSliceBits (caps.1.1 + caps.2.1) caps.2.2.2 xs
  let ySolve := solveRun (specFlat, xs1)
  stVerifyAndRunFn dcRun taRun (dFlat, ySolve, caps, xs2, xs3)

noncomputable def stBiBranchRegion (P : StParams)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun)
    {taRun : TaRoundFlat × List ℕ → Output} (taReg : VerifiedRegion taRun) :
    VerifiedRegion (stBiBranchFn P solveRun dcRun taRun) :=
  ((verified_moving_action (fun z : (ℕ × UnifiedVertexCutData.UnifiedFlat) × List ℕ =>
      (z.1.2, z.2)))
    |>.thenDo (unifiedBuildInvDegKeepReg.first (List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × UnifiedVertexCutData.UnifiedFlat) × List ℕ =>
        (z.1.1, (z.1.2, z.2))))
    |>.thenDo (cutToSpectralFlatKeepRegion.first (UnifiedVertexCutData.UnifiedFlat × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (DirectedCutFlat × DirectedSpectralFlat) ×
          (UnifiedVertexCutData.UnifiedFlat × List ℕ) =>
        let uf := z.2.1
        ((uf.1.1, uf.1.2.1, uf.1.2.2.1), (z.1.1, z.1.2, z.2.2))))
    |>.thenDo ((stCapsRegion P).first (DirectedCutFlat × DirectedSpectralFlat × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : StCaps × (DirectedCutFlat × DirectedSpectralFlat × List ℕ) =>
        (((0, z.1.1.1), z.2.2.2), (z.1, z.2.1, z.2.2.1))))
    |>.thenDo (stSliceReg.first (StCaps × DirectedCutFlat × DirectedSpectralFlat))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) × (StCaps × DirectedCutFlat × DirectedSpectralFlat) =>
        let caps := z.2.1; let xs := z.1.1.2; let xs1 := z.1.2
        (((caps.1.1, caps.2.1), xs), (caps, z.2.2.1, z.2.2.2, xs1))))
    |>.thenDo (stSliceReg.first (StCaps × DirectedCutFlat × DirectedSpectralFlat × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (StCaps × DirectedCutFlat × DirectedSpectralFlat × List ℕ) =>
        let caps := z.2.1; let xs := z.1.1.2; let xs2 := z.1.2
        (((caps.1.1 + caps.2.1, caps.2.2.2), xs), (caps, z.2.2.1, z.2.2.2.1, z.2.2.2.2, xs2))))
    |>.thenDo (stSliceReg.first
      (StCaps × DirectedCutFlat × DirectedSpectralFlat × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : (((ℕ × ℕ) × List ℕ) × List ℕ) ×
          (StCaps × DirectedCutFlat × DirectedSpectralFlat × List ℕ × List ℕ) =>
        let xs3 := z.1.2; let caps := z.2.1; let dFlat := z.2.2.1
        let specFlat := z.2.2.2.1; let xs1 := z.2.2.2.2.1; let xs2 := z.2.2.2.2.2
        ((specFlat, xs1), (dFlat, caps, xs2, xs3))))
    |>.thenDo (solveReg.first (DirectedCutFlat × StCaps × List ℕ × List ℕ))
    |>.thenDo (verified_moving_action
      (fun z : Output × (DirectedCutFlat × StCaps × List ℕ × List ℕ) =>
        ((z.2.1, z.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2) : StVerIn)))
    |>.thenDo (stVerifyAndRunRegion dcReg taReg))
    |>.congr (fun _ => rfl)

/-- Full end-to-end parameter-free Word-RAM `T_a`-rounded spectral cut on raw
`(encode x, xs)` for `UnifiedVertexCutInput`. -/
def stFullRunFn (P : StParams)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (taRun : TaRoundFlat × List ℕ → Output)
    (p : List ℕ × List ℕ) : Output :=
  let uf := parseUnifiedVertexCut p.1
  let bi := stBiCheckKeepFn uf
  if stIsBiPred (bi, p.2) then stBiBranchFn P solveRun dcRun taRun (bi, p.2)
  else (1, 1, [], [])

noncomputable def stFullRegionImpl (P : StParams)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun)
    {taRun : TaRoundFlat × List ℕ → Output} (taReg : VerifiedRegion taRun) :
    VerifiedRegion (stFullRunFn P solveRun dcRun taRun) :=
  let rTriv : VerifiedRegion (fun _ : (ℕ × UnifiedVertexCutData.UnifiedFlat) × List ℕ =>
      ((1, 1, [], []) : Output)) :=
    ((verified_moving_action (fun _ : (ℕ × UnifiedVertexCutData.UnifiedFlat) × List ℕ => (0 : ℕ)))
      |>.thenDo stTrivOutFromZeroReg).congr (fun _ => rfl)
  ((parseUnifiedVertexCutRegion.first (List ℕ))
    |>.thenDo (stBiCheckKeepRegion.first (List ℕ))
    |>.thenDo (VerifiedRegion.branch stIsBiPred stIsBiProbe
      (stBiBranchRegion P solveReg dcReg taReg) rTriv))
    |>.congr (fun _ => rfl)

/-! ### Stage 4.1: Polylog Cap Bounds, Input Metrics, and `stCapsRegion` Cost -/

private theorem stClog_le_poly (a C b d : ℕ) (h : a ≤ C * b ^ d) (_hb : 2 ≤ b) :
    Nat.clog 2 a ≤ (C.log2 + 2) + d * Nat.clog 2 b := by
  have h1 : C ≤ 2 ^ (C.log2 + 1) := by
    by_cases hC : C = 0
    · subst hC; exact Nat.zero_le _
    · rw [Nat.log2_eq_log_two]
      exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  have h2 : b ≤ 2 ^ Nat.clog 2 b := Nat.le_pow_clog (by decide) b
  have h3 : a ≤ 2 ^ ((C.log2 + 1) + d * Nat.clog 2 b) := by
    rw [pow_add, Nat.mul_comm d, pow_mul]
    exact h.trans (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 d))
  exact (Nat.clog_le_of_le_pow h3).trans (by omega)

private theorem stInputMetric_listNat_le (l : List ℕ) (B : ℕ) (hlen : l.length + 1 ≤ B)
    (hmem : ∀ a ∈ l, a ≤ B) : inputMetric l ≤ 2 * B := by
  have h0 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_list_nat_le l B hmem
  omega

private theorem stInputMetric_spectralFlat_le (x : SpectralSolveInput) :
    inputMetric (DirectedSpectralData.toFlat x.1) ≤ 25 * x.1.R ^ 2 := by
  rcases x with ⟨dS, hS⟩
  dsimp only
  have hR4 : 4 ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hR_le_sq : dS.R ≤ dS.R ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) dS.R
  have hnR : dS.n ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hmR : dS.m ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hnm1 : dS.n + dS.m + 1 ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hUR : dS.U ≤ dS.R := by unfold DirectedSpectralData.R; omega
  have hU2 : dS.U ^ 2 ≤ dS.R ^ 2 := Nat.pow_le_pow_left hUR 2
  have hnat : ∀ v : ℕ, v ≤ dS.R ^ 2 → inputMetric v ≤ dS.R ^ 2 + 1 := fun v hv => by
    rw [BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_nat]; omega
  have hhdr : inputMetric (DirectedSpectralData.toFlat dS).1 ≤ 10 * dS.R ^ 2 := by
    have h1 := hnat dS.n (hnR.trans hR_le_sq)
    have h2 := hnat dS.m (hmR.trans hR_le_sq)
    have h3 := hnat dS.U (hUR.trans hR_le_sq)
    have h4 := hnat dS.eps ((hS.eps_le.trans hUR).trans hR_le_sq)
    have h5 := hnat dS.delta ((hS.delta_le.trans hUR).trans hR_le_sq)
    have h6 := hnat dS.kappaNum (hS.kappaNum_le.trans hU2)
    have h7 := hnat dS.kappaDen ((hS.kappaDen_le.trans hUR).trans hR_le_sq)
    dsimp only [DirectedSpectralData.toFlat]
    have p1 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le dS.n
      (dS.m, dS.U, dS.eps, dS.delta, dS.kappaNum, dS.kappaDen)
    have p2 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le dS.m
      (dS.U, dS.eps, dS.delta, dS.kappaNum, dS.kappaDen)
    have p3 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le dS.U
      (dS.eps, dS.delta, dS.kappaNum, dS.kappaDen)
    have p4 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le dS.eps
      (dS.delta, dS.kappaNum, dS.kappaDen)
    have p5 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le dS.delta
      (dS.kappaNum, dS.kappaDen)
    have p6 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le
      dS.kappaNum dS.kappaDen
    omega
  have harr : inputMetric (DirectedSpectralData.toFlat dS).2 ≤ 15 * dS.R ^ 2 := by
    have htail : inputMetric (List.ofFn fun e : Fin dS.m => (dS.tail e).val) ≤ 2 * dS.R ^ 2 := by
      refine stInputMetric_listNat_le _ (dS.R ^ 2) (by simp; omega) fun a ha => ?_
      rw [List.mem_ofFn] at ha; rcases ha with ⟨e, rfl⟩
      have := (le_of_lt (dS.tail e).isLt).trans (hnR.trans hR_le_sq); omega
    have hhead : inputMetric (List.ofFn fun e : Fin dS.m => (dS.head e).val) ≤ 2 * dS.R ^ 2 := by
      refine stInputMetric_listNat_le _ (dS.R ^ 2) (by simp; omega) fun a ha => ?_
      rw [List.mem_ofFn] at ha; rcases ha with ⟨e, rfl⟩
      have := (le_of_lt (dS.head e).isLt).trans (hnR.trans hR_le_sq); omega
    have hcE : inputMetric (List.ofFn dS.cENum) ≤ 2 * dS.R ^ 2 := by
      refine stInputMetric_listNat_le _ (dS.R ^ 2) (by simp; omega) fun a ha => ?_
      rw [List.mem_ofFn] at ha; rcases ha with ⟨e, rfl⟩
      exact (hS.cE_le e).trans hU2
    have hpi : inputMetric (List.ofFn dS.piNum) ≤ 2 * dS.R ^ 2 := by
      refine stInputMetric_listNat_le _ (dS.R ^ 2) (by simp; omega) fun a ha => ?_
      rw [List.mem_ofFn] at ha; rcases ha with ⟨v, rfl⟩
      exact (hS.pi_le v).trans hU2
    have hcV : inputMetric (List.ofFn dS.cVNum) ≤ 2 * dS.R ^ 2 := by
      refine stInputMetric_listNat_le _ (dS.R ^ 2) (by simp; omega) fun a ha => ?_
      rw [List.mem_ofFn] at ha; rcases ha with ⟨v, rfl⟩
      exact (hS.cV_le v).trans hU2
    dsimp only [DirectedSpectralData.toFlat]
    have p1 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le
      (List.ofFn fun e : Fin dS.m => (dS.tail e).val)
      (List.ofFn fun e : Fin dS.m => (dS.head e).val, List.ofFn dS.cENum,
        List.ofFn dS.piNum, List.ofFn dS.cVNum)
    have p2 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le
      (List.ofFn fun e : Fin dS.m => (dS.head e).val)
      (List.ofFn dS.cENum, List.ofFn dS.piNum, List.ofFn dS.cVNum)
    have p3 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le
      (List.ofFn dS.cENum) (List.ofFn dS.piNum, List.ofFn dS.cVNum)
    have p4 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le
      (List.ofFn dS.piNum) (List.ofFn dS.cVNum)
    omega
  have hp := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_prod_le
    (DirectedSpectralData.toFlat dS).1 (DirectedSpectralData.toFlat dS).2
  change inputMetric ((DirectedSpectralData.toFlat dS).1, (DirectedSpectralData.toFlat dS).2) ≤ _
  omega

private theorem stInputMetric_sliceBits_le (off len : ℕ) (xs : List ℕ) :
    inputMetric (dcSliceBits off len xs) ≤ len + 2 := by
  have h0 := BlockFlow.Word.Program.RefineRegion.StageBounds.inputMetric_list_nat_le
    (dcSliceBits off len xs) 1 fun a ha => by
      unfold dcSliceBits at ha
      rw [List.mem_map] at ha; rcases ha with ⟨_, _, rfl⟩
      split_ifs <;> omega
  have hlen : (dcSliceBits off len xs).length = len := by simp [dcSliceBits]
  omega

private theorem stOutput_mem_le_inputMetric (y : Output) :
    y.2.1 ≤ inputMetric y ∧
    ∀ p ∈ y.2.2.2, p.1 ≤ inputMetric y ∧ p.2 ≤ inputMetric y := by
  have hge : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) y, w ≤ inputMetric y := by
    intro w hw
    unfold inputMetric
    have hfold : ∀ (L : List ℕ) (acc : ℕ), w ∈ L → w ≤ L.foldr max acc := by
      intro L; induction L with
      | nil => intro _ h; cases h
      | cons a t ih =>
        intro acc h
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp h with rfl | ht
        · exact le_max_left _ _
        · exact (ih acc ht).trans (le_max_right _ _)
    exact hfold _ _ hw
  have hcode : Formalgo.Code.encode (Value := ℕ) y =
      [y.1] ++ ([y.2.1] ++ (Formalgo.Code.encode (Value := ℕ) y.2.2.1 ++
        Formalgo.Code.encode (Value := ℕ) y.2.2.2)) := rfl
  refine ⟨hge y.2.1 (by rw [hcode]; simp), fun p hp => ?_⟩
  have hpair_mem : ∀ (L : List (ℕ × ℕ)) (q : ℕ × ℕ), q ∈ L →
      q.1 ∈ Formalgo.Code.encode (Value := ℕ) L ∧ q.2 ∈ Formalgo.Code.encode (Value := ℕ) L := by
    intro L q hq
    change q.1 ∈ L.length :: L.flatMap (Formalgo.Code.encode (Value := ℕ)) ∧
           q.2 ∈ L.length :: L.flatMap (Formalgo.Code.encode (Value := ℕ))
    refine ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, hq, ?_⟩),
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q, hq, ?_⟩)⟩
    · change q.1 ∈ [q.1] ++ [q.2]; simp
    · change q.2 ∈ [q.1] ++ [q.2]; simp
  have hm := hpair_mem y.2.2.2 p hp
  exact ⟨hge p.1 (by rw [hcode]; simp [hm.1]), hge p.2 (by rw [hcode]; simp [hm.2])⟩

private theorem stDualCertOut_mem_le_inputMetric (out : DualCertOut) :
    out.1.2 ≤ inputMetric out ∧
    (∀ a ∈ out.2.1, a ≤ inputMetric out) ∧
    (∀ a ∈ out.2.2, a ≤ inputMetric out) := by
  have hge : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) out, w ≤ inputMetric out := by
    intro w hw
    unfold inputMetric
    have hfold : ∀ (L : List ℕ) (acc : ℕ), w ∈ L → w ≤ L.foldr max acc := by
      intro L; induction L with
      | nil => intro _ h; cases h
      | cons a t ih =>
        intro acc h
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp h with rfl | ht
        · exact le_max_left _ _
        · exact (ih acc ht).trans (le_max_right _ _)
    exact hfold _ _ hw
  have hlist_mem : ∀ (L : List ℕ) (a : ℕ), a ∈ L → a ∈ Formalgo.Code.encode (Value := ℕ) L := by
    intro L a ha
    change a ∈ L.length :: L.flatMap (Formalgo.Code.encode (Value := ℕ))
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, ha, by change a ∈ [a]; simp⟩)
  have hcode : Formalgo.Code.encode (Value := ℕ) out =
      ([out.1.1] ++ [out.1.2]) ++
        (Formalgo.Code.encode (Value := ℕ) out.2.1 ++
         Formalgo.Code.encode (Value := ℕ) out.2.2) := rfl
  refine ⟨hge out.1.2 (by rw [hcode]; simp),
    fun a ha => hge a (by rw [hcode]; simp [hlist_mem out.2.1 a ha]),
    fun a ha => hge a (by rw [hcode]; simp [hlist_mem out.2.2 a ha])⟩

/-- Named intermediate cap quantities for `stCapsFn P hdr` (computed linearly once so `whnf`
never duplicates subterms). -/
structure StCapNums where
  R_S : ℕ
  L1 : ℕ
  k_cap : ℕ
  M_cap : ℕ
  R_I : ℕ
  qNumCap : ℕ
  qDenCap : ℕ
  dEllCap : ℕ
  wMaxCap : ℕ
  R_dc_cap : ℕ
  L2 : ℕ
  D_phi_cap : ℕ
  dYCap : ℕ
  gapCap : ℕ
  ellMaxCap : ℕ
  U_ta_cap : ℕ
  L3 : ℕ

def stCapNums (P : StParams) (hdr : ℕ × ℕ × ℕ) : StCapNums :=
  let n := hdr.1; let m := hdr.2.1; let U := hdr.2.2
  let K := if 3 ≤ U then U else 3
  let U_d := n * K
  let halfScale := (m + 1) * n * (n + 2) * U_d * U_d * U_d * U_d
  let R_S := 2 * (2 + n + m + U_d * (2 * halfScale))
  let logRS := Nat.clog 2 R_S + 1
  let L1 := P.C_ts * (2187 * (n + m + 1)) * logRS ^ P.d_ts
  let k_cap0 := P.C_ks * (3 * logRS) ^ P.d_ks
  let k_cap := if k_cap0 ≤ 1 then 1 else k_cap0
  let M_cap := P.C_ms * (30 * R_S * R_S + L1 + 4) ^ P.d_ms
  let R_I := 128 + 2 * (2 + n + m + U_d + k_cap + M_cap + M_cap + 2560 + 3 + U_d + U_d)
  let R_I3 := R_I * R_I * R_I
  let qNumCap := 32 * R_I3
  let qDenCap := 33 * R_I3
  let dEllCap := (M_cap * qDenCap) * (M_cap * qDenCap)
  let wMaxCap := qNumCap * qNumCap * (k_cap * (2 * M_cap) * (2 * M_cap) + 1)
  let R_dc_cap := 4 * (128 + n + m + U_d + wMaxCap + dEllCap)
  let logRdc := Nat.clog 2 R_dc_cap + 1
  let L2 := P.C_td * (n + m + 1) * logRdc ^ P.d_td
  let D_phi_cap := P.C_md * (R_dc_cap + 2) ^ P.d_md
  let dYCap := dEllCap * D_phi_cap
  let gapCap := wMaxCap * D_phi_cap + 2 * dEllCap * D_phi_cap
  let ellMaxCap := 2 * gapCap * dYCap * (U_d * U_d) + 2
  let U_ta_cap := 128 + 2 * (2 + n + m + k_cap + 2560 + U_d + M_cap * qDenCap +
    U_d * dYCap + qNumCap * M_cap + ellMaxCap)
  let logRta := Nat.clog 2 U_ta_cap + 1
  let L3 := P.C_tt * (n + m + 1) * (k_cap + 1) * logRta ^ P.d_tt
  ⟨R_S, L1, k_cap, M_cap, R_I, qNumCap, qDenCap, dEllCap, wMaxCap, R_dc_cap, L2, D_phi_cap,
    dYCap, gapCap, ellMaxCap, U_ta_cap, L3⟩

theorem stCapsFn_eq_nums (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    stCapsFn P hdr = ((cn.L1, cn.k_cap, cn.M_cap), (cn.L2, cn.D_phi_cap, cn.L3)) := rfl

private theorem stCapsRegion_cost (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    (stCapsRegion P).plan.cost hdr ≤
      2 * (cn.R_S.log2 + cn.R_dc_cap.log2 + cn.U_ta_cap.log2) +
      2 * (P.d_ts + P.d_ks + P.d_ms + P.d_td + P.d_md + P.d_tt) + 70 := by
  set cn := stCapNums P hdr
  have hcl : ∀ v : ℕ, ceilLogRegion.plan.cost v = 2 * v.log2 + 6 := fun _ => rfl
  have ht : (BlockFlow.MaxFlow.Public.Write.tableRegion
      [P.C_ts, P.C_ms, P.C_ks, P.C_td, P.C_md, P.C_tt]).plan.cost 0 = 15 := by
    rw [BlockFlow.MaxFlow.Public.Write.table_cost]; rfl
  have hp1 := powNatRegion_cost_le P.d_ts (Nat.clog 2 cn.R_S + 1)
  have hp2 := powNatRegion_cost_le P.d_ks (3 * (Nat.clog 2 cn.R_S + 1))
  have hp3 := powNatRegion_cost_le P.d_ms (30 * cn.R_S * cn.R_S + cn.L1 + 4)
  have hp4 := powNatRegion_cost_le P.d_td (Nat.clog 2 cn.R_dc_cap + 1)
  have hp5 := powNatRegion_cost_le P.d_md (cn.R_dc_cap + 2)
  have hp6 := powNatRegion_cost_le P.d_tt (Nat.clog 2 cn.U_ta_cap + 1)
  have hc1 : (stCaps1Region P).plan.cost hdr ≤
      2 * cn.R_S.log2 + 2 * (P.d_ts + P.d_ks + P.d_ms) + 35 := by
    dsimp only [stCaps1Region]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    change ((((((((((1 +
      (BlockFlow.MaxFlow.Public.Write.tableRegion
        [P.C_ts, P.C_ms, P.C_ks, P.C_td, P.C_md, P.C_tt]).plan.cost 0) + 1) +
      ceilLogRegion.plan.cost cn.R_S) + 1) +
      (powNatRegion P.d_ts).plan.cost (Nat.clog 2 cn.R_S + 1)) + 1) +
      (powNatRegion P.d_ks).plan.cost (3 * (Nat.clog 2 cn.R_S + 1))) + 1) +
      (powNatRegion P.d_ms).plan.cost (30 * cn.R_S * cn.R_S + cn.L1 + 4)) + 1) ≤ _
    rw [ht, hcl cn.R_S]; omega
  have hc2 : (stCaps2Region P).plan.cost (stCaps1Fn P hdr) ≤
      2 * cn.R_dc_cap.log2 + 2 * cn.U_ta_cap.log2 + 2 * (P.d_td + P.d_md + P.d_tt) + 35 := by
    dsimp only [stCaps2Region]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    change ((((((((((1 + ceilLogRegion.plan.cost cn.R_dc_cap) + 1) +
      (powNatRegion P.d_td).plan.cost (Nat.clog 2 cn.R_dc_cap + 1)) + 1) +
      (powNatRegion P.d_md).plan.cost (cn.R_dc_cap + 2)) + 1) +
      ceilLogRegion.plan.cost cn.U_ta_cap) + 1) +
      (powNatRegion P.d_tt).plan.cost (Nat.clog 2 cn.U_ta_cap + 1)) + 1) ≤ _
    rw [hcl cn.R_dc_cap, hcl cn.U_ta_cap]; omega
  dsimp only [stCapsRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost]
  omega

private theorem stCapNums_L1 (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    cn.L1 = P.C_ts * (2187 * (hdr.1 + hdr.2.1 + 1)) * (Nat.clog 2 cn.R_S + 1) ^ P.d_ts := rfl

private theorem stCapNums_k_cap (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    cn.k_cap = if P.C_ks * (3 * (Nat.clog 2 cn.R_S + 1)) ^ P.d_ks ≤ 1 then 1
      else P.C_ks * (3 * (Nat.clog 2 cn.R_S + 1)) ^ P.d_ks := rfl

private theorem stCapNums_M_cap (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    cn.M_cap = P.C_ms * (30 * cn.R_S * cn.R_S + cn.L1 + 4) ^ P.d_ms := rfl

private theorem stCapNums_R_I (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    let U_d := hdr.1 * if 3 ≤ hdr.2.2 then hdr.2.2 else 3
    cn.R_I = 128 + 2 * (2 + hdr.1 + hdr.2.1 + U_d + cn.k_cap + cn.M_cap + cn.M_cap +
      2560 + 3 + U_d + U_d) := rfl

private theorem stCapNums_qNum (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr; cn.qNumCap = 32 * (cn.R_I * cn.R_I * cn.R_I) := rfl

private theorem stCapNums_qDen (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr; cn.qDenCap = 33 * (cn.R_I * cn.R_I * cn.R_I) := rfl

private theorem stCapNums_dEll (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr; cn.dEllCap = (cn.M_cap * cn.qDenCap) * (cn.M_cap * cn.qDenCap) := rfl

private theorem stCapNums_wMax (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    cn.wMaxCap = cn.qNumCap * cn.qNumCap * (cn.k_cap * (2 * cn.M_cap) * (2 * cn.M_cap) + 1) := rfl

private theorem stCapNums_Rdc (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    let U_d := hdr.1 * if 3 ≤ hdr.2.2 then hdr.2.2 else 3
    cn.R_dc_cap = 4 * (128 + hdr.1 + hdr.2.1 + U_d + cn.wMaxCap + cn.dEllCap) := rfl

private theorem stCapNums_L2 (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    cn.L2 = P.C_td * (hdr.1 + hdr.2.1 + 1) * (Nat.clog 2 cn.R_dc_cap + 1) ^ P.d_td := rfl

private theorem stCapNums_Dphi (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    cn.D_phi_cap = P.C_md * (cn.R_dc_cap + 2) ^ P.d_md := rfl

private theorem stCapNums_dY (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr; cn.dYCap = cn.dEllCap * cn.D_phi_cap := rfl

private theorem stCapNums_gap (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    cn.gapCap = cn.wMaxCap * cn.D_phi_cap + 2 * cn.dEllCap * cn.D_phi_cap := rfl

private theorem stCapNums_ellMax (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    let U_d := hdr.1 * if 3 ≤ hdr.2.2 then hdr.2.2 else 3
    cn.ellMaxCap = 2 * cn.gapCap * cn.dYCap * (U_d * U_d) + 2 := rfl

private theorem stCapNums_Uta (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    let U_d := hdr.1 * if 3 ≤ hdr.2.2 then hdr.2.2 else 3
    cn.U_ta_cap = 128 + 2 * (2 + hdr.1 + hdr.2.1 + cn.k_cap + 2560 + U_d +
      cn.M_cap * cn.qDenCap + U_d * cn.dYCap + cn.qNumCap * cn.M_cap + cn.ellMaxCap) := rfl

private theorem stCapNums_L3 (P : StParams) (hdr : ℕ × ℕ × ℕ) :
    let cn := stCapNums P hdr
    cn.L3 = P.C_tt * (hdr.1 + hdr.2.1 + 1) * (cn.k_cap + 1) *
      (Nat.clog 2 cn.U_ta_cap + 1) ^ P.d_tt := rfl

/-- Stage 1–2 cap bounds (`R_S, L1, k_cap, M_cap, R_dc_cap, L2, D_phi_cap`). -/
theorem stCaps_stage12_bounds (P : StParams) :
    ∃ (C_L1 C_k C_M d_M C_RI d_RI C_dE d_dE C_wM d_wM C_Rdc d_Rdc C_logRdc C_L2 C_Dp d_Dp : ℕ),
      1 ≤ C_L1 ∧ 1 ≤ C_k ∧ 1 ≤ C_Rdc ∧ 1 ≤ d_Rdc ∧ 1 ≤ C_logRdc ∧ 1 ≤ C_L2 ∧
      ∀ (x : UnifiedVertexCutInput),
        let u := x.1
        let d := u.toInvDegCutData
        let xD := x.toInvDegCutInput
        let xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid xD.2⟩
        let cn := stCapNums P (u.n, u.m, u.U)
        cn.R_S = xS.1.R ∧
        u.R ≤ xS.1.R ∧
        logScale xS ≤ 16 * logScale x ∧
        cn.L1 = P.C_ts * PublicInput.size xS * (logScale xS) ^ P.d_ts ∧
        cn.L1 ≤ C_L1 * (u.n + u.m + 1) * (logScale x) ^ P.d_ts ∧
        P.C_ks * (xS.1.U / xS.1.eps + 1) ^ P.d_ks * (logScale xS) ^ P.d_ks ≤ cn.k_cap ∧
        cn.k_cap ≤ C_k * (logScale x) ^ P.d_ks ∧
        (∀ xs : List ℕ,
          P.C_ms * (inputMetric (DirectedSpectralData.toFlat xS.1) +
            inputMetric (dcSliceBits 0 cn.L1 xs) + PublicInput.R xS + 2) ^ P.d_ms ≤
            cn.M_cap) ∧
        cn.M_cap ≤ C_M * u.R ^ d_M ∧
        cn.R_I ≤ C_RI * u.R ^ d_RI ∧
        cn.dEllCap ≤ C_dE * u.R ^ d_dE ∧
        cn.wMaxCap ≤ C_wM * u.R ^ d_wM ∧
        cn.R_dc_cap ≤ C_Rdc * u.R ^ d_Rdc ∧
        Nat.clog 2 cn.R_dc_cap + 1 ≤ C_logRdc * logScale x ∧
        cn.L2 ≤ C_L2 * (u.n + u.m + 1) * (logScale x) ^ P.d_td ∧
        cn.D_phi_cap ≤ C_Dp * u.R ^ d_Dp := by
  let C_L1 := max 1 (P.C_ts * 2187 * 16 ^ P.d_ts)
  let C_k := max 1 (P.C_ks * 48 ^ P.d_ks + 1)
  let C_M0 := 110000 + C_L1 * 2 ^ P.d_ts
  let d_M0 := max 32 (1 + P.d_ts)
  let C_M := max 1 (P.C_ms * C_M0 ^ P.d_ms)
  let d_M := max 1 (d_M0 * P.d_ms)
  let C_RI := 6000 + 2 * C_k * 2 ^ P.d_ks + 4 * C_M
  let d_RI := max (max 2 P.d_ks) d_M
  let C_dE := (C_M * (33 * C_RI ^ 3)) ^ 2
  let d_dE := 2 * (d_M + 3 * d_RI)
  let C_wM := (32 * C_RI ^ 3) ^ 2 * (4 * C_k * 2 ^ P.d_ks * C_M ^ 2 + 1)
  let d_wM := 6 * d_RI + P.d_ks + 2 * d_M
  let C_Rdc := max 1 (4 * (150 + C_wM + C_dE))
  let d_Rdc := max (max 2 d_wM) d_dE
  let C_logRdc := C_Rdc.log2 + d_Rdc + 3
  let C_L2 := max 1 (P.C_td * C_logRdc ^ P.d_td)
  let C_Dp := max 1 (P.C_md * (C_Rdc + 2) ^ P.d_md)
  let d_Dp := d_Rdc * P.d_md
  refine ⟨C_L1, C_k, C_M, d_M, C_RI, d_RI, C_dE, d_dE, C_wM, d_wM, C_Rdc, d_Rdc, C_logRdc,
    C_L2, C_Dp, d_Dp, le_max_left _ _, le_max_left _ _, le_max_left _ _,
    by dsimp only [d_Rdc]; omega, by dsimp only [C_logRdc]; omega, le_max_left _ _, ?_⟩
  intro x
  set u := x.1
  set d := u.toInvDegCutData
  set xD := x.toInvDegCutInput
  set xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid xD.2⟩
  let cn := stCapNums P (u.n, u.m, u.U)
  set K := if 3 ≤ u.U then u.U else 3
  set U_d := u.n * K
  set halfScale := (u.m + 1) * u.n * (u.n + 2) * U_d * U_d * U_d * U_d
  have hK_eq : K = u.K := by unfold UnifiedVertexCutData.K; dsimp only [K]; split_ifs <;> omega
  have hUd_eq : U_d = d.U := by
    dsimp only [U_d, d, UnifiedVertexCutData.toInvDegCutData]; rw [hK_eq]
  have hRS_def : cn.R_S = 2 * (2 + u.n + u.m + U_d * (2 * halfScale)) := rfl
  have hRS_eq : cn.R_S = xS.1.R := by
    rw [hRS_def]
    change 2 * (2 + u.n + u.m + U_d * (2 * halfScale)) =
      2 * (2 + d.n + d.m + d.U * (2 * ((d.m + 1) * d.n * (d.n + 2) * d.U ^ 4)))
    have hdn : d.n = u.n := rfl
    have hdm : d.m = u.m := rfl
    rw [hdn, hdm, hUd_eq]; dsimp only [halfScale]; rw [hUd_eq]; ring
  have hR_ge8 : 8 ≤ u.R := by
    have hn2 : 2 ≤ u.n := x.2.n_ge_two; have hU1 : 1 ≤ u.U := x.2.U_pos
    unfold UnifiedVertexCutData.R; omega
  have hR1 : 1 ≤ u.R := by omega
  have hnR : u.n ≤ u.R := by unfold UnifiedVertexCutData.R; omega
  have hmR : u.m ≤ u.R := by unfold UnifiedVertexCutData.R; omega
  have hnm1R : u.n + u.m + 1 ≤ u.R := by unfold UnifiedVertexCutData.R; omega
  have hKR : u.K ≤ u.R := by
    unfold UnifiedVertexCutData.K UnifiedVertexCutData.R; have := x.2.n_ge_two; omega
  have hUd_le : U_d ≤ u.R ^ 2 := by
    change u.n * K ≤ u.R ^ 2; rw [hK_eq, sq]; exact Nat.mul_le_mul hnR hKR
  have hRS_ge : u.R ≤ xS.1.R := by
    have h1 : u.R ≤ d.R := (UnifiedVertexCutData.toUniformCutData_R_bounds x.2).1
    have h2 : d.R ≤ xS.1.R := by
      have hs2 : 2 ≤ cutToSpectralScale d := cutToSpectralScale_ge_two xD.2
      have hmul : d.U ≤ d.U * cutToSpectralScale d := Nat.le_mul_of_pos_right _ (by omega)
      change 2 * (2 + d.n + d.m + d.U) ≤ 2 * (2 + d.n + d.m + d.U * cutToSpectralScale d); omega
    exact h1.trans h2
  have hxS_le14 : xS.1.R ≤ u.R ^ 14 := by
    have hn2 : 2 * u.n ≤ u.R := by unfold UnifiedVertexCutData.R; omega
    have hm1 : 2 * (u.m + 1) ≤ u.R := by unfold UnifiedVertexCutData.R; omega
    have hn2p : 2 * (u.n + 2) ≤ u.R := by unfold UnifiedVertexCutData.R; omega
    have hUd2 : 2 * U_d ≤ u.R ^ 2 := by
      have h1 : 2 * U_d = (2 * u.n) * u.K := by change 2 * (u.n * K) = _; rw [hK_eq]; ring
      rw [h1, sq]; exact Nat.mul_le_mul hn2 hKR
    have hprod : 4 * (u.m + 1) * u.n * (u.n + 2) * U_d ^ 5 ≤ u.R ^ 13 := by
      have hA : (2 * (u.m + 1)) * (2 * u.n) * (2 * (u.n + 2)) * (2 * U_d) ^ 5 ≤
          u.R * u.R * u.R * (u.R ^ 2) ^ 5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm1 hn2) hn2p)
          (Nat.pow_le_pow_left hUd2 5)
      have hL1 : 4 * (u.m + 1) * u.n * (u.n + 2) * U_d ^ 5 =
          4 * ((u.m + 1) * u.n * (u.n + 2) * U_d ^ 5) := by ring
      have hL2 : (2 * (u.m + 1)) * (2 * u.n) * (2 * (u.n + 2)) * (2 * U_d) ^ 5 =
          256 * ((u.m + 1) * u.n * (u.n + 2) * U_d ^ 5) := by ring
      have hL : 4 * (u.m + 1) * u.n * (u.n + 2) * U_d ^ 5 ≤
          (2 * (u.m + 1)) * (2 * u.n) * (2 * (u.n + 2)) * (2 * U_d) ^ 5 := by omega
      have hR13 : u.R * u.R * u.R * (u.R ^ 2) ^ 5 = u.R ^ 13 := by ring
      exact hL.trans (hA.trans_eq hR13)
    rw [← hRS_eq, hRS_def]
    have h2nm : 2 * (2 + u.n + u.m) ≤ u.R := by unfold UnifiedVertexCutData.R; omega
    have hR13_1 : u.R ≤ u.R ^ 13 := Nat.le_self_pow (by decide : 13 ≠ 0) u.R
    have hterm : 2 * (U_d * (2 * halfScale)) = 4 * (u.m + 1) * u.n * (u.n + 2) * U_d ^ 5 := by
      dsimp only [halfScale]; ring
    have hR14 : 2 * u.R ^ 13 ≤ u.R ^ 14 := by
      have hmul := Nat.mul_le_mul_left (u.R ^ 13) (by omega : 2 ≤ u.R)
      rw [← pow_succ, Nat.mul_comm] at hmul; exact hmul
    omega
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hlogS_le : logScale xS ≤ 16 * logScale x := by
    have hpow2 : xS.1.R ≤ 2 ^ (14 * Nat.clog 2 u.R) := by
      calc xS.1.R ≤ u.R ^ 14 := hxS_le14
        _ ≤ (2 ^ Nat.clog 2 u.R) ^ 14 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) u.R) 14
        _ = 2 ^ (14 * Nat.clog 2 u.R) := by rw [← pow_mul, Nat.mul_comm]
    have hcl14 : Nat.clog 2 xS.1.R ≤ 14 * Nat.clog 2 u.R := Nat.clog_le_of_le_pow hpow2
    change Nat.clog 2 xS.1.R + 1 ≤ 16 * (Nat.clog 2 u.R + 1); omega
  have hlog_le_R : logScale x ≤ 2 * u.R := by
    have hcl : Nat.clog 2 u.R ≤ u.R := Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)
    change Nat.clog 2 u.R + 1 ≤ 2 * u.R; omega
  have hUe_eq : xS.1.U / xS.1.eps = 2 := by
    change (d.U * (2 * cutToSpectralHalfScale d)) / (d.U * cutToSpectralHalfScale d) = 2
    have hpos : 0 < d.U * cutToSpectralHalfScale d := by
      have h1 : 0 < d.U := xD.2.U_pos
      have hn0 : 0 < d.n := Nat.lt_of_lt_of_le (by decide) x.2.n_ge_two
      have h2 : 0 < cutToSpectralHalfScale d := by
        unfold cutToSpectralHalfScale
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hn0) (Nat.succ_pos _))
          (Nat.pow_pos h1)
      exact Nat.mul_pos h1 h2
    rw [show d.U * (2 * cutToSpectralHalfScale d) = (d.U * cutToSpectralHalfScale d) * 2 by ring,
      Nat.mul_div_cancel_left 2 hpos]
  have hszS : PublicInput.size xS = (u.n + u.m + 1) * 2187 := by
    change (d.n + d.m + 1) * (xS.1.U / xS.1.eps + 1) ^ 7 = (u.n + u.m + 1) * 2187
    rw [hUe_eq]; rfl
  have hL1_eq : cn.L1 = P.C_ts * PublicInput.size xS * (logScale xS) ^ P.d_ts := by
    rw [stCapNums_L1 P (u.n, u.m, u.U), hRS_eq, hszS]
    change P.C_ts * (2187 * (u.n + u.m + 1)) * (logScale xS) ^ P.d_ts = _; ring
  have hL1_le : cn.L1 ≤ C_L1 * (u.n + u.m + 1) * (logScale x) ^ P.d_ts := by
    rw [hL1_eq, hszS]
    have hpow : (logScale xS) ^ P.d_ts ≤ 16 ^ P.d_ts * (logScale x) ^ P.d_ts := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogS_le P.d_ts
    calc P.C_ts * ((u.n + u.m + 1) * 2187) * (logScale xS) ^ P.d_ts
        ≤ P.C_ts * ((u.n + u.m + 1) * 2187) * (16 ^ P.d_ts * (logScale x) ^ P.d_ts) :=
          Nat.mul_le_mul_left _ hpow
      _ = (P.C_ts * 2187 * 16 ^ P.d_ts) * (u.n + u.m + 1) * (logScale x) ^ P.d_ts := by ring
      _ ≤ C_L1 * (u.n + u.m + 1) * (logScale x) ^ P.d_ts :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hk_ge : P.C_ks * (xS.1.U / xS.1.eps + 1) ^ P.d_ks * (logScale xS) ^ P.d_ks ≤ cn.k_cap := by
    rw [hUe_eq, stCapNums_k_cap P (u.n, u.m, u.U), hRS_eq]
    have hmul : P.C_ks * (2 + 1) ^ P.d_ks * (logScale xS) ^ P.d_ks =
        P.C_ks * (3 * (Nat.clog 2 xS.1.R + 1)) ^ P.d_ks := by
      change P.C_ks * 3 ^ P.d_ks * (Nat.clog 2 xS.1.R + 1) ^ P.d_ks = _
      rw [Nat.mul_pow]; ring
    rw [hmul]; split_ifs <;> omega
  have hk_le : cn.k_cap ≤ C_k * (logScale x) ^ P.d_ks := by
    have hk0 : P.C_ks * (3 * logScale xS) ^ P.d_ks ≤
        P.C_ks * 48 ^ P.d_ks * (logScale x) ^ P.d_ks := by
      have h3 : 3 * logScale xS ≤ 48 * logScale x := by omega
      calc P.C_ks * (3 * logScale xS) ^ P.d_ks
          ≤ P.C_ks * (48 * logScale x) ^ P.d_ks := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
        _ = P.C_ks * 48 ^ P.d_ks * (logScale x) ^ P.d_ks := by rw [Nat.mul_pow]; ring
    have hp1 : 1 ≤ (logScale x) ^ P.d_ks := Nat.one_le_pow _ _ hlog1
    have h1 : cn.k_cap ≤ P.C_ks * (3 * logScale xS) ^ P.d_ks + 1 := by
      rw [stCapNums_k_cap P (u.n, u.m, u.U), hRS_eq]
      change (if P.C_ks * (3 * logScale xS) ^ P.d_ks ≤ 1 then 1
        else P.C_ks * (3 * logScale xS) ^ P.d_ks) ≤ _
      split_ifs <;> omega
    calc cn.k_cap ≤ P.C_ks * 48 ^ P.d_ks * (logScale x) ^ P.d_ks + 1 := by omega
      _ ≤ (P.C_ks * 48 ^ P.d_ks + 1) * (logScale x) ^ P.d_ks := by
          rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ C_k * (logScale x) ^ P.d_ks := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hM_ge : ∀ xs : List ℕ,
      P.C_ms * (inputMetric (DirectedSpectralData.toFlat xS.1) +
        inputMetric (dcSliceBits 0 cn.L1 xs) + PublicInput.R xS + 2) ^ P.d_ms ≤
        cn.M_cap := by
    intro xs
    have h1 := stInputMetric_spectralFlat_le xS
    have h2 := stInputMetric_sliceBits_le 0 cn.L1 xs
    have hRle : xS.1.R ≤ xS.1.R ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    have hsq : 30 * xS.1.R * xS.1.R = 30 * xS.1.R ^ 2 := by ring
    have harg : inputMetric (DirectedSpectralData.toFlat xS.1) +
        inputMetric (dcSliceBits 0 cn.L1 xs) + PublicInput.R xS + 2 ≤
        30 * xS.1.R * xS.1.R + cn.L1 + 4 := by
      change inputMetric (DirectedSpectralData.toFlat xS.1) +
        inputMetric (dcSliceBits 0 cn.L1 xs) + xS.1.R + 2 ≤ _; omega
    rw [stCapNums_M_cap P (u.n, u.m, u.U), hRS_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
  have hM_le : cn.M_cap ≤ C_M * u.R ^ d_M := by
    have hRS2 : 30 * xS.1.R * xS.1.R ≤ 108000 * u.R ^ 32 := by
      have h1 : xS.1.R ≤ u.R ^ 16 :=
        hxS_le14.trans (Nat.pow_le_pow_right hR1 (by omega : 14 ≤ 16))
      calc 30 * xS.1.R * xS.1.R
          ≤ 30 * u.R ^ 16 * u.R ^ 16 := Nat.mul_le_mul (Nat.mul_le_mul_left 30 h1) h1
        _ = 30 * u.R ^ 32 := by ring
        _ ≤ 108000 * u.R ^ 32 := Nat.mul_le_mul_right _ (by omega)
    have hL1_R : cn.L1 ≤ C_L1 * 2 ^ P.d_ts * u.R ^ (1 + P.d_ts) := by
      have hpow : (logScale x) ^ P.d_ts ≤ 2 ^ P.d_ts * u.R ^ P.d_ts := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlog_le_R _
      calc cn.L1 ≤ C_L1 * (u.n + u.m + 1) * (logScale x) ^ P.d_ts := hL1_le
        _ ≤ C_L1 * u.R * (2 ^ P.d_ts * u.R ^ P.d_ts) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hnm1R) hpow
        _ = C_L1 * 2 ^ P.d_ts * u.R ^ (1 + P.d_ts) := by rw [pow_add, pow_one]; ring
    have hM0_le : 30 * xS.1.R * xS.1.R + cn.L1 + 4 ≤ C_M0 * u.R ^ d_M0 := by
      have hp1 : u.R ^ 32 ≤ u.R ^ d_M0 := Nat.pow_le_pow_right hR1 (le_max_left _ _)
      have hp2 : u.R ^ (1 + P.d_ts) ≤ u.R ^ d_M0 := Nat.pow_le_pow_right hR1 (le_max_right _ _)
      have hp0 : 1 ≤ u.R ^ d_M0 := Nat.one_le_pow _ _ hR1
      have ha := Nat.mul_le_mul_left 108000 hp1
      have hb := Nat.mul_le_mul_left (C_L1 * 2 ^ P.d_ts) hp2
      have hd : C_M0 * u.R ^ d_M0 = 110000 * u.R ^ d_M0 + C_L1 * 2 ^ P.d_ts * u.R ^ d_M0 := by
        dsimp only [C_M0]; ring
      omega
    rw [stCapNums_M_cap P (u.n, u.m, u.U), hRS_eq]
    calc P.C_ms * (30 * xS.1.R * xS.1.R + cn.L1 + 4) ^ P.d_ms
        ≤ P.C_ms * (C_M0 * u.R ^ d_M0) ^ P.d_ms :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM0_le _)
      _ = P.C_ms * C_M0 ^ P.d_ms * u.R ^ (d_M0 * P.d_ms) := by rw [Nat.mul_pow, ← pow_mul]; ring
      _ ≤ C_M * u.R ^ d_M :=
          Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hR1 (le_max_right _ _))
  have hk_R : cn.k_cap ≤ C_k * 2 ^ P.d_ks * u.R ^ P.d_ks := by
    have hpow : (logScale x) ^ P.d_ks ≤ 2 ^ P.d_ks * u.R ^ P.d_ks := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlog_le_R _
    calc cn.k_cap ≤ C_k * (logScale x) ^ P.d_ks := hk_le
      _ ≤ C_k * (2 ^ P.d_ks * u.R ^ P.d_ks) := Nat.mul_le_mul_left _ hpow
      _ = C_k * 2 ^ P.d_ks * u.R ^ P.d_ks := by ring
  have hRI_le : cn.R_I ≤ C_RI * u.R ^ d_RI := by
    have h1 : u.R ^ 2 ≤ u.R ^ d_RI :=
      Nat.pow_le_pow_right hR1 ((le_max_left 2 P.d_ks).trans (le_max_left _ _))
    have h2 : u.R ^ P.d_ks ≤ u.R ^ d_RI :=
      Nat.pow_le_pow_right hR1 ((le_max_right 2 P.d_ks).trans (le_max_left _ _))
    have h3 : u.R ^ d_M ≤ u.R ^ d_RI := Nat.pow_le_pow_right hR1 (le_max_right _ _)
    have h0 : 1 ≤ u.R ^ d_RI := Nat.one_le_pow _ _ hR1
    have hR_le : u.R ≤ u.R ^ d_RI := (Nat.le_self_pow (by decide : 2 ≠ 0) u.R).trans h1
    have ha := Nat.mul_le_mul_left (2 * C_k * 2 ^ P.d_ks) h2
    have hb := Nat.mul_le_mul_left (4 * C_M) h3
    have hd : C_RI * u.R ^ d_RI = 6000 * u.R ^ d_RI +
        2 * C_k * 2 ^ P.d_ks * u.R ^ d_RI + 4 * C_M * u.R ^ d_RI := by dsimp only [C_RI]; ring
    rw [stCapNums_R_I P (u.n, u.m, u.U)]
    have hk2 : 2 * cn.k_cap ≤ 2 * C_k * 2 ^ P.d_ks * u.R ^ P.d_ks := by
      calc 2 * cn.k_cap ≤ 2 * (C_k * 2 ^ P.d_ks * u.R ^ P.d_ks) := Nat.mul_le_mul_left 2 hk_R
        _ = 2 * C_k * 2 ^ P.d_ks * u.R ^ P.d_ks := by ring
    have hM4 : 4 * cn.M_cap ≤ 4 * C_M * u.R ^ d_M := by
      calc 4 * cn.M_cap ≤ 4 * (C_M * u.R ^ d_M) := Nat.mul_le_mul_left 4 hM_le
        _ = 4 * C_M * u.R ^ d_M := by ring
    change 128 + 2 * (2 + u.n + u.m + U_d + cn.k_cap + cn.M_cap + cn.M_cap +
      2560 + 3 + U_d + U_d) ≤ _
    omega
  have hRI3_le : cn.R_I * cn.R_I * cn.R_I ≤ C_RI ^ 3 * u.R ^ (3 * d_RI) := by
    calc cn.R_I * cn.R_I * cn.R_I
        ≤ (C_RI * u.R ^ d_RI) * (C_RI * u.R ^ d_RI) * (C_RI * u.R ^ d_RI) :=
          Nat.mul_le_mul (Nat.mul_le_mul hRI_le hRI_le) hRI_le
      _ = C_RI ^ 3 * (u.R ^ d_RI) ^ 3 := by ring
      _ = C_RI ^ 3 * u.R ^ (3 * d_RI) := by rw [← pow_mul, Nat.mul_comm d_RI 3]
  have hqNum_le : cn.qNumCap ≤ 32 * C_RI ^ 3 * u.R ^ (3 * d_RI) := by
    rw [stCapNums_qNum P (u.n, u.m, u.U)]
    calc 32 * (cn.R_I * cn.R_I * cn.R_I) ≤ 32 * (C_RI ^ 3 * u.R ^ (3 * d_RI)) :=
          Nat.mul_le_mul_left 32 hRI3_le
      _ = 32 * C_RI ^ 3 * u.R ^ (3 * d_RI) := by ring
  have hqDen_le : cn.qDenCap ≤ 33 * C_RI ^ 3 * u.R ^ (3 * d_RI) := by
    rw [stCapNums_qDen P (u.n, u.m, u.U)]
    calc 33 * (cn.R_I * cn.R_I * cn.R_I) ≤ 33 * (C_RI ^ 3 * u.R ^ (3 * d_RI)) :=
          Nat.mul_le_mul_left 33 hRI3_le
      _ = 33 * C_RI ^ 3 * u.R ^ (3 * d_RI) := by ring
  have hdEll_le : cn.dEllCap ≤ C_dE * u.R ^ d_dE := by
    have hMqD : cn.M_cap * cn.qDenCap ≤ C_M * (33 * C_RI ^ 3) * u.R ^ (d_M + 3 * d_RI) := by
      calc cn.M_cap * cn.qDenCap
          ≤ (C_M * u.R ^ d_M) * (33 * C_RI ^ 3 * u.R ^ (3 * d_RI)) :=
            Nat.mul_le_mul hM_le hqDen_le
        _ = C_M * (33 * C_RI ^ 3) * u.R ^ (d_M + 3 * d_RI) := by rw [pow_add]; ring
    rw [stCapNums_dEll P (u.n, u.m, u.U)]; dsimp only [C_dE, d_dE]
    calc (cn.M_cap * cn.qDenCap) * (cn.M_cap * cn.qDenCap)
        ≤ (C_M * (33 * C_RI ^ 3) * u.R ^ (d_M + 3 * d_RI)) *
          (C_M * (33 * C_RI ^ 3) * u.R ^ (d_M + 3 * d_RI)) := Nat.mul_le_mul hMqD hMqD
      _ = (C_M * (33 * C_RI ^ 3)) ^ 2 * u.R ^ (2 * (d_M + 3 * d_RI)) := by
          rw [two_mul, pow_add]; ring
  have hwMax_le : cn.wMaxCap ≤ C_wM * u.R ^ d_wM := by
    have hinner : cn.k_cap * (2 * cn.M_cap) * (2 * cn.M_cap) + 1 ≤
        (4 * C_k * 2 ^ P.d_ks * C_M ^ 2 + 1) * u.R ^ (P.d_ks + 2 * d_M) := by
      have hp1 : 1 ≤ u.R ^ (P.d_ks + 2 * d_M) := Nat.one_le_pow _ _ hR1
      have hprod : cn.k_cap * (2 * cn.M_cap) * (2 * cn.M_cap) ≤
          4 * C_k * 2 ^ P.d_ks * C_M ^ 2 * u.R ^ (P.d_ks + 2 * d_M) := by
        calc cn.k_cap * (2 * cn.M_cap) * (2 * cn.M_cap)
            ≤ (C_k * 2 ^ P.d_ks * u.R ^ P.d_ks) * (2 * (C_M * u.R ^ d_M)) *
              (2 * (C_M * u.R ^ d_M)) :=
              Nat.mul_le_mul (Nat.mul_le_mul hk_R (Nat.mul_le_mul_left 2 hM_le))
                (Nat.mul_le_mul_left 2 hM_le)
          _ = 4 * C_k * 2 ^ P.d_ks * C_M ^ 2 * (u.R ^ P.d_ks * (u.R ^ d_M * u.R ^ d_M)) := by ring
          _ = 4 * C_k * 2 ^ P.d_ks * C_M ^ 2 * u.R ^ (P.d_ks + 2 * d_M) := by
              rw [← pow_add, ← two_mul, ← pow_add]
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [stCapNums_wMax P (u.n, u.m, u.U)]; dsimp only [C_wM, d_wM]
    calc cn.qNumCap * cn.qNumCap * (cn.k_cap * (2 * cn.M_cap) * (2 * cn.M_cap) + 1)
        ≤ (32 * C_RI ^ 3 * u.R ^ (3 * d_RI)) * (32 * C_RI ^ 3 * u.R ^ (3 * d_RI)) *
          ((4 * C_k * 2 ^ P.d_ks * C_M ^ 2 + 1) * u.R ^ (P.d_ks + 2 * d_M)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hqNum_le hqNum_le) hinner
      _ = (32 * C_RI ^ 3) ^ 2 * (4 * C_k * 2 ^ P.d_ks * C_M ^ 2 + 1) *
          (u.R ^ (3 * d_RI) * u.R ^ (3 * d_RI) * u.R ^ (P.d_ks + 2 * d_M)) := by ring
      _ = (32 * C_RI ^ 3) ^ 2 * (4 * C_k * 2 ^ P.d_ks * C_M ^ 2 + 1) *
          u.R ^ (6 * d_RI + P.d_ks + 2 * d_M) := by
          rw [← pow_add, ← pow_add]; congr 2; omega
  have hRdc_le : cn.R_dc_cap ≤ C_Rdc * u.R ^ d_Rdc := by
    have h1 : u.R ^ 2 ≤ u.R ^ d_Rdc :=
      Nat.pow_le_pow_right hR1 ((le_max_left 2 d_wM).trans (le_max_left _ _))
    have h2 : u.R ^ d_wM ≤ u.R ^ d_Rdc :=
      Nat.pow_le_pow_right hR1 ((le_max_right 2 d_wM).trans (le_max_left _ _))
    have h3 : u.R ^ d_dE ≤ u.R ^ d_Rdc := Nat.pow_le_pow_right hR1 (le_max_right _ _)
    have h0 : 1 ≤ u.R ^ d_Rdc := Nat.one_le_pow _ _ hR1
    have hR_le : u.R ≤ u.R ^ d_Rdc := (Nat.le_self_pow (by decide : 2 ≠ 0) u.R).trans h1
    have ha := Nat.mul_le_mul_left C_wM h2
    have hb := Nat.mul_le_mul_left C_dE h3
    have hC : 4 * (150 + C_wM + C_dE) ≤ C_Rdc := le_max_right _ _
    have hstep : cn.R_dc_cap ≤ 4 * (150 + C_wM + C_dE) * u.R ^ d_Rdc := by
      rw [stCapNums_Rdc P (u.n, u.m, u.U)]
      have hd : 4 * (150 + C_wM + C_dE) * u.R ^ d_Rdc =
          600 * u.R ^ d_Rdc + 4 * (C_wM * u.R ^ d_Rdc) + 4 * (C_dE * u.R ^ d_Rdc) := by ring
      change 4 * (128 + u.n + u.m + U_d + cn.wMaxCap + cn.dEllCap) ≤ _; omega
    exact hstep.trans (Nat.mul_le_mul_right _ hC)
  have hlogRdc : Nat.clog 2 cn.R_dc_cap + 1 ≤ C_logRdc * logScale x := by
    have hc := stClog_le_poly cn.R_dc_cap C_Rdc u.R d_Rdc hRdc_le (by omega)
    change Nat.clog 2 cn.R_dc_cap + 1 ≤ (C_Rdc.log2 + d_Rdc + 3) * (Nat.clog 2 u.R + 1)
    have hd : (C_Rdc.log2 + d_Rdc + 3) * (Nat.clog 2 u.R + 1) =
        (C_Rdc.log2 + d_Rdc + 3) * Nat.clog 2 u.R + (C_Rdc.log2 + d_Rdc + 3) := by ring
    have hm : d_Rdc * Nat.clog 2 u.R ≤ (C_Rdc.log2 + d_Rdc + 3) * Nat.clog 2 u.R :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hL2_le : cn.L2 ≤ C_L2 * (u.n + u.m + 1) * (logScale x) ^ P.d_td := by
    rw [stCapNums_L2 P (u.n, u.m, u.U)]
    have hpow : (Nat.clog 2 cn.R_dc_cap + 1) ^ P.d_td ≤
        C_logRdc ^ P.d_td * (logScale x) ^ P.d_td := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogRdc _
    calc P.C_td * (u.n + u.m + 1) * (Nat.clog 2 cn.R_dc_cap + 1) ^ P.d_td
        ≤ P.C_td * (u.n + u.m + 1) * (C_logRdc ^ P.d_td * (logScale x) ^ P.d_td) :=
          Nat.mul_le_mul_left _ hpow
      _ = P.C_td * C_logRdc ^ P.d_td * (u.n + u.m + 1) * (logScale x) ^ P.d_td := by ring
      _ ≤ C_L2 * (u.n + u.m + 1) * (logScale x) ^ P.d_td :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hDp_le : cn.D_phi_cap ≤ C_Dp * u.R ^ d_Dp := by
    rw [stCapNums_Dphi P (u.n, u.m, u.U)]
    have hRdc2 : cn.R_dc_cap + 2 ≤ (C_Rdc + 2) * u.R ^ d_Rdc := by
      have hp1 : 1 ≤ u.R ^ d_Rdc := Nat.one_le_pow _ _ hR1
      rw [Nat.add_mul]; omega
    calc P.C_md * (cn.R_dc_cap + 2) ^ P.d_md
        ≤ P.C_md * ((C_Rdc + 2) * u.R ^ d_Rdc) ^ P.d_md :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRdc2 _)
      _ = P.C_md * (C_Rdc + 2) ^ P.d_md * u.R ^ (d_Rdc * P.d_md) := by
          rw [Nat.mul_pow, ← pow_mul]; ring
      _ ≤ C_Dp * u.R ^ d_Dp := Nat.mul_le_mul_right _ (le_max_right _ _)
  exact ⟨hRS_eq, hRS_ge, hlogS_le, hL1_eq, hL1_le, hk_ge, hk_le, hM_ge,
    hM_le, hRI_le, hdEll_le, hwMax_le, hRdc_le, hlogRdc, hL2_le, hDp_le⟩

/-- Master polynomial / polylogarithmic bounds on `stCapNums P (u.n, u.m, u.U)` for every
`x : UnifiedVertexCutInput`, with constants depending ONLY on `P : StParams`. -/
theorem stCaps_poly_bounds (P : StParams) :
    ∃ (C_L1 C_k C_Rdc d_Rdc C_logRdc C_L2 C_Uta d_Uta C_logRta C_L3 : ℕ),
      1 ≤ C_L1 ∧ 1 ≤ C_k ∧ 1 ≤ C_Rdc ∧ 1 ≤ d_Rdc ∧ 1 ≤ C_logRdc ∧
      1 ≤ C_L2 ∧ 1 ≤ C_Uta ∧ 1 ≤ d_Uta ∧ 1 ≤ C_logRta ∧ 1 ≤ C_L3 ∧
      ∀ (x : UnifiedVertexCutInput),
        let u := x.1
        let d := u.toInvDegCutData
        let xD := x.toInvDegCutInput
        let xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid xD.2⟩
        let cn := stCapNums P (u.n, u.m, u.U)
        cn.R_S = xS.1.R ∧
        u.R ≤ xS.1.R ∧
        logScale xS ≤ 16 * logScale x ∧
        cn.L1 = P.C_ts * PublicInput.size xS * (logScale xS) ^ P.d_ts ∧
        cn.L1 ≤ C_L1 * (u.n + u.m + 1) * (logScale x) ^ P.d_ts ∧
        P.C_ks * (xS.1.U / xS.1.eps + 1) ^ P.d_ks * (logScale xS) ^ P.d_ks ≤ cn.k_cap ∧
        cn.k_cap ≤ C_k * (logScale x) ^ P.d_ks ∧
        (∀ xs : List ℕ,
          P.C_ms * (inputMetric (DirectedSpectralData.toFlat xS.1) +
            inputMetric (dcSliceBits 0 cn.L1 xs) + PublicInput.R xS + 2) ^ P.d_ms ≤
            cn.M_cap) ∧
        cn.R_dc_cap ≤ C_Rdc * u.R ^ d_Rdc ∧
        Nat.clog 2 cn.R_dc_cap + 1 ≤ C_logRdc * logScale x ∧
        cn.L2 ≤ C_L2 * (u.n + u.m + 1) * (logScale x) ^ P.d_td ∧
        cn.U_ta_cap ≤ C_Uta * u.R ^ d_Uta ∧
        Nat.clog 2 cn.U_ta_cap + 1 ≤ C_logRta * logScale x ∧
        cn.L3 ≤ C_L3 * (u.n + u.m + 1) * (logScale x) ^ (P.d_ks + P.d_tt) := by
  obtain ⟨C_L1, C_k, C_M, d_M, C_RI, d_RI, C_dE, d_dE, C_wM, d_wM, C_Rdc, d_Rdc, C_logRdc,
    C_L2, C_Dp, d_Dp, hCL1, hCk, hCRdc, hdRdc, hClogRdc, hCL2, h12⟩ := stCaps_stage12_bounds P
  let C_dY := C_dE * C_Dp
  let d_dY := d_dE + d_Dp
  let C_gap := C_wM * C_Dp + 2 * C_dE * C_Dp
  let d_gap := max (d_wM + d_Dp) (d_dE + d_Dp)
  let C_ell := 2 * C_gap * C_dY + 2
  let d_ell := d_gap + d_dY + 4
  let C_Uta := max 1 (6000 + 2 * (C_k * 2 ^ P.d_ks + C_M * 33 * C_RI ^ 3 +
    C_dY + 32 * C_RI ^ 3 * C_M + C_ell))
  let d_Uta := max (max (max 2 P.d_ks) (max (d_M + 3 * d_RI) (2 + d_dY))) d_ell
  let C_logRta := C_Uta.log2 + d_Uta + 3
  let C_L3 := max 1 (P.C_tt * (C_k + 1) * C_logRta ^ P.d_tt)
  refine ⟨C_L1, C_k, C_Rdc, d_Rdc, C_logRdc, C_L2, C_Uta, d_Uta, C_logRta, C_L3,
    hCL1, hCk, hCRdc, hdRdc, hClogRdc, hCL2, le_max_left _ _, by dsimp only [d_Uta]; omega,
    by dsimp only [C_logRta]; omega, le_max_left _ _, ?_⟩
  intro x
  obtain ⟨hRS_eq, hRS_ge, hlogS_le, hL1_eq, hL1_le, hk_ge, hk_le, hM_ge,
    hM_le, hRI_le, hdEll_le, hwMax_le, hRdc_le, hlogRdc, hL2_le, hDp_le⟩ := h12 x
  set u := x.1
  let cn := stCapNums P (u.n, u.m, u.U)
  set K := if 3 ≤ u.U then u.U else 3
  set U_d := u.n * K
  have hK_eq : K = u.K := by unfold UnifiedVertexCutData.K; dsimp only [K]; split_ifs <;> omega
  have hR_ge8 : 8 ≤ u.R := by
    have hn2 : 2 ≤ u.n := x.2.n_ge_two; have hU1 : 1 ≤ u.U := x.2.U_pos
    unfold UnifiedVertexCutData.R; omega
  have hR1 : 1 ≤ u.R := by omega
  have hnR : u.n ≤ u.R := by unfold UnifiedVertexCutData.R; omega
  have hmR : u.m ≤ u.R := by unfold UnifiedVertexCutData.R; omega
  have hKR : u.K ≤ u.R := by
    unfold UnifiedVertexCutData.K UnifiedVertexCutData.R; have := x.2.n_ge_two; omega
  have hUd_le : U_d ≤ u.R ^ 2 := by
    change u.n * K ≤ u.R ^ 2; rw [hK_eq, sq]; exact Nat.mul_le_mul hnR hKR
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hlog_le_R : logScale x ≤ 2 * u.R := by
    have hcl : Nat.clog 2 u.R ≤ u.R := Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)
    change Nat.clog 2 u.R + 1 ≤ 2 * u.R; omega
  have hk_R : cn.k_cap ≤ C_k * 2 ^ P.d_ks * u.R ^ P.d_ks := by
    have hpow : (logScale x) ^ P.d_ks ≤ 2 ^ P.d_ks * u.R ^ P.d_ks := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlog_le_R _
    calc cn.k_cap ≤ C_k * (logScale x) ^ P.d_ks := hk_le
      _ ≤ C_k * (2 ^ P.d_ks * u.R ^ P.d_ks) := Nat.mul_le_mul_left _ hpow
      _ = C_k * 2 ^ P.d_ks * u.R ^ P.d_ks := by ring
  have hRI3_le : cn.R_I * cn.R_I * cn.R_I ≤ C_RI ^ 3 * u.R ^ (3 * d_RI) := by
    calc cn.R_I * cn.R_I * cn.R_I
        ≤ (C_RI * u.R ^ d_RI) * (C_RI * u.R ^ d_RI) * (C_RI * u.R ^ d_RI) :=
          Nat.mul_le_mul (Nat.mul_le_mul hRI_le hRI_le) hRI_le
      _ = C_RI ^ 3 * (u.R ^ d_RI) ^ 3 := by ring
      _ = C_RI ^ 3 * u.R ^ (3 * d_RI) := by rw [← pow_mul, Nat.mul_comm d_RI 3]
  have hqNum_le : cn.qNumCap ≤ 32 * C_RI ^ 3 * u.R ^ (3 * d_RI) := by
    rw [stCapNums_qNum P (u.n, u.m, u.U)]
    calc 32 * (cn.R_I * cn.R_I * cn.R_I) ≤ 32 * (C_RI ^ 3 * u.R ^ (3 * d_RI)) :=
          Nat.mul_le_mul_left 32 hRI3_le
      _ = 32 * C_RI ^ 3 * u.R ^ (3 * d_RI) := by ring
  have hqDen_le : cn.qDenCap ≤ 33 * C_RI ^ 3 * u.R ^ (3 * d_RI) := by
    rw [stCapNums_qDen P (u.n, u.m, u.U)]
    calc 33 * (cn.R_I * cn.R_I * cn.R_I) ≤ 33 * (C_RI ^ 3 * u.R ^ (3 * d_RI)) :=
          Nat.mul_le_mul_left 33 hRI3_le
      _ = 33 * C_RI ^ 3 * u.R ^ (3 * d_RI) := by ring
  have hdY_le : cn.dYCap ≤ C_dY * u.R ^ d_dY := by
    rw [stCapNums_dY P (u.n, u.m, u.U)]; dsimp only [C_dY, d_dY]
    calc cn.dEllCap * cn.D_phi_cap ≤ (C_dE * u.R ^ d_dE) * (C_Dp * u.R ^ d_Dp) :=
          Nat.mul_le_mul hdEll_le hDp_le
      _ = C_dE * C_Dp * u.R ^ (d_dE + d_Dp) := by rw [pow_add]; ring
  have hgap_le : cn.gapCap ≤ C_gap * u.R ^ d_gap := by
    have h1 : cn.wMaxCap * cn.D_phi_cap ≤ C_wM * C_Dp * u.R ^ d_gap := by
      calc cn.wMaxCap * cn.D_phi_cap
          ≤ (C_wM * u.R ^ d_wM) * (C_Dp * u.R ^ d_Dp) := Nat.mul_le_mul hwMax_le hDp_le
        _ = C_wM * C_Dp * u.R ^ (d_wM + d_Dp) := by rw [pow_add]; ring
        _ ≤ C_wM * C_Dp * u.R ^ d_gap :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR1 (le_max_left _ _))
    have h2 : 2 * cn.dEllCap * cn.D_phi_cap ≤ 2 * C_dE * C_Dp * u.R ^ d_gap := by
      calc 2 * cn.dEllCap * cn.D_phi_cap
          ≤ 2 * (C_dE * u.R ^ d_dE) * (C_Dp * u.R ^ d_Dp) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdEll_le) hDp_le
        _ = 2 * C_dE * C_Dp * u.R ^ (d_dE + d_Dp) := by rw [pow_add]; ring
        _ ≤ 2 * C_dE * C_Dp * u.R ^ d_gap :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR1 (le_max_right _ _))
    have hd : C_gap * u.R ^ d_gap = C_wM * C_Dp * u.R ^ d_gap + 2 * C_dE * C_Dp * u.R ^ d_gap := by
      dsimp only [C_gap]; ring
    rw [stCapNums_gap P (u.n, u.m, u.U)]
    change cn.wMaxCap * cn.D_phi_cap + 2 * cn.dEllCap * cn.D_phi_cap ≤ _; omega
  have hell_le : cn.ellMaxCap ≤ C_ell * u.R ^ d_ell := by
    have hUd2 : U_d * U_d ≤ u.R ^ 4 := by
      calc U_d * U_d ≤ u.R ^ 2 * u.R ^ 2 := Nat.mul_le_mul hUd_le hUd_le
        _ = u.R ^ 4 := by ring
    have hprod : 2 * cn.gapCap * cn.dYCap * (U_d * U_d) ≤ 2 * C_gap * C_dY * u.R ^ d_ell := by
      calc 2 * cn.gapCap * cn.dYCap * (U_d * U_d)
          ≤ 2 * (C_gap * u.R ^ d_gap) * (C_dY * u.R ^ d_dY) * u.R ^ 4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hgap_le) hdY_le) hUd2
        _ = 2 * C_gap * C_dY * (u.R ^ d_gap * u.R ^ d_dY * u.R ^ 4) := by ring
        _ = 2 * C_gap * C_dY * u.R ^ d_ell := by rw [← pow_add, ← pow_add]
    have hp1 : 1 ≤ u.R ^ d_ell := Nat.one_le_pow _ _ hR1
    have hd : C_ell * u.R ^ d_ell = 2 * C_gap * C_dY * u.R ^ d_ell + 2 * u.R ^ d_ell := by
      dsimp only [C_ell]; ring
    rw [stCapNums_ellMax P (u.n, u.m, u.U)]
    change 2 * cn.gapCap * cn.dYCap * (U_d * U_d) + 2 ≤ _; omega
  have hUta_le : cn.U_ta_cap ≤ C_Uta * u.R ^ d_Uta := by
    have h1 : u.R ^ 2 ≤ u.R ^ d_Uta := Nat.pow_le_pow_right hR1
      (((le_max_left 2 P.d_ks).trans (le_max_left _ _)).trans (le_max_left _ _))
    have h2 : u.R ^ P.d_ks ≤ u.R ^ d_Uta := Nat.pow_le_pow_right hR1
      (((le_max_right 2 P.d_ks).trans (le_max_left _ _)).trans (le_max_left _ _))
    have h3 : u.R ^ (d_M + 3 * d_RI) ≤ u.R ^ d_Uta := Nat.pow_le_pow_right hR1
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    have h4 : u.R ^ (2 + d_dY) ≤ u.R ^ d_Uta := Nat.pow_le_pow_right hR1
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    have h5 : u.R ^ d_ell ≤ u.R ^ d_Uta := Nat.pow_le_pow_right hR1 (le_max_right _ _)
    have h0 : 1 ≤ u.R ^ d_Uta := Nat.one_le_pow _ _ hR1
    have hR_le : u.R ≤ u.R ^ d_Uta := (Nat.le_self_pow (by decide : 2 ≠ 0) u.R).trans h1
    have ht1 : cn.k_cap ≤ C_k * 2 ^ P.d_ks * u.R ^ d_Uta :=
      hk_R.trans (Nat.mul_le_mul_left _ h2)
    have ht2 : cn.M_cap * cn.qDenCap ≤ C_M * 33 * C_RI ^ 3 * u.R ^ d_Uta := by
      calc cn.M_cap * cn.qDenCap
          ≤ (C_M * u.R ^ d_M) * (33 * C_RI ^ 3 * u.R ^ (3 * d_RI)) :=
            Nat.mul_le_mul hM_le hqDen_le
        _ = C_M * 33 * C_RI ^ 3 * u.R ^ (d_M + 3 * d_RI) := by rw [pow_add]; ring
        _ ≤ C_M * 33 * C_RI ^ 3 * u.R ^ d_Uta := Nat.mul_le_mul_left _ h3
    have ht3 : U_d * cn.dYCap ≤ C_dY * u.R ^ d_Uta := by
      calc U_d * cn.dYCap ≤ u.R ^ 2 * (C_dY * u.R ^ d_dY) := Nat.mul_le_mul hUd_le hdY_le
        _ = C_dY * u.R ^ (2 + d_dY) := by rw [pow_add]; ring
        _ ≤ C_dY * u.R ^ d_Uta := Nat.mul_le_mul_left _ h4
    have ht4 : cn.qNumCap * cn.M_cap ≤ 32 * C_RI ^ 3 * C_M * u.R ^ d_Uta := by
      calc cn.qNumCap * cn.M_cap
          ≤ (32 * C_RI ^ 3 * u.R ^ (3 * d_RI)) * (C_M * u.R ^ d_M) :=
            Nat.mul_le_mul hqNum_le hM_le
        _ = 32 * C_RI ^ 3 * C_M * u.R ^ (d_M + 3 * d_RI) := by rw [pow_add]; ring
        _ ≤ 32 * C_RI ^ 3 * C_M * u.R ^ d_Uta := Nat.mul_le_mul_left _ h3
    have ht5 : cn.ellMaxCap ≤ C_ell * u.R ^ d_Uta := hell_le.trans (Nat.mul_le_mul_left _ h5)
    have hC : 6000 + 2 * (C_k * 2 ^ P.d_ks + C_M * 33 * C_RI ^ 3 +
        C_dY + 32 * C_RI ^ 3 * C_M + C_ell) ≤ C_Uta := le_max_right _ _
    have hstep : cn.U_ta_cap ≤ (6000 + 2 * (C_k * 2 ^ P.d_ks + C_M * 33 * C_RI ^ 3 +
        C_dY + 32 * C_RI ^ 3 * C_M + C_ell)) * u.R ^ d_Uta := by
      rw [stCapNums_Uta P (u.n, u.m, u.U)]
      have hd : (6000 + 2 * (C_k * 2 ^ P.d_ks + C_M * 33 * C_RI ^ 3 +
          C_dY + 32 * C_RI ^ 3 * C_M + C_ell)) * u.R ^ d_Uta =
          6000 * u.R ^ d_Uta + 2 * (C_k * 2 ^ P.d_ks * u.R ^ d_Uta +
            C_M * 33 * C_RI ^ 3 * u.R ^ d_Uta + C_dY * u.R ^ d_Uta +
            32 * C_RI ^ 3 * C_M * u.R ^ d_Uta + C_ell * u.R ^ d_Uta) := by ring
      change 128 + 2 * (2 + u.n + u.m + cn.k_cap + 2560 + U_d +
        cn.M_cap * cn.qDenCap + U_d * cn.dYCap + cn.qNumCap * cn.M_cap + cn.ellMaxCap) ≤ _; omega
    exact hstep.trans (Nat.mul_le_mul_right _ hC)
  have hlogRta : Nat.clog 2 cn.U_ta_cap + 1 ≤ C_logRta * logScale x := by
    have hc := stClog_le_poly cn.U_ta_cap C_Uta u.R d_Uta hUta_le (by omega)
    change Nat.clog 2 cn.U_ta_cap + 1 ≤ (C_Uta.log2 + d_Uta + 3) * (Nat.clog 2 u.R + 1)
    have hd : (C_Uta.log2 + d_Uta + 3) * (Nat.clog 2 u.R + 1) =
        (C_Uta.log2 + d_Uta + 3) * Nat.clog 2 u.R + (C_Uta.log2 + d_Uta + 3) := by ring
    have hm : d_Uta * Nat.clog 2 u.R ≤ (C_Uta.log2 + d_Uta + 3) * Nat.clog 2 u.R :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hL3_le : cn.L3 ≤ C_L3 * (u.n + u.m + 1) * (logScale x) ^ (P.d_ks + P.d_tt) := by
    rw [stCapNums_L3 P (u.n, u.m, u.U)]
    have hk1 : cn.k_cap + 1 ≤ (C_k + 1) * (logScale x) ^ P.d_ks := by
      have hp1 : 1 ≤ (logScale x) ^ P.d_ks := Nat.one_le_pow _ _ hlog1
      have hkle : cn.k_cap ≤ C_k * (logScale x) ^ P.d_ks := hk_le
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hpow : (Nat.clog 2 cn.U_ta_cap + 1) ^ P.d_tt ≤
        C_logRta ^ P.d_tt * (logScale x) ^ P.d_tt := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hlogRta _
    calc P.C_tt * (u.n + u.m + 1) * (cn.k_cap + 1) * (Nat.clog 2 cn.U_ta_cap + 1) ^ P.d_tt
        ≤ P.C_tt * (u.n + u.m + 1) * ((C_k + 1) * (logScale x) ^ P.d_ks) *
          (C_logRta ^ P.d_tt * (logScale x) ^ P.d_tt) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hk1) hpow
      _ = P.C_tt * (C_k + 1) * C_logRta ^ P.d_tt * (u.n + u.m + 1) *
          (logScale x) ^ (P.d_ks + P.d_tt) := by rw [pow_add]; ring
      _ ≤ C_L3 * (u.n + u.m + 1) * (logScale x) ^ (P.d_ks + P.d_tt) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
  exact ⟨hRS_eq, hRS_ge, hlogS_le, hL1_eq, hL1_le, hk_ge, hk_le, hM_ge,
    hRdc_le, hlogRdc, hL2_le, hUta_le, hlogRta, hL3_le⟩

/-! ### Stage 4.2: Semantic Soundness & Completeness Bridges (Stages 1.5, 2, 3) -/

private theorem stInvDeg_piTotal (u : UnifiedVertexCutData) :
    u.toInvDegCutData.piTotal = u.n := by
  unfold DirectedCutData.piTotal UnifiedVertexCutData.toInvDegCutData
  simp

theorem stInvDeg_measure_eq (u : UnifiedVertexCutData) (hu : u.Valid) :
    u.toInvDegCutData.toMeasure (UnifiedVertexCutData.toInvDegCutData_valid hu) =
      unifProbMeasure u.n (by have := hu.n_ge_two; omega) := by
  have hfn : (u.toInvDegCutData.toMeasure (UnifiedVertexCutData.toInvDegCutData_valid hu)).weight =
      (unifProbMeasure u.n (by have := hu.n_ge_two; omega)).weight := by
    funext v
    change ((1 : ℕ) : ℝ) / (u.toInvDegCutData.piTotal : ℝ) = 1 / (u.n : ℝ)
    rw [stInvDeg_piTotal]; simp
  cases hm : u.toInvDegCutData.toMeasure (UnifiedVertexCutData.toInvDegCutData_valid hu)
  cases hu' : unifProbMeasure u.n (by have := hu.n_ge_two; omega)
  rw [hm, hu'] at hfn
  simp only at hfn; subst hfn; rfl

private theorem stAbsDiff_real_sq (a b : ℕ) :
    ((if b ≤ a then a - b else b - a : ℕ) : ℝ) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  split_ifs with h
  · rw [Nat.cast_sub h]
  · have hlt : a ≤ b := le_of_not_ge h
    rw [Nat.cast_sub hlt]; ring

/-- Soundness of the Stage 1.5 embedding verifier on `u.toInvDegCutData`: whenever
`stPreCheckPred ∧ stEMaxPred ∧ stFinalPred` pass on `ySolve`, `I := dvBuildRoundCore d ySolve`
is a valid `RoundCoreData` with `stAssembleRoundFlat chk = I.toFlat`, `I.k ≤ k_cap`,
`I.embedDen ≤ M_cap`, `I.embedMax ≤ M_cap`, and `I.R ≤ cn.R_I`. -/
theorem stVerifier_sound (P : StParams) (u : UnifiedVertexCutData) (hu : u.Valid)
    (ySolve : Output) (xs2 xs3 : List ℕ) :
    let d := u.toInvDegCutData
    let caps := stCapsFn P (u.n, u.m, u.U)
    let cn := stCapNums P (u.n, u.m, u.U)
    let z : StVerIn := (DirectedCutData.toFlat d, ySolve, caps, xs2, xs3)
    let s : StPreState :=
      ((ySolve.1, ySolve.2.1, (ySolve.2.2.1.getD 1 (0, 0)).1, ySolve.2.2.2.length), z)
    let ext := stExtractFn s
    let chk := stCentNormFn ext
    stPreCheckPred s → stEMaxPred ext → stFinalPred chk →
      let I := dvBuildRoundCore d ySolve
      I.Valid ∧ stAssembleRoundFlat chk = I.toFlat ∧
      I.k ≤ cn.k_cap ∧ I.embedDen ≤ cn.M_cap ∧ I.embedMax ≤ cn.M_cap ∧ I.R ≤ cn.R_I := by
  intro d caps cn z s ext chk hpre hemax hfin
  set I := dvBuildRoundCore d ySolve
  have hd : d.Valid := UnifiedVertexCutData.toInvDegCutData_valid hu
  obtain ⟨_, hD_pos, hD_le, hk_pos, hk_le, hlenE⟩ := hpre
  change ext.1.2.2 ≤ caps.1.2.2 at hemax
  set k := (ySolve.2.2.1.getD 1 (0, 0)).1
  set D := ySolve.2.1
  set ePos := (List.range (u.n * k)).map (stExtractPosWord (u.n * k, ySolve.2.2.2))
  set eNeg := (List.range (u.n * k)).map (stExtractNegWord (u.n * k, ySolve.2.2.2))
  have hI_k : I.k = k := rfl
  have hI_D : I.embedDen = D := rfl
  have hI_kn : I.kapNum = 2560 := rfl
  have hI_kd : I.kapDen = 3 := rfl
  have hePos_get : ∀ v : Fin u.n, ∀ j : Fin k,
      ePos.getD (v.val * k + j.val) 0 = I.embedPos v j := by
    intro v j
    have hidx : v.val * k + j.val < u.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ u.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [ePos]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
    rfl
  have heNeg_get : ∀ v : Fin u.n, ∀ j : Fin k,
      eNeg.getD (v.val * k + j.val) 0 = I.embedNeg v j := by
    intro v j
    have hidx : v.val * k + j.val < u.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ u.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [eNeg]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
    rfl
  have heP_eq : ePos = I.embedPosFlat := by
    have hlen : ePos.length = I.embedPosFlat.length := by
      change ((List.range (u.n * k)).map _).length = ((List.range (d.n * I.k)).map _).length
      simp only [List.length_map, List.length_range, hI_k]; rfl
    apply List.ext_getElem hlen
    intro idx hi1 _
    have hi : idx < u.n * k := by simpa [ePos] using hi1
    have hv : idx / k < u.n := (Nat.div_lt_iff_lt_mul hk_pos).mpr hi
    have hj : idx % k < k := Nat.mod_lt idx hk_pos
    simp only [ePos, stExtractPosWord, RoundCoreData.embedPosFlat, List.getElem_map,
      List.getElem_range]
    have hdiv : (idx / k) * k + idx % k = idx := by
      have := Nat.div_add_mod idx k; linarith
    dsimp only [I, dvBuildRoundCore, Output.embedDim]
    have hcond : idx / k < d.n ∧ idx % k < k := ⟨hv, hj⟩
    rw [dif_pos hcond, hdiv]
  have heN_eq : eNeg = I.embedNegFlat := by
    have hlen : eNeg.length = I.embedNegFlat.length := by
      change ((List.range (u.n * k)).map _).length = ((List.range (d.n * I.k)).map _).length
      simp only [List.length_map, List.length_range, hI_k]; rfl
    apply List.ext_getElem hlen
    intro idx hi1 _
    have hi : idx < u.n * k := by simpa [eNeg] using hi1
    have hv : idx / k < u.n := (Nat.div_lt_iff_lt_mul hk_pos).mpr hi
    have hj : idx % k < k := Nat.mod_lt idx hk_pos
    simp only [eNeg, stExtractNegWord, RoundCoreData.embedNegFlat, List.getElem_map,
      List.getElem_range]
    have hdiv : (idx / k) * k + idx % k = idx := by
      have := Nat.div_add_mod idx k; linarith
    dsimp only [I, dvBuildRoundCore, Output.embedDim]
    have hcond : idx / k < d.n ∧ idx % k < k := ⟨hv, hj⟩
    rw [dif_pos hcond, hdiv]
  have heMax_le_all : ∀ idx < u.n * k,
      ePos.getD idx 0 ≤ ext.1.2.2 ∧ eNeg.getD idx 0 ≤ ext.1.2.2 :=
    fun idx hidx => stEMaxFold_ge (u.n * k) ePos eNeg idx hidx
  have hembMax_le : I.embedMax ≤ cn.M_cap := by
    unfold RoundCoreData.embedMax
    refine Finset.sup_le fun v _ => Finset.sup_le fun j _ => ?_
    have hidx : v.val * k + j.val < u.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ u.n * k := Nat.mul_le_mul_right k v.isLt
    have h1 := heMax_le_all (v.val * k + j.val) hidx
    rw [hePos_get v j, heNeg_get v j] at h1
    exact max_le (h1.1.trans hemax) (h1.2.trans hemax)
  have hcentCapP : ∀ j : Fin k, (∑ v : Fin u.n, ePos.getD (v.val * k + j.val) 0) ≤
      u.n * ext.1.2.2 + 2 := fun j => by
    calc ∑ v : Fin u.n, ePos.getD (v.val * k + j.val) 0
        ≤ ∑ _v : Fin u.n, ext.1.2.2 := Finset.sum_le_sum fun v _ => by
          have hidx : v.val * k + j.val < u.n * k := by
            calc v.val * k + j.val < v.val * k + k := by omega
              _ = (v.val + 1) * k := by ring
              _ ≤ u.n * k := Nat.mul_le_mul_right k v.isLt
          exact (heMax_le_all _ hidx).1
      _ = u.n * ext.1.2.2 := by simp [Finset.sum_const]
      _ ≤ u.n * ext.1.2.2 + 2 := by omega
  have hcentCapN : ∀ j : Fin k, (∑ v : Fin u.n, eNeg.getD (v.val * k + j.val) 0) ≤
      u.n * ext.1.2.2 + 2 := fun j => by
    calc ∑ v : Fin u.n, eNeg.getD (v.val * k + j.val) 0
        ≤ ∑ _v : Fin u.n, ext.1.2.2 := Finset.sum_le_sum fun v _ => by
          have hidx : v.val * k + j.val < u.n * k := by
            calc v.val * k + j.val < v.val * k + k := by omega
              _ = (v.val + 1) * k := by ring
              _ ≤ u.n * k := Nat.mul_le_mul_right k v.isLt
          exact (heMax_le_all _ hidx).2
      _ = u.n * ext.1.2.2 := by simp [Finset.sum_const]
      _ ≤ u.n * ext.1.2.2 + 2 := by omega
  have hcentSpec := stCentLoop_spec u.n k (u.n * ext.1.2.2 + 2) hk_pos ePos eNeg hcentCapP hcentCapN
  let vSq : Fin u.n → ℕ := fun v => ∑ j : Fin k,
    let p := ePos.getD (v.val * k + j.val) 0
    let q := eNeg.getD (v.val * k + j.val) 0
    let df := if q ≤ p then p - q else q - p
    df * df
  have hvSq_le : ∀ v : Fin u.n, vSq v ≤ k * ext.1.2.2 * ext.1.2.2 := fun v => by
    calc vSq v ≤ ∑ _j : Fin k, ext.1.2.2 * ext.1.2.2 := Finset.sum_le_sum fun j _ => by
          have hidx : v.val * k + j.val < u.n * k := by
            calc v.val * k + j.val < v.val * k + k := by omega
              _ = (v.val + 1) * k := by ring
              _ ≤ u.n * k := Nat.mul_le_mul_right k v.isLt
          have h1 := heMax_le_all _ hidx
          have hdiff : (if eNeg.getD (v.val * k + j.val) 0 ≤ ePos.getD (v.val * k + j.val) 0
              then ePos.getD (v.val * k + j.val) 0 - eNeg.getD (v.val * k + j.val) 0
              else eNeg.getD (v.val * k + j.val) 0 - ePos.getD (v.val * k + j.val) 0) ≤
              ext.1.2.2 := by split_ifs <;> omega
          exact Nat.mul_le_mul hdiff hdiff
      _ = k * (ext.1.2.2 * ext.1.2.2) := by simp [Finset.sum_const]
      _ = k * ext.1.2.2 * ext.1.2.2 := by ring
  have hnormCap : (∑ v : Fin u.n, vSq v) ≤ u.n * k * ext.1.2.2 * ext.1.2.2 + 2 := by
    calc ∑ v : Fin u.n, vSq v
        ≤ ∑ _v : Fin u.n, k * ext.1.2.2 * ext.1.2.2 := Finset.sum_le_sum fun v _ => hvSq_le v
      _ = u.n * (k * ext.1.2.2 * ext.1.2.2) := by simp [Finset.sum_const]
      _ = u.n * k * ext.1.2.2 * ext.1.2.2 := by ring
      _ ≤ _ := by omega
  have hnormSpec := stNormLoop_spec u.n k (u.n * k * ext.1.2.2 * ext.1.2.2 + 2)
    hk_pos ePos eNeg vSq (fun _ => rfl) hnormCap
  obtain ⟨hcentOk, hnorm1, hbalNat⟩ := hfin
  have hcentOk_eq : chk.1.2.2.1 = 1 := hcentOk
  have hcent_all : ∀ j : Fin k,
      (∑ v : Fin u.n, I.embedPos v j) = (∑ v : Fin u.n, I.embedNeg v j) := by
    intro j
    have hfold : (Countdown.output stCentRem stCentFlag stCentStep
        ((u.n * k, 0, 0, k, u.n * ext.1.2.2 + 2),
          (ePos, eNeg, (List.range k).map (stZeroWord k),
            (List.range k).map (stZeroWord k)))).2.2.2.1.getD j.val 0 =
      (Countdown.output stCentRem stCentFlag stCentStep
        ((u.n * k, 0, 0, k, u.n * ext.1.2.2 + 2),
          (ePos, eNeg, (List.range k).map (stZeroWord k),
            (List.range k).map (stZeroWord k)))).2.2.2.2.getD j.val 0 :=
      (stCentEqFold_eq_one_iff k _ _).mp hcentOk_eq j.val j.isLt
    have hs := hcentSpec j
    rw [hs.1, hs.2] at hfold
    simpa only [hePos_get, heNeg_get] using hfold
  have hcent_int : ∀ j : Fin I.k,
      ∑ v : Fin I.d.n, (I.d.piNum v : ℤ) * ((I.embedPos v j : ℤ) - (I.embedNeg v j : ℤ)) = 0 := by
    intro j
    have h1 : ∀ v : Fin I.d.n, (I.d.piNum v : ℤ) = 1 := fun _ => rfl
    simp only [h1, one_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact_mod_cast hcent_all j
  have hvSq_real : ∀ v : Fin u.n, (vSq v : ℝ) = (D : ℝ) ^ 2 * vecNormSq (I.toEmbedding v) := by
    intro v
    dsimp only [vSq]; unfold vecNormSq RoundCoreData.toEmbedding
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hePos_get v j, heNeg_get v j]
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    have hsq := stAbsDiff_real_sq (I.embedPos v j) (I.embedNeg v j)
    rw [Nat.cast_mul, ← sq, hsq, div_pow]
    change _ = (D : ℝ) ^ 2 * (((I.embedPos v j : ℝ) - (I.embedNeg v j : ℝ)) ^ 2 / (D : ℝ) ^ 2)
    field_simp [hD_ne]
  have hnorm_real : ((∑ v : Fin u.n, vSq v : ℕ) : ℝ) =
      (u.n : ℝ) * (D : ℝ) ^ 2 * normSq (d.toMeasure hd) I.toEmbedding := by
    rw [stInvDeg_measure_eq u hu]; unfold normSq unifProbMeasure; dsimp only
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hvSq_real v]
    have hn_ne : (u.n : ℝ) ≠ 0 := by exact_mod_cast (by have := hu.n_ge_two; omega : u.n ≠ 0)
    field_simp [hn_ne]
  have hnormNum_eq : chk.1.2.2.2.1 = ∑ v : Fin u.n, vSq v := hnormSpec.1
  have hvSqMax_eq : chk.1.2.2.2.2 = Finset.univ.sup vSq := hnormSpec.2
  rw [hnormNum_eq] at hnorm1 hbalNat
  rw [hvSqMax_eq] at hbalNat
  have hnorm_pos : 0 < normSq (d.toMeasure hd) I.toEmbedding := by
    have hposR : (0 : ℝ) < ((∑ v : Fin u.n, vSq v : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < ∑ v : Fin u.n, vSq v)
    rw [hnorm_real] at hposR
    have hfac : (0 : ℝ) < (u.n : ℝ) * (D : ℝ) ^ 2 := by
      have hn : (0 : ℝ) < (u.n : ℝ) := by exact_mod_cast (by have := hu.n_ge_two; omega : 0 < u.n)
      have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      positivity
    nlinarith
  have hbal_real : ∀ v : Fin d.n,
      vecNormSq (I.toEmbedding v) / normSq (d.toMeasure hd) I.toEmbedding ≤
      I.kappaReal := by
    intro v
    have hv_le : vSq v ≤ Finset.univ.sup vSq := Finset.le_sup (Finset.mem_univ v)
    have hnat : 3 * u.n * vSq v ≤ 2560 * ∑ w : Fin u.n, vSq w := by
      calc 3 * u.n * vSq v ≤ 3 * u.n * Finset.univ.sup vSq := Nat.mul_le_mul_left _ hv_le
        _ ≤ 2560 * ∑ w : Fin u.n, vSq w := hbalNat
    have hR : ((3 * u.n * vSq v : ℕ) : ℝ) ≤ ((2560 * ∑ w : Fin u.n, vSq w : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR
    rw [hvSq_real v, ← Nat.cast_sum, hnorm_real] at hR
    change vecNormSq (I.toEmbedding v) / normSq (d.toMeasure hd) I.toEmbedding ≤ (2560 : ℝ) / 3
    rw [div_le_div_iff₀ hnorm_pos (by norm_num : (0 : ℝ) < 3)]
    have hfac : (0 : ℝ) < (u.n : ℝ) * (D : ℝ) ^ 2 := by
      have hn : (0 : ℝ) < (u.n : ℝ) := by exact_mod_cast (by have := hu.n_ge_two; omega : 0 < u.n)
      have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      positivity
    nlinarith
  have hValid : I.Valid :=
    { d_valid := hd, k_pos := hk_pos, embedDen_pos := hD_pos, kapDen_pos := by omega,
      kapDen_le_kapNum := by change 3 ≤ 2560; omega, deltaNum_pos := hd.delta_pos,
      deltaDen_pos := hd.U_pos, centred_int := hcent_int, nonzero := hnorm_pos,
      balanced := hbal_real }
  have hflat : stAssembleRoundFlat chk = I.toFlat := by
    change (((d.n, d.m, d.U, k, D), (2560, 3, d.delta, d.U)),
      (List.ofFn fun e => (d.tail e).val, List.ofFn fun e => (d.head e).val,
       List.ofFn d.piNum, List.ofFn d.cVNum, List.ofFn d.cENum, ePos, eNeg)) = I.toFlat
    rw [heP_eq, heN_eq]; rfl
  have hRI : I.R ≤ cn.R_I := by
    rw [stCapNums_R_I P (u.n, u.m, u.U)]
    have hK_eq : (if 3 ≤ u.U then u.U else 3) = u.K := by
      unfold UnifiedVertexCutData.K; split_ifs <;> omega
    have hUd : u.n * (if 3 ≤ u.U then u.U else 3) = d.U := by rw [hK_eq]; rfl
    have hdel_le : d.delta ≤ d.U := hd.delta_le
    dsimp only; rw [hUd]
    have hIR : I.R = 128 + 2 * (2 + u.n + u.m + d.U) + 2 * k + D + 2560 + 3 +
        d.delta + d.U + I.embedMax := rfl
    change I.R ≤ 128 + 2 * (2 + u.n + u.m + d.U + cn.k_cap + cn.M_cap + cn.M_cap +
      2560 + 3 + d.U + d.U)
    have hk_c : k ≤ cn.k_cap := hk_le
    have hD_c : D ≤ cn.M_cap := hD_le
    omega
  exact ⟨hValid, hflat, hk_le, hD_le, hembMax_le, hRI⟩

/-- Completeness of the Stage 1.5 embedding verifier: whenever `ySolve` satisfies
`SpectralSolveInput.accepts` on `cutToSpectral d` with `inputMetric ySolve ≤ cn.M_cap` and
`Output.embedDim ySolve ≤ cn.k_cap`, ALL three verifier checks pass. -/
theorem stVerifier_complete (P : StParams) (u : UnifiedVertexCutData) (hu : u.Valid)
    (ySolve : Output) (xs2 xs3 : List ℕ)
    (hflag : ySolve.1 = 1)
    (hacc : SpectralSolveInput.accepts
      ⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ ySolve)
    (hmet : inputMetric ySolve ≤ (stCapNums P (u.n, u.m, u.U)).M_cap)
    (hdim : Output.embedDim ySolve ≤ (stCapNums P (u.n, u.m, u.U)).k_cap) :
    let d := u.toInvDegCutData
    let caps := stCapsFn P (u.n, u.m, u.U)
    let z : StVerIn := (DirectedCutData.toFlat d, ySolve, caps, xs2, xs3)
    let s : StPreState :=
      ((ySolve.1, ySolve.2.1, (ySolve.2.2.1.getD 1 (0, 0)).1, ySolve.2.2.2.length), z)
    let ext := stExtractFn s
    let chk := stCentNormFn ext
    stPreCheckPred s ∧ stEMaxPred ext ∧ stFinalPred chk := by
  intro d caps z s ext chk
  have hd : d.Valid := UnifiedVertexCutData.toInvDegCutData_valid hu
  obtain ⟨hD_pos, _, hk_pos, hlenE, hcent, hnorm_pos, hbal, _, _⟩ := hacc
  have hom := stOutput_mem_le_inputMetric ySolve
  have hpre : stPreCheckPred s :=
    ⟨hflag, hD_pos, hom.1.trans hmet, hk_pos, hdim, hlenE⟩
  set k := (ySolve.2.2.1.getD 1 (0, 0)).1
  set D := ySolve.2.1
  set ePos := (List.range (u.n * k)).map (stExtractPosWord (u.n * k, ySolve.2.2.2))
  set eNeg := (List.range (u.n * k)).map (stExtractNegWord (u.n * k, ySolve.2.2.2))
  have heAll : ∀ idx < u.n * k, ePos.getD idx 0 ≤ caps.1.2.2 ∧ eNeg.getD idx 0 ≤ caps.1.2.2 := by
    intro idx hidx
    have hlt2 : idx < ySolve.2.2.2.length := by rw [hlenE]; exact hidx
    have hm := hom.2 _ (List.getElem_mem hlt2)
    have hp : ePos.getD idx 0 = (ySolve.2.2.2[idx]).1 := by
      dsimp only [ePos]
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
      dsimp only [stExtractPosWord]
      rw [List.getD_eq_getElem _ _ hlt2]
    have hq : eNeg.getD idx 0 = (ySolve.2.2.2[idx]).2 := by
      dsimp only [eNeg]
      rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
      dsimp only [stExtractNegWord]
      rw [List.getD_eq_getElem _ _ hlt2]
    rw [hp, hq]; exact ⟨hm.1.trans hmet, hm.2.trans hmet⟩
  have hemax : stEMaxPred ext :=
    stEMaxFold_le (u.n * k) ePos eNeg caps.1.2.2 heAll
  set I := dvBuildRoundCore d ySolve
  have hePos_get : ∀ v : Fin u.n, ∀ j : Fin k,
      ePos.getD (v.val * k + j.val) 0 = I.embedPos v j := by
    intro v j
    have hidx : v.val * k + j.val < u.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ u.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [ePos]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]; rfl
  have heNeg_get : ∀ v : Fin u.n, ∀ j : Fin k,
      eNeg.getD (v.val * k + j.val) 0 = I.embedNeg v j := by
    intro v j
    have hidx : v.val * k + j.val < u.n * k := by
      calc v.val * k + j.val < v.val * k + k := by omega
        _ = (v.val + 1) * k := by ring
        _ ≤ u.n * k := Nat.mul_le_mul_right k v.isLt
    dsimp only [eNeg]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]; rfl
  have heMax_le_all : ∀ idx < u.n * k,
      ePos.getD idx 0 ≤ ext.1.2.2 ∧ eNeg.getD idx 0 ≤ ext.1.2.2 :=
    fun idx hidx => stEMaxFold_ge (u.n * k) ePos eNeg idx hidx
  have hcentCapP : ∀ j : Fin k, (∑ v : Fin u.n, ePos.getD (v.val * k + j.val) 0) ≤
      u.n * ext.1.2.2 + 2 := fun j => by
    calc ∑ v : Fin u.n, ePos.getD (v.val * k + j.val) 0
        ≤ ∑ _v : Fin u.n, ext.1.2.2 := Finset.sum_le_sum fun v _ => by
          have hidx : v.val * k + j.val < u.n * k := by
            calc v.val * k + j.val < v.val * k + k := by omega
              _ = (v.val + 1) * k := by ring
              _ ≤ u.n * k := Nat.mul_le_mul_right k v.isLt
          exact (heMax_le_all _ hidx).1
      _ = u.n * ext.1.2.2 := by simp [Finset.sum_const]
      _ ≤ _ := by omega
  have hcentCapN : ∀ j : Fin k, (∑ v : Fin u.n, eNeg.getD (v.val * k + j.val) 0) ≤
      u.n * ext.1.2.2 + 2 := fun j => by
    calc ∑ v : Fin u.n, eNeg.getD (v.val * k + j.val) 0
        ≤ ∑ _v : Fin u.n, ext.1.2.2 := Finset.sum_le_sum fun v _ => by
          have hidx : v.val * k + j.val < u.n * k := by
            calc v.val * k + j.val < v.val * k + k := by omega
              _ = (v.val + 1) * k := by ring
              _ ≤ u.n * k := Nat.mul_le_mul_right k v.isLt
          exact (heMax_le_all _ hidx).2
      _ = u.n * ext.1.2.2 := by simp [Finset.sum_const]
      _ ≤ _ := by omega
  have hcentSpec := stCentLoop_spec u.n k (u.n * ext.1.2.2 + 2) hk_pos ePos eNeg hcentCapP hcentCapN
  have hcent_ok : chk.1.2.2.1 = 1 := by
    change (List.range k).foldl (stCentEqStep (k, _, _)) 1 = 1
    rw [stCentEqFold_eq_one_iff]
    intro j hj
    have hs := hcentSpec ⟨j, hj⟩
    change (Countdown.output stCentRem stCentFlag stCentStep
        ((u.n * k, 0, 0, k, u.n * ext.1.2.2 + 2),
          (ePos, eNeg, (List.range k).map (stZeroWord k),
            (List.range k).map (stZeroWord k)))).2.2.2.1.getD j 0 =
      (Countdown.output stCentRem stCentFlag stCentStep
        ((u.n * k, 0, 0, k, u.n * ext.1.2.2 + 2),
          (ePos, eNeg, (List.range k).map (stZeroWord k),
            (List.range k).map (stZeroWord k)))).2.2.2.2.getD j 0
    rw [hs.1, hs.2]
    have hc := hcent ⟨j, hj⟩
    rw [cutToSpectral_measure_eq hd, stInvDeg_measure_eq u hu] at hc
    unfold unifProbMeasure Output.embedding readNumber at hc; dsimp only at hc
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    have hn_ne : (u.n : ℝ) ≠ 0 := by exact_mod_cast (by have := hu.n_ge_two; omega : u.n ≠ 0)
    have hsumR : ∑ v : Fin u.n, ((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) = 0 := by
      have hmul : (1 / (u.n : ℝ) / (D : ℝ)) *
          ∑ v : Fin u.n, ((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) = 0 := by
        rw [Finset.mul_sum]
        have hcongr : ∑ v : Fin u.n, (1 / (u.n : ℝ) / (D : ℝ)) *
            ((I.embedPos v ⟨j, hj⟩ : ℝ) - (I.embedNeg v ⟨j, hj⟩ : ℝ)) =
            ∑ v : Fin u.n, (1 / (u.n : ℝ)) *
              ((((ySolve.2.2.2.getD (v.val * k + j) (0, 0)).1 : ℝ) -
                ((ySolve.2.2.2.getD (v.val * k + j) (0, 0)).2 : ℝ)) / (D : ℝ)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          change (1 / (u.n : ℝ) / (D : ℝ)) * (((ySolve.2.2.2.getD (v.val * k + j) (0, 0)).1 : ℝ) -
            ((ySolve.2.2.2.getD (v.val * k + j) (0, 0)).2 : ℝ)) = _
          field_simp [hn_ne, hD_ne]
        rw [hcongr]; exact hc
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hsumR
    have hnat : (∑ v : Fin u.n, I.embedPos v ⟨j, hj⟩) = (∑ v : Fin u.n, I.embedNeg v ⟨j, hj⟩) := by
      exact_mod_cast hsumR
    have hL : ∑ v : Fin u.n, ePos.getD (v.val * k + j) 0 = ∑ v : Fin u.n, I.embedPos v ⟨j, hj⟩ :=
      Finset.sum_congr rfl fun v _ => hePos_get v ⟨j, hj⟩
    have hR : ∑ v : Fin u.n, eNeg.getD (v.val * k + j) 0 = ∑ v : Fin u.n, I.embedNeg v ⟨j, hj⟩ :=
      Finset.sum_congr rfl fun v _ => heNeg_get v ⟨j, hj⟩
    rw [hL, hR]; exact hnat
  let vSq : Fin u.n → ℕ := fun v => ∑ j : Fin k,
    let p := ePos.getD (v.val * k + j.val) 0
    let q := eNeg.getD (v.val * k + j.val) 0
    let df := if q ≤ p then p - q else q - p
    df * df
  have hvSq_le : ∀ v : Fin u.n, vSq v ≤ k * ext.1.2.2 * ext.1.2.2 := fun v => by
    calc vSq v ≤ ∑ _j : Fin k, ext.1.2.2 * ext.1.2.2 := Finset.sum_le_sum fun j _ => by
          have hidx : v.val * k + j.val < u.n * k := by
            calc v.val * k + j.val < v.val * k + k := by omega
              _ = (v.val + 1) * k := by ring
              _ ≤ u.n * k := Nat.mul_le_mul_right k v.isLt
          have h1 := heMax_le_all _ hidx
          have hdiff : (if eNeg.getD (v.val * k + j.val) 0 ≤ ePos.getD (v.val * k + j.val) 0
              then ePos.getD (v.val * k + j.val) 0 - eNeg.getD (v.val * k + j.val) 0
              else eNeg.getD (v.val * k + j.val) 0 - ePos.getD (v.val * k + j.val) 0) ≤
              ext.1.2.2 := by split_ifs <;> omega
          exact Nat.mul_le_mul hdiff hdiff
      _ = k * (ext.1.2.2 * ext.1.2.2) := by simp [Finset.sum_const]
      _ = k * ext.1.2.2 * ext.1.2.2 := by ring
  have hnormCap : (∑ v : Fin u.n, vSq v) ≤ u.n * k * ext.1.2.2 * ext.1.2.2 + 2 := by
    calc ∑ v : Fin u.n, vSq v
        ≤ ∑ _v : Fin u.n, k * ext.1.2.2 * ext.1.2.2 := Finset.sum_le_sum fun v _ => hvSq_le v
      _ = u.n * (k * ext.1.2.2 * ext.1.2.2) := by simp [Finset.sum_const]
      _ = u.n * k * ext.1.2.2 * ext.1.2.2 := by ring
      _ ≤ _ := by omega
  have hnormSpec := stNormLoop_spec u.n k (u.n * k * ext.1.2.2 * ext.1.2.2 + 2)
    hk_pos ePos eNeg vSq (fun _ => rfl) hnormCap
  have hvSq_real : ∀ v : Fin u.n, (vSq v : ℝ) = (D : ℝ) ^ 2 * vecNormSq (I.toEmbedding v) := by
    intro v
    dsimp only [vSq]; unfold vecNormSq RoundCoreData.toEmbedding
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hePos_get v j, heNeg_get v j]
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    have hsq := stAbsDiff_real_sq (I.embedPos v j) (I.embedNeg v j)
    rw [Nat.cast_mul, ← sq, hsq, div_pow]
    change _ = (D : ℝ) ^ 2 * (((I.embedPos v j : ℝ) - (I.embedNeg v j : ℝ)) ^ 2 / (D : ℝ) ^ 2)
    field_simp [hD_ne]
  have hnorm_real : ((∑ v : Fin u.n, vSq v : ℕ) : ℝ) =
      (u.n : ℝ) * (D : ℝ) ^ 2 * normSq (d.toMeasure hd) I.toEmbedding := by
    rw [stInvDeg_measure_eq u hu]; unfold normSq unifProbMeasure; dsimp only
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hvSq_real v]
    have hn_ne : (u.n : ℝ) ≠ 0 := by exact_mod_cast (by have := hu.n_ge_two; omega : u.n ≠ 0)
    field_simp [hn_ne]
  have hemb_eq : Output.embedding (n := d.n) (k := Output.embedDim ySolve) ySolve = I.toEmbedding :=
    (dvBuildRoundCore_toEmbedding d ySolve).symm
  have hnorm_pos' : 0 < normSq (d.toMeasure hd) I.toEmbedding := by
    rw [cutToSpectral_measure_eq hd] at hnorm_pos
    rw [← hemb_eq]; exact hnorm_pos
  have hbal' : IsBalanced (d.toMeasure hd)
      (8 * (cutToSpectral d).effKappa / ((cutToSpectral d).ε / 32))
      (normalizeEmbed (d.toMeasure hd) I.toEmbedding) := by
    rw [cutToSpectral_measure_eq hd] at hbal
    rw [← hemb_eq]; exact hbal
  have hnorm1 : 1 ≤ chk.1.2.2.2.1 := by
    change 1 ≤ (Countdown.output stNormRem stNormFlag stNormStep
      ((u.n * k, 0, 0, k), (0, 0, 0, u.n * k * ext.1.2.2 * ext.1.2.2 + 2), (ePos, eNeg))).2.1.2.1
    rw [hnormSpec.1]
    have hposR : (0 : ℝ) < ((∑ v : Fin u.n, vSq v : ℕ) : ℝ) := by
      rw [hnorm_real]
      have hn : (0 : ℝ) < (u.n : ℝ) := by exact_mod_cast (by have := hu.n_ge_two; omega : 0 < u.n)
      have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      positivity
    have hposN : 0 < ∑ v : Fin u.n, vSq v := by exact_mod_cast hposR
    omega
  have hbalNat : 3 * u.n * chk.1.2.2.2.2 ≤ 2560 * chk.1.2.2.2.1 := by
    change 3 * u.n * (Countdown.output stNormRem stNormFlag stNormStep
        ((u.n * k, 0, 0, k), (0, 0, 0, u.n * k * ext.1.2.2 * ext.1.2.2 + 2),
          (ePos, eNeg))).2.1.2.2.1 ≤
      2560 * (Countdown.output stNormRem stNormFlag stNormStep
        ((u.n * k, 0, 0, k), (0, 0, 0, u.n * k * ext.1.2.2 * ext.1.2.2 + 2), (ePos, eNeg))).2.1.2.1
    rw [hnormSpec.1, hnormSpec.2]
    have hsup : ∀ v : Fin u.n, 3 * u.n * vSq v ≤ 2560 * ∑ w : Fin u.n, vSq w := by
      intro v
      have hbv := hbal'.2 v
      rw [vecNormSq_normalizeEmbed (d.toMeasure hd) hnorm_pos' v, cutToSpectral_eps_eq hd] at hbv
      have heff : (cutToSpectral d).effKappa = 5 / 3 := by
        unfold DirectedSpectralData.effKappa DirectedSpectralData.κ cutToSpectral
        dsimp only [d, UnifiedVertexCutData.toInvDegCutData]; norm_num
      rw [heff] at hbv
      have hbv' :
          vecNormSq (I.toEmbedding v) / normSq (d.toMeasure hd) I.toEmbedding ≤ 2560 / 3 := by
        linarith
      have hmul :
          3 * vecNormSq (I.toEmbedding v) ≤ 2560 * normSq (d.toMeasure hd) I.toEmbedding := by
        rw [div_le_div_iff₀ hnorm_pos' (by norm_num : (0 : ℝ) < 3)] at hbv'; linarith
      have hR : ((3 * u.n * vSq v : ℕ) : ℝ) ≤ ((2560 * ∑ w : Fin u.n, vSq w : ℕ) : ℝ) := by
        push_cast; rw [hvSq_real v, ← Nat.cast_sum, hnorm_real]
        have hfac : (0 : ℝ) ≤ (u.n : ℝ) * (D : ℝ) ^ 2 := by positivity
        nlinarith
      exact_mod_cast hR
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin u.n)) with hemp | hne
    · have h0 : Finset.univ.sup vSq = 0 := by rw [hemp]; simp
      rw [h0]; omega
    · obtain ⟨v0, _, hv0⟩ := Finset.exists_mem_eq_sup _ hne vSq
      rw [hv0]; exact hsup v0
  exact ⟨hpre, hemax, ⟨hcent_ok, hnorm1, hbalNat⟩⟩

/-- Exact semantic specification of Stage 2 (`stBuildDualCertFn`): on valid `I` (`I.d = d`),
produces `wVal : Fin I.d.m → ℕ` such that `dc := ⟨I.d, D_ell, wVal, I.deltaNum, I.deltaDen⟩`
is a valid `DualCertData` with `built.2 = dc.toFlat`,
`dc.ellReal e = sqDist (roundScaledEmbed I) ...`,
`u.R ≤ dc.R ≤ cn.R_dc_cap`, and `wVal e ≤ cn.wMaxCap`. -/
theorem stBuildDualCert_spec (P : StParams) (u : UnifiedVertexCutData) (hu : u.Valid)
    (I : RoundCoreData) (hI : I.Valid) (hId : I.d = u.toInvDegCutData)
    (hk_le : I.k ≤ (stCapNums P (u.n, u.m, u.U)).k_cap)
    (hD_le : I.embedDen ≤ (stCapNums P (u.n, u.m, u.U)).M_cap)
    (hE_le : I.embedMax ≤ (stCapNums P (u.n, u.m, u.U)).M_cap)
    (hRI_le : I.R ≤ (stCapNums P (u.n, u.m, u.U)).R_I)
    (hdelN : I.deltaNum = u.toInvDegCutData.delta)
    (hdelD : I.deltaDen = u.toInvDegCutData.U) :
    let cn := stCapNums P (u.n, u.m, u.U)
    let built := stBuildDualCertFn I.toFlat
    let norm := roundComputeNorm I.toFlat
    let qNum := norm.1.2.2.2.1
    let qDen := norm.1.2.2.2.2.1
    let D_ell := (I.embedDen * qDen) * (I.embedDen * qDen)
    ∃ (wVal : Fin I.d.m → ℕ),
      let dc : DualCertData := ⟨I.d, D_ell, wVal, I.deltaNum, I.deltaDen⟩
      ∃ (_hdc : dc.Valid),
        built.2 = dc.toFlat ∧
        built.1.2.2.2.2.2 = List.ofFn wVal ∧
        (∀ e : Fin I.d.m, dc.ellReal e = sqDist (roundScaledEmbed I) (I.d.tail e) (I.d.head e)) ∧
        (∀ e : Fin I.d.m, wVal e ≤ cn.wMaxCap) ∧
        D_ell ≤ cn.dEllCap ∧
        qNum ≤ cn.qNumCap ∧ qDen ≤ cn.qDenCap ∧
        u.R ≤ dc.R ∧ dc.R ≤ cn.R_dc_cap := by
  intro cn built norm qNum qDen D_ell
  have hns := roundComputeNorm_spec I hI
  have hnp := roundComputeNorm_poly I hI
  have hqNum_ge : 32 ≤ qNum := hns.2.2.2.1
  have hqDen_ge : 33 ≤ qDen := hns.2.2.2.2.1
  have hqNum_le : qNum ≤ cn.qNumCap := by
    rw [stCapNums_qNum P (u.n, u.m, u.U)]
    have hRI3 : I.R ^ 3 ≤ cn.R_I * cn.R_I * cn.R_I := by
      rw [show I.R ^ 3 = I.R * I.R * I.R by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul hRI_le hRI_le) hRI_le
    exact hnp.2.2.2.1.trans (Nat.mul_le_mul_left 32 hRI3)
  have hqDen_le : qDen ≤ cn.qDenCap := by
    rw [stCapNums_qDen P (u.n, u.m, u.U)]
    have hRI3 : I.R ^ 3 ≤ cn.R_I * cn.R_I * cn.R_I := by
      rw [show I.R ^ 3 = I.R * I.R * I.R by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul hRI_le hRI_le) hRI_le
    exact hnp.2.2.2.2.1.trans (Nat.mul_le_mul_left 33 hRI3)
  have hDell_pos : 1 ≤ D_ell := by
    have h1 : 1 ≤ I.embedDen * qDen := Nat.mul_pos hI.embedDen_pos (by omega)
    exact Nat.mul_pos h1 h1
  have hDell_le : D_ell ≤ cn.dEllCap := by
    rw [stCapNums_dEll P (u.n, u.m, u.U)]
    have h1 : I.embedDen * qDen ≤ cn.M_cap * cn.qDenCap := Nat.mul_le_mul hD_le hqDen_le
    exact Nat.mul_le_mul h1 h1
  have heMax_eq : norm.1.2.2.2.2.2.2.2 = I.embedMax := roundComputeNorm_eMax_eq I hI
  let wVal : Fin I.d.m → ℕ := fun e =>
    (qNum * qNum) * ∑ j : Fin I.k,
      let lhs := I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j
      let rhs := I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j
      let df := if rhs ≤ lhs then lhs - rhs else rhs - lhs
      df * df
  have hePos_get : ∀ v : Fin I.d.n, ∀ j : Fin I.k,
      I.embedPosFlat.getD (v.val * I.k + j.val) 0 = I.embedPos v j := by
    intro v j
    have hidx : v.val * I.k + j.val < I.d.n * I.k := by
      calc v.val * I.k + j.val < v.val * I.k + I.k := by omega
        _ = (v.val + 1) * I.k := by ring
        _ ≤ I.d.n * I.k := Nat.mul_le_mul_right I.k v.isLt
    unfold RoundCoreData.embedPosFlat
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
    have hdiv : (v.val * I.k + j.val) / I.k = v.val := by
      rw [Nat.mul_comm v.val I.k, Nat.mul_add_div hI.k_pos, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (v.val * I.k + j.val) % I.k = j.val := by
      rw [Nat.mul_comm v.val I.k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp [hdiv, hmod, v.isLt, j.isLt]
  have heNeg_get : ∀ v : Fin I.d.n, ∀ j : Fin I.k,
      I.embedNegFlat.getD (v.val * I.k + j.val) 0 = I.embedNeg v j := by
    intro v j
    have hidx : v.val * I.k + j.val < I.d.n * I.k := by
      calc v.val * I.k + j.val < v.val * I.k + I.k := by omega
        _ = (v.val + 1) * I.k := by ring
        _ ≤ I.d.n * I.k := Nat.mul_le_mul_right I.k v.isLt
    unfold RoundCoreData.embedNegFlat
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
    have hdiv : (v.val * I.k + j.val) / I.k = v.val := by
      rw [Nat.mul_comm v.val I.k, Nat.mul_add_div hI.k_pos, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (v.val * I.k + j.val) % I.k = j.val := by
      rw [Nat.mul_comm v.val I.k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp [hdiv, hmod, v.isLt, j.isLt]
  have hemb_le : ∀ v : Fin I.d.n, ∀ j : Fin I.k,
      I.embedPos v j ≤ I.embedMax ∧ I.embedNeg v j ≤ I.embedMax := fun v j => by
    have h1 : max (I.embedPos v j) (I.embedNeg v j) ≤
        Finset.univ.sup (fun j' : Fin I.k => max (I.embedPos v j') (I.embedNeg v j')) :=
      Finset.le_sup (f := fun j' : Fin I.k => max (I.embedPos v j') (I.embedNeg v j'))
        (Finset.mem_univ j)
    have h2 : Finset.univ.sup (fun j' : Fin I.k => max (I.embedPos v j') (I.embedNeg v j')) ≤
        I.embedMax :=
      Finset.le_sup (f := fun v' : Fin I.d.n =>
        Finset.univ.sup fun j' : Fin I.k => max (I.embedPos v' j') (I.embedNeg v' j'))
        (Finset.mem_univ v)
    exact ⟨(le_max_left _ _).trans (h1.trans h2), (le_max_right _ _).trans (h1.trans h2)⟩
  have hraw_le : ∀ e : Fin I.d.m,
      (∑ j : Fin I.k,
        let lhs := I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j
        let rhs := I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j
        let df := if rhs ≤ lhs then lhs - rhs else rhs - lhs
        df * df) ≤ I.k * (2 * I.embedMax) * (2 * I.embedMax) := fun e => by
    calc _ ≤ ∑ _j : Fin I.k, (2 * I.embedMax) * (2 * I.embedMax) := Finset.sum_le_sum fun j _ => by
          have h1 := (hemb_le (I.d.tail e) j).1
          have h2 := (hemb_le (I.d.tail e) j).2
          have h3 := (hemb_le (I.d.head e) j).1
          have h4 := (hemb_le (I.d.head e) j).2
          have hd : (if I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j ≤
              I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j
              then I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j -
                (I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j)
              else I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j -
                (I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j)) ≤ 2 * I.embedMax := by
            split_ifs <;> omega
          exact Nat.mul_le_mul hd hd
      _ = I.k * ((2 * I.embedMax) * (2 * I.embedMax)) := by simp [Finset.sum_const]
      _ = I.k * (2 * I.embedMax) * (2 * I.embedMax) := by ring
  set wCap := (qNum * qNum) * (I.k * (2 * norm.1.2.2.2.2.2.2.2) * (2 * norm.1.2.2.2.2.2.2.2) + 1) +
      I.k * (2 * norm.1.2.2.2.2.2.2.2) * (2 * norm.1.2.2.2.2.2.2.2) + 2
  have hwVal_le_cap : ∀ e : Fin I.d.m, wVal e ≤ wCap := fun e => by
    dsimp only [wVal, wCap]; rw [heMax_eq]
    have h1 := Nat.mul_le_mul_left (qNum * qNum) ((hraw_le e).trans (Nat.le_add_right _ 1))
    exact h1.trans (by omega)
  have hraw_le_cap : ∀ e : Fin I.d.m,
      (∑ j : Fin I.k,
        let lhs := I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j
        let rhs := I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j
        let df := if rhs ≤ lhs then lhs - rhs else rhs - lhs
        df * df) ≤ wCap := fun e => by
    have hq1 : 1 ≤ qNum * qNum := Nat.mul_pos (by omega) (by omega)
    exact (Nat.le_mul_of_pos_left _ hq1).trans (hwVal_le_cap e)
  have ht_get : ∀ e : Fin I.d.m, (List.ofFn fun i : Fin I.d.m => (I.d.tail i).val).getD e.val 0 =
      (I.d.tail e).val := fun e => by
    rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]
  have hh_get : ∀ e : Fin I.d.m, (List.ofFn fun i : Fin I.d.m => (I.d.head i).val).getD e.val 0 =
      (I.d.head e).val := fun e => by
    rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]
  have hedgeSpec := stEdgeSqLoop_spec I.d.m I.k (qNum * qNum) wCap hI.k_pos
    (List.ofFn fun e : Fin I.d.m => (I.d.tail e).val)
    (List.ofFn fun e : Fin I.d.m => (I.d.head e).val)
    I.embedPosFlat I.embedNegFlat wVal
    (fun e => by
      dsimp only [wVal]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ht_get e, hh_get e, hePos_get, heNeg_get, hePos_get, heNeg_get])
    (fun e => by
      have h := hraw_le_cap e
      convert h using 2 with j
      dsimp only
      rw [ht_get e, hh_get e, hePos_get, heNeg_get, hePos_get, heNeg_get])
    hwVal_le_cap
  let dc : DualCertData := ⟨I.d, D_ell, wVal, I.deltaNum, I.deltaDen⟩
  have hdc : dc.Valid :=
    { d_valid := hI.d_valid, D_ell_pos := hDell_pos,
      deltaNum_pos := hI.deltaNum_pos, deltaDen_pos := hI.deltaDen_pos }
  have hwVal_le_wMax : ∀ e : Fin I.d.m, wVal e ≤ cn.wMaxCap := fun e => by
    rw [stCapNums_wMax P (u.n, u.m, u.U)]
    have hq2 : qNum * qNum ≤ cn.qNumCap * cn.qNumCap := Nat.mul_le_mul hqNum_le hqNum_le
    have h2 : I.k * (2 * I.embedMax) * (2 * I.embedMax) ≤
        cn.k_cap * (2 * cn.M_cap) * (2 * cn.M_cap) + 1 := by
      have hE2 : 2 * I.embedMax ≤ 2 * cn.M_cap := Nat.mul_le_mul_left 2 hE_le
      exact (Nat.mul_le_mul (Nat.mul_le_mul hk_le hE2) hE2).trans (Nat.le_succ _)
    exact Nat.mul_le_mul hq2 ((hraw_le e).trans h2)
  have hbuilt1_w : built.1.2.2.2.2.2 = List.ofFn wVal := hedgeSpec
  have hbuilt2 : built.2 = dc.toFlat := by
    change (((I.d.n, I.d.m, I.d.U, D_ell, I.deltaNum, I.deltaDen),
      (List.ofFn fun e => (I.d.tail e).val, List.ofFn fun e => (I.d.head e).val,
       List.ofFn I.d.cVNum, List.ofFn I.d.cENum, built.1.2.2.2.2.2)) : DualCertFlat) =
      (((I.d.n, I.d.m, I.d.U, D_ell, I.deltaNum, I.deltaDen),
      (List.ofFn fun e => (I.d.tail e).val, List.ofFn fun e => (I.d.head e).val,
       List.ofFn I.d.cVNum, List.ofFn I.d.cENum, List.ofFn wVal)) : DualCertFlat)
    rw [hbuilt1_w]
  have hell_eq : ∀ e : Fin I.d.m,
      dc.ellReal e = sqDist (roundScaledEmbed I) (I.d.tail e) (I.d.head e) := by
    intro e
    unfold DualCertData.ellReal sqDist roundScaledEmbed RoundCoreData.toEmbedding
    dsimp only [dc, wVal, D_ell]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hD_ne : (I.embedDen : ℝ) ≠ 0 := by
      exact_mod_cast (by have := hI.embedDen_pos; omega : I.embedDen ≠ 0)
    have hqD_ne : (qDen : ℝ) ≠ 0 := by exact_mod_cast (by omega : qDen ≠ 0)
    have hsq := stAbsDiff_real_sq
      (I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j)
      (I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j)
    rw [Nat.cast_mul]
    set diffN := if I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j ≤
        I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j
      then I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j -
        (I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j)
      else I.embedNeg (I.d.tail e) j + I.embedPos (I.d.head e) j -
        (I.embedPos (I.d.tail e) j + I.embedNeg (I.d.head e) j)
    have hsq' : (diffN : ℝ) * (diffN : ℝ) =
        ((I.embedPos (I.d.tail e) j : ℝ) + (I.embedNeg (I.d.head e) j : ℝ) -
         ((I.embedNeg (I.d.tail e) j : ℝ) + (I.embedPos (I.d.head e) j : ℝ))) ^ 2 := by
      rw [← sq]; push_cast at hsq; exact hsq
    rw [hsq']
    push_cast
    change ((qNum : ℝ) * (qNum : ℝ) *
        (((I.embedPos (I.d.tail e) j : ℝ) + (I.embedNeg (I.d.head e) j : ℝ) -
          ((I.embedNeg (I.d.tail e) j : ℝ) + (I.embedPos (I.d.head e) j : ℝ))) ^ 2)) /
      ((I.embedDen : ℝ) * (qDen : ℝ) * ((I.embedDen : ℝ) * (qDen : ℝ))) =
      ((qNum : ℝ) / (qDen : ℝ) *
          (((I.embedPos (I.d.tail e) j : ℝ) - (I.embedNeg (I.d.tail e) j : ℝ)) /
            (I.embedDen : ℝ)) -
       (qNum : ℝ) / (qDen : ℝ) *
          (((I.embedPos (I.d.head e) j : ℝ) - (I.embedNeg (I.d.head e) j : ℝ)) /
            (I.embedDen : ℝ))) ^ 2
    field_simp [hD_ne, hqD_ne]; ring
  have hR_ge : u.R ≤ dc.R := by
    have h1 : u.R ≤ I.d.R := by
      rw [hId]; exact (UnifiedVertexCutData.toUniformCutData_R_bounds hu).1
    unfold DualCertData.R; dsimp only [dc]; omega
  have hR_le : dc.R ≤ cn.R_dc_cap := by
    rw [stCapNums_Rdc P (u.n, u.m, u.U)]
    have hK_eq : (if 3 ≤ u.U then u.U else 3) = u.K := by
      unfold UnifiedVertexCutData.K; split_ifs <;> omega
    have hUd : u.n * (if 3 ≤ u.U then u.U else 3) = u.toInvDegCutData.U := by rw [hK_eq]; rfl
    have hellMax : Finset.univ.sup wVal ≤ cn.wMaxCap := Finset.sup_le fun e _ => hwVal_le_wMax e
    have hdR : I.d.R = 2 * (2 + u.n + u.m + u.toInvDegCutData.U) := by rw [hId]; rfl
    have hdel_le : u.toInvDegCutData.delta ≤ u.toInvDegCutData.U :=
      (UnifiedVertexCutData.toInvDegCutData_valid hu).delta_le
    dsimp only; rw [hUd]
    change 4 + I.d.R + D_ell + Finset.univ.sup wVal + I.deltaNum + I.deltaDen ≤
      4 * (128 + u.n + u.m + u.toInvDegCutData.U + cn.wMaxCap + cn.dEllCap)
    rw [hdR, hdelN, hdelD]; omega
  exact ⟨wVal, hdc, hbuilt2, hbuilt1_w, hell_eq, hwVal_le_wMax,
    hDell_le, hqNum_le, hqDen_le, hR_ge, hR_le⟩

/-- Exact semantic specification of Stage 3 (`stBuildTaFlatFn`): on valid `I`
(`I.d = u.toInvDegCutData`),
bidirected `u`, and `out : DualCertOut` accepted by `dc` with `inputMetric out ≤ cn.D_phi_cap`,
produces a valid `TaRoundData` with `stBuildTaFlatFn (built.1, out) = ta.toFlat`,
`ta.kappaReal = 2560 / 3`, `ta.deltaReal = u.δEff`, `u.R ≤ ta.R ≤ cn.U_ta_cap`, and the exact
Cauchy–Schwarz dual length sum bound! -/
private lemma stGetD_map_range {f : ℕ → ℕ} {N i : ℕ} (hi : i < N) :
    ((List.range N).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

theorem stBuildTaFlat_spec (P : StParams) (u : UnifiedVertexCutData) (hu : u.Valid)
    (hbi_noloop : ∀ e : Fin u.m, u.tail e ≠ u.head e)
    (hbi_sym : ∀ e : Fin u.m, ∃ e' : Fin u.m, u.tail e' = u.head e ∧ u.head e' = u.tail e)
    (hbi_inj : ∀ e₁ e₂ : Fin u.m, u.tail e₁ = u.tail e₂ → u.head e₁ = u.head e₂ → e₁ = e₂)
    (I : RoundCoreData) (hI : I.Valid) (hId : I.d = u.toInvDegCutData)
    (hk_le : I.k ≤ (stCapNums P (u.n, u.m, u.U)).k_cap)
    (hD_le : I.embedDen ≤ (stCapNums P (u.n, u.m, u.U)).M_cap)
    (hE_le : I.embedMax ≤ (stCapNums P (u.n, u.m, u.U)).M_cap)
    (hRI_le : I.R ≤ (stCapNums P (u.n, u.m, u.U)).R_I)
    (hkapN : I.kapNum = 2560) (hkapD : I.kapDen = 3)
    (hdelN : I.deltaNum = u.toInvDegCutData.delta)
    (hdelD : I.deltaDen = u.toInvDegCutData.U)
    (wVal : Fin I.d.m → ℕ)
    (hdc : (⟨I.d, (I.embedDen * (roundComputeNorm I.toFlat).1.2.2.2.2.1) *
      (I.embedDen * (roundComputeNorm I.toFlat).1.2.2.2.2.1), wVal, I.deltaNum, I.deltaDen⟩ :
      DualCertData).Valid)
    (hdc_w : (stBuildDualCertFn I.toFlat).1.2.2.2.2.2 = List.ofFn wVal)
    (hdc_ell : ∀ e : Fin I.d.m,
      (wVal e : ℝ) / (((I.embedDen * (roundComputeNorm I.toFlat).1.2.2.2.2.1) *
        (I.embedDen * (roundComputeNorm I.toFlat).1.2.2.2.2.1) : ℕ) : ℝ) =
      sqDist (roundScaledEmbed I) (I.d.tail e) (I.d.head e))
    (hdc_wMax : ∀ e : Fin I.d.m, wVal e ≤ (stCapNums P (u.n, u.m, u.U)).wMaxCap)
    (out : DualCertOut)
    (hgate : stDcGatePred (((stBuildDualCertFn I.toFlat).1, out),
      ((stCapNums P (u.n, u.m, u.U)).D_phi_cap, [])))
    (hacc_dc : (⟨I.d, (I.embedDen * (roundComputeNorm I.toFlat).1.2.2.2.2.1) *
      (I.embedDen * (roundComputeNorm I.toFlat).1.2.2.2.2.1), wVal, I.deltaNum, I.deltaDen⟩ :
      DualCertData).Accepts hdc out)
    (hmet_out : inputMetric out ≤ (stCapNums P (u.n, u.m, u.U)).D_phi_cap) :
    let cn := stCapNums P (u.n, u.m, u.U)
    let built := stBuildDualCertFn I.toFlat
    ∃ (ta : TaRoundData) (_ : ta.Valid) (_ : ta.n = u.n) (hm_eq : ta.m = u.m),
      ta.k = I.k ∧
      (∀ e : Fin ta.m, (ta.tail e).val = (u.tail (e.cast hm_eq)).val ∧
        (ta.head e).val = (u.head (e.cast hm_eq)).val) ∧
      stBuildTaFlatFn (built.1, out) = ta.toFlat ∧
      ta.kappaReal = 2560 / 3 ∧
      ta.deltaReal = u.δEff ∧
      u.R ≤ ta.R ∧ ta.R ≤ cn.U_ta_cap ∧
      (∑ v : Fin ta.n, ta.ellReal v) ≤
        Real.sqrt (2 * (2 * embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid)
          (roundScaledEmbed I) + u.δEff)) *
          Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) + u.δEff := by
  intro cn built
  have hns := roundComputeNorm_spec I hI
  have hnp := roundComputeNorm_poly I hI
  set norm := roundComputeNorm I.toFlat
  set qNum := norm.1.2.2.2.1
  set qDen := norm.1.2.2.2.2.1
  set D_ell := (I.embedDen * qDen) * (I.embedDen * qDen)
  set D_phi := out.1.2
  have hqNum_ge : 32 ≤ qNum := hns.2.2.2.1
  have hqDen_ge : 33 ≤ qDen := hns.2.2.2.2.1
  have hDphi_pos : 1 ≤ D_phi := hgate.2.1
  have hDphi_le : D_phi ≤ cn.D_phi_cap := hgate.2.2.1
  have hD_ell_p : 1 ≤ D_ell := hdc.D_ell_pos
  have hqNum_le : qNum ≤ cn.qNumCap := by
    rw [stCapNums_qNum P (u.n, u.m, u.U)]
    have hRI3 : I.R ^ 3 ≤ cn.R_I * cn.R_I * cn.R_I := by
      rw [show I.R ^ 3 = I.R * I.R * I.R by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul hRI_le hRI_le) hRI_le
    exact hnp.2.2.2.1.trans (Nat.mul_le_mul_left 32 hRI3)
  have hqDen_le : qDen ≤ cn.qDenCap := by
    rw [stCapNums_qDen P (u.n, u.m, u.U)]
    have hRI3 : I.R ^ 3 ≤ cn.R_I * cn.R_I * cn.R_I := by
      rw [show I.R ^ 3 = I.R * I.R * I.R by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul hRI_le hRI_le) hRI_le
    exact hnp.2.2.2.2.1.trans (Nat.mul_le_mul_left 33 hRI3)
  have hDell_le : D_ell ≤ cn.dEllCap := by
    rw [stCapNums_dEll P (u.n, u.m, u.U)]
    exact Nat.mul_le_mul (Nat.mul_le_mul hD_le hqDen_le) (Nat.mul_le_mul hD_le hqDen_le)
  have hphi_mem := stDualCertOut_mem_le_inputMetric out
  have hphi_get : ∀ v : Fin I.d.n,
      out.2.1.getD v.val 0 ≤ cn.D_phi_cap ∧ out.2.2.getD v.val 0 ≤ cn.D_phi_cap := by
    intro v
    have hlen1 : out.2.1.length = I.d.n := hgate.2.2.2.1
    have hlen2 : out.2.2.length = I.d.n := hgate.2.2.2.2
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact ⟨(hphi_mem.2.1 _ (List.getElem_mem _)).trans hmet_out,
           (hphi_mem.2.2 _ (List.getElem_mem _)).trans hmet_out⟩
  have hbi_I : IsBidirectedOf I.d.toDigraph
      (SimpleGraph.fromRel fun a b => ∃ e : Fin I.d.m, I.d.tail e = a ∧ I.d.head e = b) := by
    have hno : ∀ e : Fin I.d.m, I.d.tail e ≠ I.d.head e := by rw [hId]; exact hbi_noloop
    have hsym : ∀ e : Fin I.d.m,
        ∃ e' : Fin I.d.m, I.d.tail e' = I.d.head e ∧ I.d.head e' = I.d.tail e := by
      rw [hId]; exact hbi_sym
    have hinj : ∀ e₁ e₂ : Fin I.d.m,
        I.d.tail e₁ = I.d.tail e₂ → I.d.head e₁ = I.d.head e₂ → e₁ = e₂ := by
      rw [hId]; exact hbi_inj
    refine ⟨fun e => ⟨hno e, Or.inl ⟨e, rfl, rfl⟩⟩, fun a b hab => ?_, hinj⟩
    rcases hab.2 with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
    · exact ⟨e, ht, hh⟩
    · obtain ⟨e', ht', hh'⟩ := hsym e; exact ⟨e', ht'.trans hh, hh'.trans ht⟩
  have hcV_pos : ∀ v : Fin I.d.n, 0 < I.d.cVNum v := by
    rw [hId]; intro v
    change 0 < u.K * ((u.n + u.degOut v) / (u.degOut v + 1))
    exact Nat.mul_pos (by have := u.K_ge_three; omega)
      (Nat.div_pos (by have := hu.n_ge_two; omega) (Nat.succ_pos _))
  have hcE_zero : ∀ e : Fin I.d.m, I.d.cENum e = 0 := by rw [hId]; intro _; rfl
  have hvl := dualCert_to_vertexLengths_spec hI.d_valid rfl rfl hbi_I hcV_pos hcE_zero
    (roundScaledEmbed I) D_ell hD_ell_p wVal hdc_ell
    I.deltaNum I.deltaDen hI.deltaNum_pos hI.deltaDen_pos out hacc_dc I.d.U hI.d_valid.U_pos
  let gapI : Fin I.d.m → ℕ := fun e =>
    (wVal e * D_phi + D_ell * (out.2.1.getD (I.d.head e).val 0 + out.2.2.getD (I.d.tail e).val 0)) -
    D_ell * (out.2.2.getD (I.d.head e).val 0 + out.2.1.getD (I.d.tail e).val 0)
  let yNumI : Fin I.d.n → ℕ :=
    fun v => (Finset.univ.filter fun e : Fin I.d.m => I.d.head e = v).sup gapI
  let D_y : ℕ := D_ell * D_phi
  let factor : ℕ := 2 * D_y * (I.d.U * I.d.U)
  let ellDen : ℕ := I.d.U * D_y
  let ellNumI : Fin I.d.n → ℕ := fun v => Nat.sqrt (yNumI v * factor) + 1
  have hwL_get : ∀ e : Fin I.d.m, built.1.2.2.2.2.2.getD e.val 0 = wVal e := fun e => by
    rw [hdc_w, List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_ofFn]
  set wMax := (List.range I.d.m).foldl (stListMaxStep (I.d.m, built.1.2.2.2.2.2)) 0
  set phiMax := stMax ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.1)) 0)
    ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.2)) 0)
  set gapCap := wMax * D_phi + 2 * D_ell * phiMax + 2
  have hgap_le_cap : ∀ e : Fin I.d.m, gapI e ≤ gapCap := fun e => by
    have hw_le : wVal e ≤ wMax := by
      rw [← hwL_get e]; exact stListMaxFold_ge I.d.m built.1.2.2.2.2.2 e.val e.isLt
    have hp1 : out.2.1.getD (I.d.head e).val 0 ≤ phiMax := by
      dsimp only [phiMax]; rw [stMax_eq]
      exact (stListMaxFold_ge I.d.n out.2.1 (I.d.head e).val (I.d.head e).isLt).trans
        (le_max_left _ _)
    have hp2 : out.2.2.getD (I.d.tail e).val 0 ≤ phiMax := by
      dsimp only [phiMax]; rw [stMax_eq]
      exact (stListMaxFold_ge I.d.n out.2.2 (I.d.tail e).val (I.d.tail e).isLt).trans
        (le_max_right _ _)
    have hmul1 : wVal e * D_phi ≤ wMax * D_phi := Nat.mul_le_mul_right D_phi hw_le
    have hmul2 : D_ell * (out.2.1.getD (I.d.head e).val 0 + out.2.2.getD (I.d.tail e).val 0) ≤
        2 * D_ell * phiMax := by
      calc D_ell * (out.2.1.getD (I.d.head e).val 0 + out.2.2.getD (I.d.tail e).val 0)
          ≤ D_ell * (phiMax + phiMax) := Nat.mul_le_mul_left D_ell (by omega)
        _ = 2 * D_ell * phiMax := by ring
    dsimp only [gapI, gapCap]; omega
  have hYSpec := stYNumLoop_spec I.d.tail I.d.head D_ell D_phi gapCap
    built.1.2.2.2.2.2 out.2.1 out.2.2 gapI
    (fun e => by dsimp only [gapI]; rw [hwL_get e]) hgap_le_cap
  set yNumL := (Countdown.output stYNumRem stYNumFlag stYNumStep
    ((I.d.m, 0, D_ell, D_phi, gapCap),
      (List.ofFn (fun e => (I.d.tail e).val), List.ofFn (fun e => (I.d.head e).val),
        built.1.2.2.2.2.2, out.2.1, out.2.2,
        (List.range I.d.n).map (stZeroWord I.d.n)))).2.2.2.2.2.2
  have hy_get : ∀ v : Fin I.d.n, yNumL.getD v.val 0 = yNumI v := hYSpec
  set yMax := (List.range I.d.n).foldl (stListMaxStep (I.d.n, yNumL)) 0
  have hy_le_yMax : ∀ v : Fin I.d.n, yNumI v ≤ yMax := fun v => by
    rw [← hy_get v]; exact stListMaxFold_ge I.d.n yNumL v.val v.isLt
  have hEllSpec := stEllLoop_spec I.d.n factor (yMax * factor + 2) yNumL (fun v => by
    rw [hy_get v]
    have h1 : yNumI v * factor ≤ yMax * factor := Nat.mul_le_mul_right factor (hy_le_yMax v)
    have h2 : Nat.sqrt (yNumI v * factor) ≤ yNumI v * factor := Nat.sqrt_le_self _
    omega)
  have hellL_eq : (stBuildEllFn (built.1, out)).2.2.2.2.2 = List.ofFn ellNumI := by
    have h1 : (stBuildEllFn (built.1, out)).2.2.2.2.2 =
        List.ofFn (fun v : Fin I.d.n => Nat.sqrt (yNumL.getD v.val 0 * factor) + 1) := by
      dsimp only [stBuildEllFn, stBuildEllFromYFn, stBuildYNumFn, built, stBuildDualCertFn,
        RoundCoreData.toFlat]
      exact hEllSpec
    rw [h1]; congr 1; funext v; dsimp only [ellNumI]; rw [hy_get v]
  have hyNumI_le_gapCap : ∀ v : Fin I.d.n, yNumI v ≤ cn.gapCap := fun v => by
    refine Finset.sup_le fun e _ => ?_
    rw [stCapNums_gap P (u.n, u.m, u.U)]
    have h1 : wVal e * D_phi ≤ cn.wMaxCap * cn.D_phi_cap :=
      Nat.mul_le_mul (hdc_wMax e) hDphi_le
    have h2 : D_ell * (out.2.1.getD (I.d.head e).val 0 + out.2.2.getD (I.d.tail e).val 0) ≤
        2 * cn.dEllCap * cn.D_phi_cap := by
      have hp1 := (hphi_get (I.d.head e)).1
      have hp2 := (hphi_get (I.d.tail e)).2
      calc D_ell * (out.2.1.getD (I.d.head e).val 0 + out.2.2.getD (I.d.tail e).val 0)
          ≤ cn.dEllCap * (cn.D_phi_cap + cn.D_phi_cap) := Nat.mul_le_mul hDell_le (by omega)
        _ = 2 * cn.dEllCap * cn.D_phi_cap := by ring
    dsimp only [gapI]
    change (wVal e * D_phi +
        D_ell * (out.2.1.getD (I.d.head e).val 0 + out.2.2.getD (I.d.tail e).val 0)) -
      D_ell * (out.2.2.getD (I.d.head e).val 0 + out.2.1.getD (I.d.tail e).val 0) ≤
      cn.wMaxCap * cn.D_phi_cap + 2 * cn.dEllCap * cn.D_phi_cap
    omega
  have hdY_le : D_y ≤ cn.dYCap := by
    rw [stCapNums_dY P (u.n, u.m, u.U)]; exact Nat.mul_le_mul hDell_le hDphi_le
  have hellNumI_le : ∀ v : Fin I.d.n, ellNumI v ≤ cn.ellMaxCap := fun v => by
    rw [stCapNums_ellMax P (u.n, u.m, u.U)]
    have hK_eq : (if 3 ≤ u.U then u.U else 3) = u.K := by
      unfold UnifiedVertexCutData.K; split_ifs <;> omega
    have hUd : u.n * (if 3 ≤ u.U then u.U else 3) = I.d.U := by rw [hK_eq, hId]; rfl
    dsimp only; rw [hUd]
    have hsq : Nat.sqrt (yNumI v * factor) ≤ yNumI v * factor := Nat.sqrt_le_self _
    have hprod : yNumI v * factor ≤ 2 * cn.gapCap * cn.dYCap * (I.d.U * I.d.U) := by
      calc yNumI v * (2 * D_y * (I.d.U * I.d.U))
          = 2 * (yNumI v * D_y) * (I.d.U * I.d.U) := by ring
        _ ≤ 2 * (cn.gapCap * cn.dYCap) * (I.d.U * I.d.U) :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (hyNumI_le_gapCap v) hdY_le))
        _ = 2 * cn.gapCap * cn.dYCap * (I.d.U * I.d.U) := by ring
    dsimp only [ellNumI]
    change Nat.sqrt (yNumI v * factor) + 1 ≤ 2 * cn.gapCap * cn.dYCap * (I.d.U * I.d.U) + 2
    omega
  set ePos_taL := (List.range (I.d.n * I.k)).map (stScaleWord ((I.d.n * I.k, qNum), I.embedPosFlat))
  set eNeg_taL := (List.range (I.d.n * I.k)).map (stScaleWord ((I.d.n * I.k, qNum), I.embedNegFlat))
  set ellMax := (List.range I.d.n).foldl (stListMaxStep (I.d.n, List.ofFn ellNumI)) 0
  set eMax_ta := (List.range (I.d.n * I.k)).foldl (stEMaxStep (I.d.n * I.k, ePos_taL, eNeg_taL)) 0
  set U_ta :=
    stMax 2560 (stMax I.d.U (stMax (I.embedDen * qDen) (stMax ellDen (stMax ellMax eMax_ta))))
  let ta : TaRoundData :=
    { n := I.d.n, m := I.d.m, k := I.k, U := U_ta,
      tail := I.d.tail, head := I.d.head,
      embedPos := fun v j => qNum * I.embedPos v j,
      embedNeg := fun v j => qNum * I.embedNeg v j,
      embedDen := I.embedDen * qDen,
      ellNum := ellNumI, ellDen := ellDen,
      kapNum := 2560, kapDen := 3,
      deltaNum := I.deltaNum, deltaDen := I.deltaDen }
  have hU_ta_ge : 2560 ≤ U_ta ∧ I.d.U ≤ U_ta ∧ I.embedDen * qDen ≤ U_ta ∧
      ellDen ≤ U_ta ∧ ellMax ≤ U_ta ∧ eMax_ta ≤ U_ta := by
    dsimp only [U_ta]; simp only [stMax_eq]
    refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _),
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _),
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right _ _)⟩
  have hePos_ta_eq : ePos_taL = ta.embedPosFlat := by
    apply List.ext_getElem (by simp [ePos_taL, TaRoundData.embedPosFlat, ta])
    intro idx hi1 _
    have hi : idx < I.d.n * I.k := by simpa [ePos_taL] using hi1
    have hv : idx / I.k < I.d.n := (Nat.div_lt_iff_lt_mul hI.k_pos).mpr hi
    have hj : idx % I.k < I.k := Nat.mod_lt idx hI.k_pos
    simp only [ePos_taL, stScaleWord, TaRoundData.embedPosFlat, ta, List.getElem_map,
      List.getElem_range, hv, hj, and_self, ↓reduceDIte]
    unfold RoundCoreData.embedPosFlat
    rw [stGetD_map_range hi]; simp only [hv, hj, and_self, ↓reduceDIte]
  have heNeg_ta_eq : eNeg_taL = ta.embedNegFlat := by
    apply List.ext_getElem (by simp [eNeg_taL, TaRoundData.embedNegFlat, ta])
    intro idx hi1 _
    have hi : idx < I.d.n * I.k := by simpa [eNeg_taL] using hi1
    have hv : idx / I.k < I.d.n := (Nat.div_lt_iff_lt_mul hI.k_pos).mpr hi
    have hj : idx % I.k < I.k := Nat.mod_lt idx hI.k_pos
    simp only [eNeg_taL, stScaleWord, TaRoundData.embedNegFlat, ta, List.getElem_map,
      List.getElem_range, hv, hj, and_self, ↓reduceDIte]
    unfold RoundCoreData.embedNegFlat
    rw [stGetD_map_range hi]; simp only [hv, hj, and_self, ↓reduceDIte]
  have hta_emb : ta.toEmbedding = roundScaledEmbed I := by
    funext v j
    unfold TaRoundData.toEmbedding roundScaledEmbed RoundCoreData.toEmbedding
    dsimp only [ta]; push_cast; ring
  have hta_ell_eq : ∀ v : Fin I.d.n, ta.ellReal v =
      ((Nat.sqrt (2 * yNumI v * D_y * (I.d.U * I.d.U)) + 1 : ℕ) : ℝ) / (ellDen : ℝ) := fun v => by
    unfold TaRoundData.ellReal; dsimp only [ta, ellNumI, factor]
    congr 4; ring
  have hta_valid : ta.Valid := by
    have hDy_p : 1 ≤ D_y := Nat.mul_pos hD_ell_p hDphi_pos
    have hta_eP_le : ∀ v j, ta.embedPos v j ≤ U_ta := fun v j => by
      have hvlt : v.val < I.d.n := v.isLt
      have hjlt : j.val < I.k := j.isLt
      have hidx : v.val * I.k + j.val < I.d.n * I.k := by
        calc v.val * I.k + j.val < v.val * I.k + I.k := by omega
          _ = (v.val + 1) * I.k := by ring
          _ ≤ I.d.n * I.k := Nat.mul_le_mul_right I.k hvlt
      have hg := (stEMaxFold_ge (I.d.n * I.k) ePos_taL eNeg_taL (v.val * I.k + j.val) hidx).1
      have hget : ePos_taL.getD (v.val * I.k + j.val) 0 = ta.embedPos v j := by
        rw [hePos_ta_eq]
        unfold TaRoundData.embedPosFlat
        have hdiv : (v.val * I.k + j.val) / I.k = v.val := by
          rw [Nat.mul_comm v.val I.k, Nat.mul_add_div hI.k_pos, Nat.div_eq_of_lt hjlt, add_zero]
        have hmod : (v.val * I.k + j.val) % I.k = j.val := by
          rw [Nat.mul_comm v.val I.k, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
        rw [stGetD_map_range hidx]; simp only [ta, hdiv, hmod, hvlt, hjlt, and_self, ↓reduceDIte]
      rw [hget] at hg; exact hg.trans hU_ta_ge.2.2.2.2.2
    have hta_eN_le : ∀ v j, ta.embedNeg v j ≤ U_ta := fun v j => by
      have hvlt : v.val < I.d.n := v.isLt
      have hjlt : j.val < I.k := j.isLt
      have hidx : v.val * I.k + j.val < I.d.n * I.k := by
        calc v.val * I.k + j.val < v.val * I.k + I.k := by omega
          _ = (v.val + 1) * I.k := by ring
          _ ≤ I.d.n * I.k := Nat.mul_le_mul_right I.k hvlt
      have hg := (stEMaxFold_ge (I.d.n * I.k) ePos_taL eNeg_taL (v.val * I.k + j.val) hidx).2
      have hget : eNeg_taL.getD (v.val * I.k + j.val) 0 = ta.embedNeg v j := by
        rw [heNeg_ta_eq]
        unfold TaRoundData.embedNegFlat
        have hdiv : (v.val * I.k + j.val) / I.k = v.val := by
          rw [Nat.mul_comm v.val I.k, Nat.mul_add_div hI.k_pos, Nat.div_eq_of_lt hjlt, add_zero]
        have hmod : (v.val * I.k + j.val) % I.k = j.val := by
          rw [Nat.mul_comm v.val I.k, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt]
        rw [stGetD_map_range hidx]; simp only [ta, hdiv, hmod, hvlt, hjlt, and_self, ↓reduceDIte]
      rw [hget] at hg; exact hg.trans hU_ta_ge.2.2.2.2.2
    have hta_ell_le : ∀ v : Fin I.d.n, ta.ellNum v ≤ U_ta := fun v => by
      have hg := stListMaxFold_ge I.d.n (List.ofFn ellNumI) v.val v.isLt
      rw [List.getD_eq_getElem _ _ (by simp [v.isLt]), List.getElem_ofFn] at hg
      exact hg.trans hU_ta_ge.2.2.2.2.1
    have hmeas : I.d.toMeasure hI.d_valid =
        unifProbMeasure I.d.n (by have := hI.d_valid.n_ge_two; omega) := by
      have h1 : ∀ (d' : DirectedCutData) (hd' : d'.Valid), d' = u.toInvDegCutData →
          d'.toMeasure hd' = unifProbMeasure d'.n (by have := hd'.n_ge_two; omega) := by
        intro d' hd' heq; subst heq; exact stInvDeg_measure_eq u hu
      exact h1 I.d hI.d_valid hId
    have hbi_I : (∀ e : Fin I.d.m, I.d.tail e ≠ I.d.head e) ∧
        (∀ e : Fin I.d.m, ∃ e', I.d.tail e' = I.d.head e ∧ I.d.head e' = I.d.tail e) ∧
        (∀ e₁ e₂ : Fin I.d.m, I.d.tail e₁ = I.d.tail e₂ → I.d.head e₁ = I.d.head e₂ → e₁ = e₂) := by
      have h1 : ∀ (d' : DirectedCutData), d' = u.toInvDegCutData →
          (∀ e : Fin d'.m, d'.tail e ≠ d'.head e) ∧
          (∀ e : Fin d'.m, ∃ e', d'.tail e' = d'.head e ∧ d'.head e' = d'.tail e) ∧
          (∀ e₁ e₂ : Fin d'.m, d'.tail e₁ = d'.tail e₂ → d'.head e₁ = d'.head e₂ → e₁ = e₂) := by
        intro d' heq; subst heq; exact ⟨hbi_noloop, hbi_sym, hbi_inj⟩
      exact h1 I.d hId
    have hdelN_le : I.deltaNum ≤ I.d.U := by
      rw [hdelN, hId]; exact (UnifiedVertexCutData.toInvDegCutData_valid hu).delta_le
    have hdelD_le : I.deltaDen ≤ I.d.U := by rw [hdelD, hId]
    have hkap_eq : I.kappaReal = ta.kappaReal := by
      unfold RoundCoreData.kappaReal TaRoundData.kappaReal; rw [hkapN, hkapD]
    refine
      { n_ge_two := hI.d_valid.n_ge_two, k_pos := hI.k_pos,
        U_pos := by change 0 < U_ta; omega,
        embedDen_pos := Nat.mul_pos hI.embedDen_pos (by omega),
        embedDen_le := hU_ta_ge.2.2.1,
        ellDen_pos := Nat.mul_pos hI.d_valid.U_pos hDy_p, ellDen_le := hU_ta_ge.2.2.2.1,
        kapDen_pos := by change 0 < 3; omega, kapDen_le_kapNum := by change 3 ≤ 2560; omega,
        kapNum_le := hU_ta_ge.1, kapDen_le := by change 3 ≤ U_ta; omega,
        deltaNum_pos := hI.deltaNum_pos, deltaDen_pos := hI.deltaDen_pos,
        deltaNum_le := hdelN_le.trans hU_ta_ge.2.1, deltaDen_le := hdelD_le.trans hU_ta_ge.2.1,
        embedPos_le := hta_eP_le, embedNeg_le := hta_eN_le, ellNum_le := hta_ell_le,
        no_loops := hbi_I.1, sym_arcs := hbi_I.2.1, arc_inj := hbi_I.2.2,
        embed_centred := by rw [hta_emb, ← hmeas]; exact hns.2.2.2.2.2.2.2.2.1,
        embed_norm_lo := by rw [hta_emb, ← hmeas]; exact hns.2.2.2.2.2.2.2.2.2.1,
        embed_norm_hi := by
          rw [hta_emb, ← hmeas]
          exact hns.2.2.2.2.2.2.2.2.2.2.1.trans (by norm_num),
        embed_kappa := fun v => by
          rw [hta_emb, ← hkap_eq]; exact hns.2.2.2.2.2.2.2.2.2.2.2.1 v,
        ell_lip := fun e => by
          rw [hta_emb, hta_ell_eq (I.d.tail e), hta_ell_eq (I.d.head e)]
          exact hvl.1 e }
  have hflat : stBuildTaFlatFn (built.1, out) = ta.toFlat := by
    unfold stBuildTaFlatFn TaRoundData.toFlat
    dsimp only [ta]
    rw [hellL_eq]
    have h1 : (stBuildEllFn (built.1, out)).2.1 =
        List.ofFn (fun e : Fin I.d.m => (I.d.tail e).val) := rfl
    have h2 : (stBuildEllFn (built.1, out)).2.2.1 =
        List.ofFn (fun e : Fin I.d.m => (I.d.head e).val) := rfl
    have h3 : (stBuildEllFn (built.1, out)).2.2.2.1 = I.embedPosFlat := rfl
    have h4 : (stBuildEllFn (built.1, out)).2.2.2.2.1 = I.embedNegFlat := rfl
    rw [h1, h2, h3, h4, ← hePos_ta_eq, ← heNeg_ta_eq]
    rfl
  have hU_ta_le : U_ta ≤ 2560 + I.d.U + cn.M_cap * cn.qDenCap + I.d.U * cn.dYCap +
      cn.qNumCap * cn.M_cap + cn.ellMaxCap := by
    have h1 : I.embedDen * qDen ≤ cn.M_cap * cn.qDenCap := Nat.mul_le_mul hD_le hqDen_le
    have h2 : ellDen ≤ I.d.U * cn.dYCap := Nat.mul_le_mul_left I.d.U hdY_le
    have h3 : ellMax ≤ cn.ellMaxCap := stListMaxFold_le I.d.n (List.ofFn ellNumI) cn.ellMaxCap
      fun i hi => by
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
        exact hellNumI_le ⟨i, hi⟩
    have h4 : eMax_ta ≤ cn.qNumCap * cn.M_cap := stEMaxFold_le (I.d.n * I.k) ePos_taL eNeg_taL
      (cn.qNumCap * cn.M_cap) fun idx hidx => by
        rw [hePos_ta_eq, heNeg_ta_eq]
        have hv : idx / I.k < I.d.n := (Nat.div_lt_iff_lt_mul hI.k_pos).mpr hidx
        have hj : idx % I.k < I.k := Nat.mod_lt idx hI.k_pos
        have hsup1 : max (I.embedPos ⟨idx / I.k, hv⟩ ⟨idx % I.k, hj⟩)
            (I.embedNeg ⟨idx / I.k, hv⟩ ⟨idx % I.k, hj⟩) ≤ I.embedMax := by
          have ha : max (I.embedPos ⟨idx / I.k, hv⟩ ⟨idx % I.k, hj⟩)
              (I.embedNeg ⟨idx / I.k, hv⟩ ⟨idx % I.k, hj⟩) ≤
              Finset.univ.sup (fun j' : Fin I.k =>
                max (I.embedPos ⟨idx / I.k, hv⟩ j') (I.embedNeg ⟨idx / I.k, hv⟩ j')) :=
            Finset.le_sup (f := fun j' : Fin I.k =>
              max (I.embedPos ⟨idx / I.k, hv⟩ j') (I.embedNeg ⟨idx / I.k, hv⟩ j'))
              (Finset.mem_univ (⟨idx % I.k, hj⟩ : Fin I.k))
          have hb : Finset.univ.sup (fun j' : Fin I.k =>
                max (I.embedPos ⟨idx / I.k, hv⟩ j') (I.embedNeg ⟨idx / I.k, hv⟩ j')) ≤
              I.embedMax :=
            Finset.le_sup (f := fun v' : Fin I.d.n =>
              Finset.univ.sup fun j' : Fin I.k => max (I.embedPos v' j') (I.embedNeg v' j'))
              (Finset.mem_univ (⟨idx / I.k, hv⟩ : Fin I.d.n))
          exact ha.trans hb
        have h1' : I.embedPos ⟨idx / I.k, hv⟩ ⟨idx % I.k, hj⟩ ≤ cn.M_cap :=
          (le_max_left _ _).trans (hsup1.trans hE_le)
        have h2' : I.embedNeg ⟨idx / I.k, hv⟩ ⟨idx % I.k, hj⟩ ≤ cn.M_cap :=
          (le_max_right _ _).trans (hsup1.trans hE_le)
        unfold TaRoundData.embedPosFlat TaRoundData.embedNegFlat
        rw [stGetD_map_range hidx, stGetD_map_range hidx]
        simp only [ta, hv, hj, and_self, ↓reduceDIte]
        exact ⟨Nat.mul_le_mul hqNum_le h1', Nat.mul_le_mul hqNum_le h2'⟩
    dsimp only [U_ta]; simp only [stMax_eq]; omega
  have hR_ge : u.R ≤ ta.R := by
    have hU_le_Ud : u.U ≤ I.d.U := by
      rw [hId]; change u.U ≤ u.n * u.K
      have h1 : u.U ≤ u.K := by unfold UnifiedVertexCutData.K; omega
      exact h1.trans (Nat.le_mul_of_pos_left _ (by have := hu.n_ge_two; omega))
    have hn : I.d.n = u.n := by rw [hId]; rfl
    have hm : I.d.m = u.m := by rw [hId]; rfl
    unfold UnifiedVertexCutData.R TaRoundData.R; dsimp only [ta]; omega
  have hR_le : ta.R ≤ cn.U_ta_cap := by
    rw [stCapNums_Uta P (u.n, u.m, u.U)]
    have hK_eq : (if 3 ≤ u.U then u.U else 3) = u.K := by
      unfold UnifiedVertexCutData.K; split_ifs <;> omega
    have hUd : u.n * (if 3 ≤ u.U then u.U else 3) = I.d.U := by rw [hK_eq, hId]; rfl
    have hn : I.d.n = u.n := by rw [hId]; rfl
    have hm : I.d.m = u.m := by rw [hId]; rfl
    have hk_le' : I.k ≤ cn.k_cap := hk_le
    dsimp only; rw [hUd]
    change 128 + 2 * (2 + I.d.n + I.d.m + I.k + U_ta) ≤
      128 + 2 * (2 + u.n + u.m + cn.k_cap + 2560 + I.d.U +
        cn.M_cap * cn.qDenCap + I.d.U * cn.dYCap + cn.qNumCap * cn.M_cap + cn.ellMaxCap)
    omega
  have hdel_eq : ta.deltaReal = u.δEff := by
    unfold TaRoundData.deltaReal UnifiedVertexCutData.δEff
    dsimp only [ta]; rw [hdelN, hdelD]
    change ((u.delta * u.n : ℕ) : ℝ) / ((u.n * u.K : ℕ) : ℝ) = (u.delta : ℝ) / (u.K : ℝ)
    push_cast
    have hn_ne : (u.n : ℝ) ≠ 0 := by exact_mod_cast (by have := hu.n_ge_two; omega : u.n ≠ 0)
    field_simp [hn_ne]
  have hsum_inv : (∑ v : Fin I.d.n, (I.d.U : ℝ) / (I.d.cVNum v : ℝ)) ≤ (u.m : ℝ) + (u.n : ℝ) := by
    have hgen : ∀ (d' : DirectedCutData) (heq : d' = u.toInvDegCutData),
        (∑ v : Fin d'.n, (d'.U : ℝ) / (d'.cVNum v : ℝ)) ≤ (u.m : ℝ) + (u.n : ℝ) := by
      intro d' heq; subst heq
      have hterm : ∀ v : Fin u.n, (u.toInvDegCutData.U : ℝ) / (u.toInvDegCutData.cVNum v : ℝ) ≤
          (u.degOut v : ℝ) + 1 := fun v => by
        have hge := UnifiedVertexCutData.toInvDegCutData_cV_ge_exact hu v
        have hK_ne : (u.K : ℝ) ≠ 0 := by exact_mod_cast (by have := u.K_ge_three; omega : u.K ≠ 0)
        have hcv_eq : (u.toInvDegCutData.U : ℝ) / (u.toInvDegCutData.cVNum v : ℝ) =
            (u.n : ℝ) / (((u.n + u.degOut v) / (u.degOut v + 1) : ℕ) : ℝ) := by
          change ((u.n * u.K : ℕ) : ℝ) /
            ((u.K * ((u.n + u.degOut v) / (u.degOut v + 1)) : ℕ) : ℝ) = _
          push_cast; field_simp [hK_ne]
        rw [hcv_eq]
        have hinv := one_div_le_one_div_of_le
          (by positivity : (0 : ℝ) < 1 / ((u.degOut v : ℝ) + 1)) hge
        simpa only [one_div_div, div_one] using hinv
      have hdeg_sum : ∑ v : Fin u.n, (u.degOut v : ℝ) = (u.m : ℝ) := by
        have hnat : ∑ v : Fin u.n, u.degOut v = u.m := by
          unfold UnifiedVertexCutData.degOut
          have := Finset.card_eq_sum_card_fiberwise
            (f := u.tail) (s := (Finset.univ : Finset (Fin u.m)))
            (t := (Finset.univ : Finset (Fin u.n))) (fun _ _ => Finset.mem_univ _)
          simpa using this.symm
        exact_mod_cast hnat
      calc ∑ v : Fin u.n, (u.toInvDegCutData.U : ℝ) / (u.toInvDegCutData.cVNum v : ℝ)
          ≤ ∑ v : Fin u.n, ((u.degOut v : ℝ) + 1) := Finset.sum_le_sum fun v _ => hterm v
        _ = (∑ v : Fin u.n, (u.degOut v : ℝ)) + (u.n : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
        _ = (u.m : ℝ) + (u.n : ℝ) := by rw [hdeg_sum]
    exact hgen I.d hId
  have herr_le : (I.d.n : ℝ) / (ellDen : ℝ) ≤ u.δEff := by
    have hDy_p : 1 ≤ D_y := Nat.mul_pos hD_ell_p hDphi_pos
    have hn_eq : I.d.n = u.n := by rw [hId]; rfl
    have hU_eq : I.d.U = u.n * u.K := by rw [hId]; rfl
    unfold UnifiedVertexCutData.δEff
    rw [hn_eq]
    have hden_ge : (u.n : ℝ) * (u.K : ℝ) ≤ (ellDen : ℝ) := by
      dsimp only [ellDen]; rw [hU_eq]
      have : u.n * u.K ≤ u.n * u.K * D_y := Nat.le_mul_of_pos_right _ hDy_p
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < (u.n : ℝ) := by exact_mod_cast (by have := hu.n_ge_two; omega : 0 < u.n)
    have hK_pos : (0 : ℝ) < (u.K : ℝ) := by
      exact_mod_cast (by have := u.K_ge_three; omega : 0 < u.K)
    have h1 : (u.n : ℝ) / (ellDen : ℝ) ≤ (u.n : ℝ) / ((u.n : ℝ) * (u.K : ℝ)) :=
      div_le_div_of_nonneg_left (le_of_lt hn_pos) (mul_pos hn_pos hK_pos) hden_ge
    have h2 : (u.n : ℝ) / ((u.n : ℝ) * (u.K : ℝ)) = 1 / (u.K : ℝ) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hK_pos]
    have h3 : 1 / (u.K : ℝ) ≤ (u.delta : ℝ) / (u.K : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hu.delta_pos) (le_of_lt hK_pos)
    linarith
  have hsum_ell : (∑ v : Fin ta.n, ta.ellReal v) ≤
      Real.sqrt (2 * (2 * embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid)
        (roundScaledEmbed I) + u.δEff)) *
        Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) + u.δEff := by
    have hsum_eq : ∑ v : Fin ta.n, ta.ellReal v =
        ∑ v : Fin I.d.n,
          ((Nat.sqrt (2 * yNumI v * D_y * (I.d.U * I.d.U)) + 1 : ℕ) : ℝ) / (ellDen : ℝ) :=
      Finset.sum_congr rfl fun v _ => hta_ell_eq v
    rw [hsum_eq]
    have hvl2 := hvl.2
    have hdelR_eq : (I.deltaNum : ℝ) / (I.deltaDen : ℝ) = u.δEff := hdel_eq
    rw [hdelR_eq] at hvl2
    have hsqrt_m : Real.sqrt (∑ v : Fin I.d.n, (I.d.U : ℝ) / (I.d.cVNum v : ℝ)) ≤
        Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) := Real.sqrt_le_sqrt hsum_inv
    have hmul := mul_le_mul_of_nonneg_left hsqrt_m
      (Real.sqrt_nonneg (2 * (2 * embedCost I.d.toDigraph (I.d.toCapacities hI.d_valid)
        (roundScaledEmbed I) + u.δEff)))
    linarith
  have hn_eq : ta.n = u.n := by dsimp only [ta]; rw [hId]; rfl
  have hm_eq : ta.m = u.m := by dsimp only [ta]; rw [hId]; rfl
  have hth_eq : ∀ e : Fin ta.m, (ta.tail e).val = (u.tail (e.cast hm_eq)).val ∧
      (ta.head e).val = (u.head (e.cast hm_eq)).val := by
    have hgen : ∀ (d' : DirectedCutData) (heq : d' = u.toInvDegCutData) (e : Fin d'.m),
        (d'.tail e).val = (u.tail (e.cast (by rw [heq]; rfl))).val ∧
        (d'.head e).val = (u.head (e.cast (by rw [heq]; rfl))).val := by
      intro d' heq e; subst heq; exact ⟨rfl, rfl⟩
    exact fun e => hgen I.d hId e
  exact ⟨ta, hta_valid, hn_eq, hm_eq, rfl, hth_eq, hflat, rfl, hdel_eq, hR_ge, hR_le, hsum_ell⟩

/-! ### Stage 4.3: Three-Stage Risk, Full Cost Bound, and `tSpectralTaCut` -/

theorem stSliceBits_length (off len : ℕ) (xs : List ℕ) :
    (dcSliceBits off len xs).length = len := by
  simp [dcSliceBits]

theorem stSliceBits_of_bools (off len : ℕ) (bs : List Bool) (h : off + len ≤ bs.length) :
    dcSliceBits off len (bs.map fun b => if b then 1 else 0) =
      ((bs.drop off).take len).map fun b => if b then 1 else 0 := by
  apply List.ext_getElem (by simp [dcSliceBits]; omega)
  intro i hi1 _
  have hi : i < len := by simpa [dcSliceBits] using hi1
  have hlt : off + i < bs.length := by omega
  simp only [dcSliceBits, List.getElem_map, List.getElem_range, List.getElem_take,
    List.getElem_drop]
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
  cases bs[off + i] <;> rfl

private lemma stLog2_le_clog (n : ℕ) : n.log2 ≤ Nat.clog 2 n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Nat.log2_eq_log_two]
    have h1 : n < 2 ^ (Nat.clog 2 n + 1) := by
      have h2 := Nat.le_pow_clog (by decide : 1 < 2) n
      rw [pow_succ]; have : 0 < 2 ^ Nat.clog 2 n := by positivity
      omega
    have hlt := Nat.log_lt_of_lt_pow hn h1
    omega

theorem stTapeFraction_real_eq (N : ℕ) (bad : List Bool → Prop)
    [DecidablePred fun bits : Fin N → Fin 2 => bad ((List.ofFn bits).map finTwoEquiv)] :
    (tapeFraction N bad : ℝ) =
      ((Finset.univ.filter fun f : Fin N → Fin 2 =>
        bad ((List.ofFn f).map finTwoEquiv)).card : ℝ) / (2 : ℝ) ^ N := by
  unfold tapeFraction
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  congr 3; ext bits; simp

theorem stTwoStage_tapeFraction_le (L1 L2 N : ℕ) (hN : L1 + L2 ≤ N)
    (bad1 : List Bool → Prop) (bad2 : List Bool → List Bool → Prop)
    {p1 p2 : ℝ} (hp2_nn : 0 ≤ p2) (hp1 : (tapeFraction L1 bad1 : ℝ) ≤ p1)
    (hp2 : ∀ bs1 : List Bool, bs1.length = L1 → ¬ bad1 bs1 →
      (tapeFraction L2 (bad2 bs1) : ℝ) ≤ p2) :
    (tapeFraction N (fun bs => bad1 (bs.take L1) ∨ bad2 (bs.take L1) ((bs.drop L1).take L2)) : ℝ) ≤
      p1 + p2 := by
  classical
  let bits : ∀ {k : ℕ}, (Fin k → Fin 2) → List Bool :=
    fun f => (List.ofFn f).map finTwoEquiv
  let R := N - (L1 + L2)
  let e : (Fin N → Fin 2) ≃ (Fin L1 → Fin 2) × (Fin L2 → Fin 2) × (Fin R → Fin 2) :=
    { toFun := fun f =>
        (fun i => f ⟨i.val, by omega⟩,
         fun j => f ⟨L1 + j.val, by omega⟩,
         fun k => f ⟨L1 + L2 + k.val, by omega⟩)
      invFun := fun g i =>
        if h1 : i.val < L1 then g.1 ⟨i.val, h1⟩
        else if h2 : i.val < L1 + L2 then g.2.1 ⟨i.val - L1, by omega⟩
        else g.2.2 ⟨i.val - (L1 + L2), by omega⟩
      left_inv := fun f => by
        funext i
        by_cases h1 : i.val < L1
        · simp [h1]
        · by_cases h2 : i.val < L1 + L2
          · simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨g1, g2, g3⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext i; simp [i.isLt]
        · funext j
          have h1 : ¬ L1 + j.val < L1 := by omega
          have h2 : L1 + j.val < L1 + L2 := by omega
          simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp only; omega
        · funext k
          have h1 : ¬ L1 + L2 + k.val < L1 := by omega
          have h2 : ¬ L1 + L2 + k.val < L1 + L2 := by omega
          simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
  have htake : ∀ f : Fin N → Fin 2, (bits f).take L1 = bits (e f).1 := by
    intro f
    apply List.ext_getElem (by simp [bits]; omega)
    intro i _ _
    simp [bits, e]
  have hdrop : ∀ f : Fin N → Fin 2, ((bits f).drop L1).take L2 = bits (e f).2.1 := by
    intro f
    apply List.ext_getElem (by simp [bits]; omega)
    intro i _ _
    simp [bits, e]
  have hcard_eq :
      (Finset.univ.filter fun f : Fin N → Fin 2 =>
        bad1 ((bits f).take L1) ∨ bad2 ((bits f).take L1) (((bits f).drop L1).take L2)).card =
      ((Finset.univ : Finset (Fin L1 → Fin 2)).sum fun g1 =>
        (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card) * 2 ^ R := by
    let S := Finset.univ.filter fun p : (Fin L1 → Fin 2) × (Fin L2 → Fin 2) × (Fin R → Fin 2) =>
      bad1 (bits p.1) ∨ bad2 (bits p.1) (bits p.2.1)
    have hbij : (Finset.univ.filter fun f : Fin N → Fin 2 =>
        bad1 ((bits f).take L1) ∨ bad2 ((bits f).take L1) (((bits f).drop L1).take L2)).card =
        S.card := by
      refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hf ⊢
        rwa [htake f, hdrop f] at hf
      · intro f1 _ f2 _ heq; exact e.injective heq
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢
        rw [htake (e.symm p), hdrop (e.symm p), e.apply_symm_apply p]
        exact hp
    rw [hbij]
    have hS : S.card = ∑ g1 : Fin L1 → Fin 2, ∑ g2 : Fin L2 → Fin 2, ∑ _g3 : Fin R → Fin 2,
        if bad1 (bits g1) ∨ bad2 (bits g1) (bits g2) then (1 : ℕ) else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    rw [hS]
    have hinner : ∀ g1 : Fin L1 → Fin 2,
        ∑ g2 : Fin L2 → Fin 2, ∑ _g3 : Fin R → Fin 2,
          (if bad1 (bits g1) ∨ bad2 (bits g1) (bits g2) then (1 : ℕ) else 0) =
        (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card * 2 ^ R := by
      intro g1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum, ← Finset.card_filter]
      exact Nat.mul_comm _ _
    simp_rw [hinner, ← Finset.sum_mul]
  have h2L1 : (0 : ℝ) < (2 : ℝ) ^ L1 := by positivity
  have h2L2 : (0 : ℝ) < (2 : ℝ) ^ L2 := by positivity
  have h2R : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ L1 * (2 : ℝ) ^ L2 * (2 : ℝ) ^ R := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hterm : ∀ g1 : Fin L1 → Fin 2,
      ((Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card : ℝ) ≤
        (if bad1 (bits g1) then (2 : ℝ) ^ L2 else 0) + p2 * (2 : ℝ) ^ L2 := by
    intro g1
    by_cases h1 : bad1 (bits g1)
    · rw [if_pos h1]
      have hc : (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card ≤ 2 ^ L2 := by
        calc _ ≤ (Finset.univ : Finset (Fin L2 → Fin 2)).card := Finset.card_le_univ _
          _ = 2 ^ L2 := by simp [Fintype.card_fin]
      have hcR : ((Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card : ℝ) ≤ (2 : ℝ) ^ L2 := by
        exact_mod_cast hc
      have hp2m : 0 ≤ p2 * (2 : ℝ) ^ L2 := mul_nonneg hp2_nn (le_of_lt h2L2)
      linarith
    · rw [if_neg h1, zero_add]
      have hp2' := hp2 (bits g1) (by simp [bits]) h1
      rw [stTapeFraction_real_eq] at hp2'
      have hsub : (Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card =
          (Finset.univ.filter fun g2 : Fin L2 → Fin 2 => bad2 (bits g1) (bits g2)).card := by
        congr 1; ext g2; simp [h1]
      rw [hsub]
      exact (div_le_iff₀ h2L2).mp hp2'
  rw [stTapeFraction_real_eq]
  change ((Finset.univ.filter fun f : Fin N → Fin 2 =>
      bad1 ((bits f).take L1) ∨ bad2 ((bits f).take L1) (((bits f).drop L1).take L2)).card : ℝ) /
    (2 : ℝ) ^ N ≤ _
  rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h2N]
  rw [mul_div_mul_right _ _ (ne_of_gt h2R), div_le_iff₀ (mul_pos h2L1 h2L2)]
  rw [Nat.cast_sum]
  calc ∑ g1 : Fin L1 → Fin 2,
        ((Finset.univ.filter fun g2 : Fin L2 → Fin 2 =>
          bad1 (bits g1) ∨ bad2 (bits g1) (bits g2)).card : ℝ)
      ≤ ∑ g1 : Fin L1 → Fin 2,
          ((if bad1 (bits g1) then (2 : ℝ) ^ L2 else 0) + p2 * (2 : ℝ) ^ L2) :=
        Finset.sum_le_sum fun g1 _ => hterm g1
    _ = ((Finset.univ.filter fun g1 : Fin L1 → Fin 2 => bad1 (bits g1)).card : ℝ) * (2 : ℝ) ^ L2 +
          p2 * ((2 : ℝ) ^ L1 * (2 : ℝ) ^ L2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        congr 1
        · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        · rw [Fintype.card_fin]; ring
    _ ≤ p1 * ((2 : ℝ) ^ L1 * (2 : ℝ) ^ L2) + p2 * ((2 : ℝ) ^ L1 * (2 : ℝ) ^ L2) := by
        rw [stTapeFraction_real_eq] at hp1
        have h1 : ((Finset.univ.filter fun g1 : Fin L1 → Fin 2 => bad1 (bits g1)).card : ℝ) ≤
            p1 * (2 : ℝ) ^ L1 := (div_le_iff₀ h2L1).mp hp1
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt h2L2)
        linarith
    _ = (p1 + p2) * ((2 : ℝ) ^ L1 * (2 : ℝ) ^ L2) := by ring

theorem stThreeStage_tapeFraction_le (L1 L2 L3 N : ℕ) (hN : L1 + L2 + L3 ≤ N)
    (bad1 : List Bool → Prop)
    (bad2 : List Bool → List Bool → Prop)
    (bad3 : List Bool → List Bool → List Bool → Prop)
    {p1 p2 p3 : ℝ} (hp2_nn : 0 ≤ p2) (hp3_nn : 0 ≤ p3)
    (hp1 : (tapeFraction L1 bad1 : ℝ) ≤ p1)
    (hp2 : ∀ bs1 : List Bool, bs1.length = L1 → ¬ bad1 bs1 →
      (tapeFraction L2 (bad2 bs1) : ℝ) ≤ p2)
    (hp3 : ∀ bs1 bs2 : List Bool, bs1.length = L1 → bs2.length = L2 →
      ¬ bad1 bs1 → ¬ bad2 bs1 bs2 → (tapeFraction L3 (bad3 bs1 bs2) : ℝ) ≤ p3) :
    (tapeFraction N (fun bs =>
      bad1 (bs.take L1) ∨
      bad2 (bs.take L1) ((bs.drop L1).take L2) ∨
      bad3 (bs.take L1) ((bs.drop L1).take L2) ((bs.drop (L1 + L2)).take L3)) : ℝ) ≤
      p1 + p2 + p3 := by
  let bad12 : List Bool → Prop := fun bs12 =>
    bad1 (bs12.take L1) ∨ bad2 (bs12.take L1) ((bs12.drop L1).take L2)
  have h12 : (tapeFraction (L1 + L2) bad12 : ℝ) ≤ p1 + p2 :=
    stTwoStage_tapeFraction_le L1 L2 (L1 + L2) le_rfl bad1 bad2 hp2_nn hp1 hp2
  have h123 : (tapeFraction N (fun bs =>
      bad12 (bs.take (L1 + L2)) ∨
      bad3 ((bs.take (L1 + L2)).take L1) (((bs.take (L1 + L2)).drop L1).take L2)
        ((bs.drop (L1 + L2)).take L3)) : ℝ) ≤ (p1 + p2) + p3 := by
    refine stTwoStage_tapeFraction_le (L1 + L2) L3 N hN bad12
      (fun bs12 bs3 => bad3 (bs12.take L1) ((bs12.drop L1).take L2) bs3)
      hp3_nn h12 ?_
    intro bs12 hlen hnot
    have hnot1 : ¬ bad1 (bs12.take L1) := fun h => hnot (Or.inl h)
    have hnot2 : ¬ bad2 (bs12.take L1) ((bs12.drop L1).take L2) := fun h => hnot (Or.inr h)
    exact hp3 (bs12.take L1) ((bs12.drop L1).take L2)
      (by simp [hlen]) (by simp [hlen]) hnot1 hnot2
  have heq : (fun bs : List Bool =>
      bad1 (bs.take L1) ∨
      bad2 (bs.take L1) ((bs.drop L1).take L2) ∨
      bad3 (bs.take L1) ((bs.drop L1).take L2) ((bs.drop (L1 + L2)).take L3)) =
      (fun bs : List Bool =>
        bad12 (bs.take (L1 + L2)) ∨
        bad3 ((bs.take (L1 + L2)).take L1) (((bs.take (L1 + L2)).drop L1).take L2)
          ((bs.drop (L1 + L2)).take L3)) := by
    funext bs
    have ht1 : (bs.take (L1 + L2)).take L1 = bs.take L1 := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have ht2 : ((bs.take (L1 + L2)).drop L1).take L2 = (bs.drop L1).take L2 := by
      rw [List.drop_take, show L1 + L2 - L1 = L2 by omega, List.take_take, Nat.min_self]
    dsimp only [bad12]
    rw [ht1, ht2]
    exact propext or_assoc.symm
  rw [heq]; exact h123

private theorem stCode_encode_listNat (l : List ℕ) :
    Formalgo.Code.encode (Value := ℕ) l = l.length :: l := by
  change l.length :: l.flatMap (fun a : ℕ => [a]) = l.length :: l
  congr 1; induction l with | nil => rfl | cons a t ih => simp [ih]

theorem stUnified_encode_eq (u : UnifiedVertexCutData) :
    Formalgo.Code.encode (Value := ℕ) u.sections =
      [2, 1, 4, u.n, u.m, u.U, u.delta, u.m] ++
        (List.ofFn fun e : Fin u.m => [2, (u.tail e).val, (u.head e).val]).flatten := by
  have hflat : ∀ (rows : List (List ℕ)),
      Formalgo.Code.encode (Value := ℕ) rows =
        rows.length :: (rows.map fun r => r.length :: r).flatten := by
    intro rows
    change rows.length :: rows.flatMap (Formalgo.Code.encode (Value := ℕ)) = _
    congr 1
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]
      rw [stCode_encode_listNat]
  change (u.sections).length :: (u.sections).flatMap (Formalgo.Code.encode (Value := ℕ)) = _
  unfold UnifiedVertexCutData.sections
  simp only [List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rw [hflat [[u.n, u.m, u.U, u.delta]],
    hflat (List.ofFn fun e : Fin u.m => [(u.tail e).val, (u.head e).val])]
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.length_ofFn, List.map_ofFn, Function.comp_def,
    List.cons_append, List.nil_append]

theorem stUnified_encode_len_eq (u : UnifiedVertexCutData) :
    (Formalgo.Code.encode (Value := ℕ) u.sections).length = 8 + 3 * u.m := by
  rw [stUnified_encode_eq, List.length_append]
  have h1 : ([2, 1, 4, u.n, u.m, u.U, u.delta, u.m] : List ℕ).length = 8 := rfl
  have h2 : ((List.ofFn fun e : Fin u.m => [2, (u.tail e).val, (u.head e).val]).flatten).length =
      3 * u.m := by
    have haux : ∀ (k : ℕ) (f : Fin k → List ℕ), (∀ i, (f i).length = 3) →
        ((List.ofFn f).flatten).length = 3 * k := by
      intro k; induction k with
      | zero => intro _ _; simp
      | succ k ih =>
        intro f hf
        rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf 0,
          ih (fun i => f i.succ) (fun i => hf i.succ)]
        ring
    exact haux u.m _ (fun _ => rfl)
  rw [h1, h2]

theorem stUnified_encode_metric_le (x : UnifiedVertexCutInput) :
    inputMetric (PublicInput.encode x) ≤ 20 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
  set u := x.1
  have h := x.2
  have hfold : ∀ (l : List ℕ) (init B : ℕ), init ≤ B → (∀ w ∈ l, w ≤ B) →
      List.foldr max init l ≤ B := by
    intro l init B hinit hmem
    induction l with
    | nil => exact hinit
    | cons a t ih =>
      simp only [List.foldr_cons]
      exact max_le (hmem a (by simp)) (ih fun w hw => hmem w (by simp [hw]))
  have hB : 8 + 3 * u.m ≤ 9 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
    have hsz : u.m ≤ PublicInput.size x := by change u.m ≤ u.n + u.m + 1; omega
    have hsq : PublicInput.R x + PublicInput.size x + 2 ≤
        (PublicInput.R x + PublicInput.size x + 2) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    omega
  have hmem : ∀ w ∈ Formalgo.Code.encode (Value := ℕ) u.sections,
      w ≤ 9 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
    intro w hw
    rw [stUnified_encode_eq] at hw
    have hR : 4 ≤ PublicInput.R x := by change 4 ≤ 2 * (2 + u.n + u.m + u.U); omega
    have hsq : PublicInput.R x + PublicInput.size x + 2 ≤
        (PublicInput.R x + PublicInput.size x + 2) ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    have hnR : u.n ≤ PublicInput.R x := by change u.n ≤ 2 * (2 + u.n + u.m + u.U); omega
    have hmR : u.m ≤ PublicInput.R x := by change u.m ≤ 2 * (2 + u.n + u.m + u.U); omega
    have hUR : u.U ≤ PublicInput.R x := by change u.U ≤ 2 * (2 + u.n + u.m + u.U); omega
    have hdR : u.delta ≤ PublicInput.R x := h.delta_le.trans hUR
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatten,
      List.mem_ofFn] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, ⟨e, rfl⟩, he⟩
    all_goals try omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · omega
    · have := (u.tail e).isLt; omega
    · have := (u.head e).isLt; omega
  have h1 :
      inputMetric (PublicInput.encode x) ≤ 9 * (PublicInput.R x + PublicInput.size x + 2) ^ 2 := by
    unfold inputMetric
    exact hfold (Formalgo.Code.encode (Value := ℕ) u.sections)
      (Formalgo.Code.encode (Value := ℕ) u.sections).length _
      (by rw [stUnified_encode_len_eq]; exact hB) hmem
  omega

private theorem stExtractRegion_cost (s : StPreState) :
    stExtractRegion.plan.cost s ≤ 10 * (s.2.1.1.1 * s.1.2.2.1) + 20 := by
  dsimp only [stExtractRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  change ((((1 + (3 * (s.2.1.1.1 * s.1.2.2.1) + 4)) + 1) +
    (3 * (s.2.1.1.1 * s.1.2.2.1) + 4)) + 1) +
    (4 * (s.2.1.1.1 * s.1.2.2.1) + 3) + 1 ≤ _
  omega

private theorem stCentNormRegion_cost (u : StExtOut) :
    stCentNormRegion.plan.cost u ≤ 10 * u.1.1 + 6 * (u.2.2.1.1.1 * u.1.1) + 35 := by
  dsimp only [stCentNormRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]
  set k := u.1.1; set n := u.2.2.1.1.1
  have h1 : stCentLoopReg.plan.cost
      ((n * k, 0, 0, k, n * u.1.2.2 + 2),
        (u.2.1.1, u.2.1.2, (List.range k).map (stZeroWord k), (List.range k).map (stZeroWord k))) ≤
      3 * (n * k) + 1 := by
    change Countdown.charge stCentFlag stCentStep (fun _ => 1) (n * k) _ ≤ _
    exact stCountdown_charge_le_const_one stCentFlag stCentStep (n * k) _ (fun _ => rfl)
  have h2 : stNormLoopReg.plan.cost
      ((n * k, 0, 0, k), (0, 0, 0, n * k * u.1.2.2 * u.1.2.2 + 2),
        ((Countdown.output stCentRem stCentFlag stCentStep
            ((n * k, 0, 0, k, n * u.1.2.2 + 2),
              (u.2.1.1, u.2.1.2, (List.range k).map (stZeroWord k),
                (List.range k).map (stZeroWord k)))).2.1,
         (Countdown.output stCentRem stCentFlag stCentStep
            ((n * k, 0, 0, k, n * u.1.2.2 + 2),
              (u.2.1.1, u.2.1.2, (List.range k).map (stZeroWord k),
                (List.range k).map (stZeroWord k)))).2.2.1)) ≤
      3 * (n * k) + 1 := by
    change Countdown.charge stNormFlag stNormStep (fun _ => 1) (n * k) _ ≤ _
    exact stCountdown_charge_le_const_one stNormFlag stNormStep (n * k) _ (fun _ => rfl)
  change (((((((((1 + (3 * k + 4)) + 1) + (3 * k + 4)) + 1) +
      stCentLoopReg.plan.cost _) + 1) + (4 * k + 3)) + 1) +
      stNormLoopReg.plan.cost _) + 1 ≤ _
  omega

/-- Near-infimum selector for universal `β > 0`: for any nonempty set of positive reals,
picks a single `bStar ∈ S` within a `101 / 100` factor of `max b 1` for EVERY `b ∈ S`. -/
private theorem stNearInf (S : Set ℝ) (hne : S.Nonempty) (hpos : ∀ b ∈ S, 0 < b) :
    ∃ bStar ∈ S, ∀ b ∈ S, max bStar 1 ≤ (101 / 100 : ℝ) * max b 1 := by
  have hbdd : BddBelow S := ⟨0, fun b hb => le_of_lt (hpos b hb)⟩
  by_cases hinf : sInf S < 1
  · obtain ⟨bStar, hbStar, hlt⟩ := exists_lt_of_csInf_lt hne hinf
    refine ⟨bStar, hbStar, fun b _ => ?_⟩
    rw [max_eq_right (le_of_lt hlt)]
    have : (1 : ℝ) ≤ max b 1 := le_max_right b 1
    linarith
  · push Not at hinf
    have hlt : sInf S < (101 / 100 : ℝ) * sInf S := by linarith
    obtain ⟨bStar, hbStar, hle⟩ := exists_lt_of_csInf_lt hne hlt
    refine ⟨bStar, hbStar, fun b hb => ?_⟩
    have hsb : sInf S ≤ b := csInf_le hbdd hb
    have h1 : (1 : ℝ) ≤ b := hinf.trans hsb
    have h2 : (1 : ℝ) ≤ bStar := hinf.trans (csInf_le hbdd hbStar)
    rw [max_eq_left h2, max_eq_left h1]
    linarith

/-- Transport `HasWeakDiamSeparatingDecomp` and `TaRoundInput.AcceptsCut` cleanly between `ta`
and a bidirected graph `Γ` for `u` (via `cases ta; subst hn; subst hm`). -/
private theorem stTransport_taAccepts
    (u : UnifiedVertexCutData) (hu : u.Valid)
    (Γ : SimpleGraph (Fin u.n)) (hbi : IsBidirectedOf u.toDigraph Γ)
    (ta : TaRoundData) (hta : ta.Valid)
    (hn : ta.n = u.n) (hm : ta.m = u.m)
    (hkap : ta.kappaReal = 2560 / 3)
    (hth : ∀ e : Fin ta.m, (ta.tail e).val = (u.tail (e.cast hm)).val ∧
      (ta.head e).val = (u.head (e.cast hm)).val) :
    (∀ (β : ℝ), (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
        HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) →
      HasWeakDiamSeparatingDecomp ta.toSimpleGraph ta.ellReal (1 / 10) β) ∧
    (∀ (B : ℝ) (out : Output), TaRoundInput.AcceptsCut ⟨ta, hta⟩ B out →
      let S := Output.cutSet (n := u.n) out
      out.1 = 1 ∧
      out.2.2.1.length = u.n ∧
      3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
      ((u.toDigraph.outBoundary S).card : ℝ) ≤ B ∧
      HasComponentSeparator Γ (unifProbMeasure u.n (by have := hu.n_ge_two; omega)) B
        (1 - 3 / 838860800)) := by
  cases ta with
  | mk n' m' k' U' tail' head' eP' eN' eD' ellN' ellD' kN' kD' dN' dD' =>
    dsimp only at hn hm hkap hth
    subst hn; subst hm
    have htail : tail' = u.tail := by funext e; apply Fin.ext; exact (hth e).1
    have hhead : head' = u.head := by funext e; apply Fin.ext; exact (hth e).2
    subst htail; subst hhead
    let ta' : TaRoundData :=
      { n := u.n, m := u.m, k := k', U := U', tail := u.tail, head := u.head,
        embedPos := eP', embedNeg := eN', embedDen := eD', ellNum := ellN', ellDen := ellD',
        kapNum := kN', kapDen := kD', deltaNum := dN', deltaDen := dD' }
    have hG_eq : ta'.toDigraph = u.toDigraph := rfl
    have hSG_eq : ta'.toSimpleGraph = Γ := by
      ext a b
      unfold TaRoundData.toSimpleGraph
      dsimp only [ta']
      constructor
      · rintro ⟨_, ⟨e, h1, h2⟩, _⟩
        have hadj := hbi.adj_of_arc e
        rwa [show u.toDigraph.tail e = a from h1, show u.toDigraph.head e = b from h2] at hadj
      · intro hadj
        exact ⟨Γ.ne_of_adj hadj, hbi.exists_arc a b hadj, hbi.exists_arc b a hadj.symm⟩
    change (∀ (β : ℝ), (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
        HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) →
      HasWeakDiamSeparatingDecomp ta'.toSimpleGraph ta'.ellReal (1 / 10) β) ∧
      (∀ (B : ℝ) (out : Output), TaRoundInput.AcceptsCut ⟨ta', hta⟩ B out →
        let S := Output.cutSet (n := u.n) out
        out.1 = 1 ∧ out.2.2.1.length = u.n ∧
        3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
        ((u.toDigraph.outBoundary S).card : ℝ) ≤ B ∧
        HasComponentSeparator Γ (unifProbMeasure u.n (by have := hu.n_ge_two; omega)) B
          (1 - 3 / 838860800))
    refine ⟨?_, ?_⟩
    · intro β hβ
      rw [hSG_eq]
      exact hβ _ (fun v => by unfold TaRoundData.ellReal; positivity)
    · intro B out hacc
      rcases hacc with ⟨hf1, hlen, hbal, hcut, hsep⟩
      rw [hG_eq] at hcut
      rw [hSG_eq, hkap] at hsep
      rw [hkap] at hbal
      refine ⟨hf1, hlen, ?_, hcut, ?_⟩
      · have hn_pos : (0 : ℝ) < (u.n : ℝ) := by
          exact_mod_cast (by have := hu.n_ge_two; omega : 0 < u.n)
        have hbal' : 3 / 838860800 ≤
            min ((unifProbMeasure u.n (by have := hu.n_ge_two; omega)).measure
              (Output.cutSet (n := u.n) out))
            ((unifProbMeasure u.n (by have := hu.n_ge_two; omega)).measure
              (Output.cutSet (n := u.n) out)ᶜ) := by
          have : (1 : ℝ) / (327680 * (2560 / 3 : ℝ)) = 3 / 838860800 := by norm_num
          rwa [this] at hbal
        have h1 : 3 / 838860800 ≤ ((Output.cutSet (n := u.n) out).card : ℝ) / (u.n : ℝ) := by
          have := hbal'.trans (min_le_left _ _)
          simpa [unifProbMeasure, ProbMeasure.measure, Finset.sum_const, div_eq_mul_inv,
            mul_comm] using this
        have h2 : 3 / 838860800 ≤ ((Output.cutSet (n := u.n) out)ᶜ.card : ℝ) / (u.n : ℝ) := by
          have := hbal'.trans (min_le_right _ _)
          simpa [unifProbMeasure, ProbMeasure.measure, Finset.sum_const, div_eq_mul_inv,
            mul_comm] using this
        have hm1 : (3 * u.n : ℝ) ≤ 838860800 * ((Output.cutSet (n := u.n) out).card : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 838860800) hn_pos] at h1; linarith
        have hm2 : (3 * u.n : ℝ) ≤ 838860800 * ((Output.cutSet (n := u.n) out)ᶜ.card : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 838860800) hn_pos] at h2; linarith
        have hnat1 : 3 * u.n ≤ 838860800 * (Output.cutSet (n := u.n) out).card := by
          exact_mod_cast hm1
        have hnat2 : 3 * u.n ≤ 838860800 * (Output.cutSet (n := u.n) out)ᶜ.card := by
          exact_mod_cast hm2
        exact le_min hnat1 hnat2 |>.trans (by
          rcases le_total (Output.cutSet (n := u.n) out).card (Output.cutSet (n := u.n) out)ᶜ.card
            with h | h <;> simp [h])
      · have : (1 : ℝ) - 1 / (327680 * (2560 / 3 : ℝ)) = 1 - 3 / 838860800 := by norm_num
        rwa [this] at hsep

/-- Stage 2–3 deterministic cost bound on any valid `I` with `I.d = u.toInvDegCutData` and
bidirected `u`. -/
theorem stStage23_cost_bound (P : StParams)
    (C_cd d_cd C_cta d_cta : ℕ)
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun)
    {taRun : TaRoundFlat × List ℕ → Output} (taReg : VerifiedRegion taRun)
    (hdc_sound : ∀ (dc : DualCertData) (hdc : dc.Valid) (xs : List ℕ),
      (dcRun (dc.toFlat, xs)).1.1 = 1 → dc.Accepts hdc (dcRun (dc.toFlat, xs)))
    (hdc_cost : ∀ (dc : DualCertData) (_ : dc.Valid) (xs : List ℕ),
      dcReg.plan.cost (dc.toFlat, xs) ≤
        C_cd * (dc.d.n + dc.d.m + xs.length + 1) * (Nat.clog 2 dc.R + 1) ^ d_cd)
    (hdc_met : ∀ (dc : DualCertData) (_ : dc.Valid) (xs : List ℕ),
      inputMetric (dcRun (dc.toFlat, xs)) ≤ P.C_md * (dc.R + 2) ^ P.d_md)
    (hta_cost : ∀ (ta : TaRoundData) (_ : ta.Valid) (xs : List ℕ),
      taReg.plan.cost (ta.toFlat, xs) ≤
        C_cta * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 ta.R + 1) ^ d_cta)
    (C_k C_logRdc C_L2 C_logRta : ℕ)
    (hCk : 1 ≤ C_k) (hClogRdc : 1 ≤ C_logRdc) (_hCL2 : 1 ≤ C_L2) (hClogRta : 1 ≤ C_logRta)
    (x : UnifiedVertexCutInput)
    (hk_cap_le : (stCapNums P (x.1.n, x.1.m, x.1.U)).k_cap ≤ C_k * (logScale x) ^ P.d_ks)
    (hlogRdc_le :
      Nat.clog 2 (stCapNums P (x.1.n, x.1.m, x.1.U)).R_dc_cap + 1 ≤ C_logRdc * logScale x)
    (hL2_le : (stCapNums P (x.1.n, x.1.m, x.1.U)).L2 ≤
      C_L2 * (x.1.n + x.1.m + 1) * (logScale x) ^ P.d_td)
    (hlogRta_le :
      Nat.clog 2 (stCapNums P (x.1.n, x.1.m, x.1.U)).U_ta_cap + 1 ≤ C_logRta * logScale x)
    (hbi_noloop : ∀ e : Fin x.1.m, x.1.tail e ≠ x.1.head e)
    (hbi_sym : ∀ e : Fin x.1.m,
      ∃ e' : Fin x.1.m, x.1.tail e' = x.1.head e ∧ x.1.head e' = x.1.tail e)
    (hbi_inj : ∀ e₁ e₂ : Fin x.1.m, x.1.tail e₁ = x.1.tail e₂ → x.1.head e₁ = x.1.head e₂ → e₁ = e₂)
    (I : RoundCoreData) (hI : I.Valid) (hId : I.d = x.1.toInvDegCutData)
    (hk_le : I.k ≤ (stCapNums P (x.1.n, x.1.m, x.1.U)).k_cap)
    (hD_le : I.embedDen ≤ (stCapNums P (x.1.n, x.1.m, x.1.U)).M_cap)
    (hE_le : I.embedMax ≤ (stCapNums P (x.1.n, x.1.m, x.1.U)).M_cap)
    (hRI_le : I.R ≤ (stCapNums P (x.1.n, x.1.m, x.1.U)).R_I)
    (hkapN : I.kapNum = 2560) (hkapD : I.kapDen = 3)
    (hdelN : I.deltaNum = x.1.toInvDegCutData.delta)
    (hdelD : I.deltaDen = x.1.toInvDegCutData.U)
    (xs2 xs3 : List ℕ) (hxs2_len : xs2.length = (stCapNums P (x.1.n, x.1.m, x.1.U)).L2) :
    let d_23 := max (P.d_ks + 1) (max (P.d_td + d_cd) (P.d_ks + d_cta))
    let C_23 := 600 + 25 * (C_k + 1) + 15 * C_logRdc + 10 * C_logRta +
      C_cd * (C_L2 + 1) * C_logRdc ^ d_cd + C_cta * (C_k + 1) * C_logRta ^ d_cta
    (stStage23Region dcReg taReg).plan.cost
        (I.toFlat, (stCapNums P (x.1.n, x.1.m, x.1.U)).D_phi_cap, xs2, xs3) ≤
      C_23 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_23 := by
  intro d_23 C_23
  set u := x.1
  have hu := x.2
  set cn := stCapNums P (u.n, u.m, u.U)
  set built := stBuildDualCertFn I.toFlat
  obtain ⟨wVal, hdc, hbuilt2, hbuilt1_w, hell_eq, hwVal_le, hDell_le, _, _, _, hRdc_le⟩ :=
    stBuildDualCert_spec P u hu I hI hId hk_le hD_le hE_le hRI_le hdelN hdelD
  set norm := roundComputeNorm I.toFlat
  let dc : DualCertData :=
    { d := I.d, D_ell := I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1),
      ellNum := wVal, deltaNum := I.deltaNum, deltaDen := I.deltaDen }
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hlog_pow : ∀ d : ℕ, d ≤ d_23 → (logScale x) ^ d ≤ (logScale x) ^ d_23 :=
    fun d hd => Nat.pow_le_pow_right hlog1 hd
  have hnm1 : 1 ≤ u.n + u.m + 1 := by omega
  have hn_eq : I.d.n = u.n := by rw [hId]; rfl
  have hm_eq : I.d.m = u.m := by rw [hId]; rfl
  have hbuild_dc_c : stBuildDualCertRegion.plan.cost I.toFlat ≤
      (200 + 13 * (C_k + 1) + 10 * C_logRdc) * (u.n + u.m + 1) * (logScale x) ^ d_23 := by
    have hc := stBuildDualCertRegion_cost I.toFlat (by simp [RoundCoreData.toFlat])
      (by simp [RoundCoreData.toFlat])
    dsimp only at hc
    have hnp := roundComputeNorm_poly I hI
    have hRI6_le : I.R ^ 6 ≤ cn.R_dc_cap := by
      have h1 : I.R ^ 6 ≤ cn.R_I ^ 6 := Nat.pow_le_pow_left hRI_le 6
      have h2 : cn.R_I ^ 6 ≤ cn.dEllCap := by
        rw [stCapNums_dEll P (u.n, u.m, u.U), stCapNums_qDen P (u.n, u.m, u.U)]
        have hM1 : 1 ≤ cn.M_cap := by
          have := hI.embedDen_pos; omega
        have h33 : cn.R_I ^ 3 ≤ cn.M_cap * (33 * cn.R_I ^ 3) := by
          calc cn.R_I ^ 3 = 1 * (1 * cn.R_I ^ 3) := by ring
            _ ≤ cn.M_cap * (33 * cn.R_I ^ 3) :=
              Nat.mul_le_mul hM1 (Nat.mul_le_mul_right _ (by omega))
        have hpow3 : cn.R_I * cn.R_I * cn.R_I = cn.R_I ^ 3 := by ring
        change cn.R_I ^ 6 ≤ (cn.M_cap * (33 * (cn.R_I * cn.R_I * cn.R_I))) *
          (cn.M_cap * (33 * (cn.R_I * cn.R_I * cn.R_I)))
        rw [hpow3]
        calc cn.R_I ^ 6 = cn.R_I ^ 3 * cn.R_I ^ 3 := by ring
          _ ≤ (cn.M_cap * (33 * cn.R_I ^ 3)) * (cn.M_cap * (33 * cn.R_I ^ 3)) :=
            Nat.mul_le_mul h33 h33
      have h3 : cn.dEllCap ≤ cn.R_dc_cap := by
        rw [stCapNums_Rdc P (u.n, u.m, u.U)]
        change cn.dEllCap ≤ 4 * (128 + u.n + u.m + u.n * (if 3 ≤ u.U then u.U else 3) +
          cn.wMaxCap + cn.dEllCap)
        omega
      exact h1.trans (h2.trans h3)
    have hlog_n1 : (1024 * norm.1.2.2.1 + 1).log2 ≤ C_logRdc * logScale x + 11 := by
      have h1 : norm.1.2.2.1 ≤ I.R ^ 6 := hnp.2.1.trans (Nat.pow_le_pow_right
        (by unfold RoundCoreData.R; omega) (by decide : 5 ≤ 6))
      have h2 : 1024 * norm.1.2.2.1 + 1 ≤ 2 ^ 11 * max cn.R_dc_cap 1 := by
        have := h1.trans hRI6_le
        have := le_max_left cn.R_dc_cap 1; have := le_max_right cn.R_dc_cap 1
        omega
      have h3 : max cn.R_dc_cap 1 ≤ 2 ^ (Nat.clog 2 cn.R_dc_cap) := by
        have hR1 : 1 ≤ cn.R_dc_cap := by rw [stCapNums_Rdc P (u.n, u.m, u.U)]; omega
        rw [max_eq_left hR1]; exact Nat.le_pow_clog (by decide) _
      have h4 : 1024 * norm.1.2.2.1 + 1 ≤ 2 ^ (11 + Nat.clog 2 cn.R_dc_cap) := by
        rw [pow_add]; exact h2.trans (Nat.mul_le_mul_left _ h3)
      have h5 : (1024 * norm.1.2.2.1 + 1).log2 ≤ 11 + Nat.clog 2 cn.R_dc_cap :=
        (stLog2_le_clog _).trans ((Nat.clog_le_iff_le_pow (by decide)).mpr h4)
      omega
    have hlog_n2 : (1024 * norm.1.2.1 + 1).log2 ≤ C_logRdc * logScale x + 11 := by
      have h1 : norm.1.2.1 ≤ I.R ^ 6 := hnp.2.2.1
      have h2 : 1024 * norm.1.2.1 + 1 ≤ 2 ^ 11 * max cn.R_dc_cap 1 := by
        have := h1.trans hRI6_le
        have := le_max_left cn.R_dc_cap 1; have := le_max_right cn.R_dc_cap 1
        omega
      have h3 : max cn.R_dc_cap 1 ≤ 2 ^ (Nat.clog 2 cn.R_dc_cap) := by
        have hR1 : 1 ≤ cn.R_dc_cap := by rw [stCapNums_Rdc P (u.n, u.m, u.U)]; omega
        rw [max_eq_left hR1]; exact Nat.le_pow_clog (by decide) _
      have h4 : 1024 * norm.1.2.1 + 1 ≤ 2 ^ (11 + Nat.clog 2 cn.R_dc_cap) := by
        rw [pow_add]; exact h2.trans (Nat.mul_le_mul_left _ h3)
      have h5 : (1024 * norm.1.2.1 + 1).log2 ≤ 11 + Nat.clog 2 cn.R_dc_cap :=
        (stLog2_le_clog _).trans ((Nat.clog_le_iff_le_pow (by decide)).mpr h4)
      omega
    have hIk_pow : I.k ≤ C_k * (logScale x) ^ d_23 :=
      (hk_le.trans hk_cap_le).trans (Nat.mul_le_mul_left _ (hlog_pow P.d_ks (by omega)))
    have hnk : u.n * I.k ≤ (C_k + 1) * (u.n + u.m + 1) * (logScale x) ^ d_23 := by
      calc u.n * I.k ≤ (u.n + u.m + 1) * (C_k * (logScale x) ^ d_23) :=
            Nat.mul_le_mul (by omega) hIk_pow
        _ = C_k * (u.n + u.m + 1) * (logScale x) ^ d_23 := by ring
        _ ≤ (C_k + 1) * (u.n + u.m + 1) * (logScale x) ^ d_23 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hmk : u.m * I.k ≤ (C_k + 1) * (u.n + u.m + 1) * (logScale x) ^ d_23 := by
      calc u.m * I.k ≤ (u.n + u.m + 1) * (C_k * (logScale x) ^ d_23) :=
            Nat.mul_le_mul (by omega) hIk_pow
        _ = C_k * (u.n + u.m + 1) * (logScale x) ^ d_23 := by ring
        _ ≤ (C_k + 1) * (u.n + u.m + 1) * (logScale x) ^ d_23 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hlog_d23 : logScale x ≤ (logScale x) ^ d_23 := by
      simpa using hlog_pow 1 (by omega)
    have h1_pow : 1 ≤ (logScale x) ^ d_23 := Nat.one_le_pow _ _ hlog1
    have hnm_pow : u.n + u.m + 1 ≤ (u.n + u.m + 1) * (logScale x) ^ d_23 :=
      Nat.le_mul_of_pos_right _ h1_pow
    have hclog_prod : C_logRdc * logScale x ≤
        C_logRdc * (u.n + u.m + 1) * (logScale x) ^ d_23 := by
      calc C_logRdc * logScale x ≤ C_logRdc * (logScale x) ^ d_23 :=
            Nat.mul_le_mul_left _ hlog_d23
        _ ≤ C_logRdc * ((u.n + u.m + 1) * (logScale x) ^ d_23) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hnm1)
        _ = C_logRdc * (u.n + u.m + 1) * (logScale x) ^ d_23 := by ring
    change stBuildDualCertRegion.plan.cost I.toFlat ≤
      (200 + 13 * (C_k + 1) + 10 * C_logRdc) * (u.n + u.m + 1) * (logScale x) ^ d_23
    have hc' : stBuildDualCertRegion.plan.cost I.toFlat ≤
        20 * u.n + 10 * (u.n * I.k) + 12 * u.m + 3 * (u.m * I.k) +
        5 * (1024 * norm.1.2.2.1 + 1).log2 + 5 * (1024 * norm.1.2.1 + 1).log2 + 120 := by
      have hIf : I.toFlat.1.1.1 = u.n ∧ I.toFlat.1.1.2.1 = u.m ∧ I.toFlat.1.1.2.2.2.1 = I.k :=
        ⟨hn_eq, hm_eq, rfl⟩
      rw [hIf.1, hIf.2.1, hIf.2.2] at hc; exact hc
    have hdist : (200 + 13 * (C_k + 1) + 10 * C_logRdc) * (u.n + u.m + 1) * (logScale x) ^ d_23 =
        200 * ((u.n + u.m + 1) * (logScale x) ^ d_23) +
        10 * ((C_k + 1) * (u.n + u.m + 1) * (logScale x) ^ d_23) +
        3 * ((C_k + 1) * (u.n + u.m + 1) * (logScale x) ^ d_23) +
        10 * (C_logRdc * (u.n + u.m + 1) * (logScale x) ^ d_23) := by ring
    rw [hdist]
    have h1_nm : 230 ≤ 180 * ((u.n + u.m + 1) * (logScale x) ^ d_23) := by
      have : 2 ≤ u.n := hu.n_ge_two; omega
    omega
  have hdc_c : dcReg.plan.cost (built.2, xs2) ≤
      C_cd * (C_L2 + 1) * C_logRdc ^ d_cd * (u.n + u.m + 1) * (logScale x) ^ d_23 := by
    rw [hbuilt2]
    have h1 := hdc_cost dc hdc xs2
    have hsz : dc.d.n + dc.d.m + xs2.length + 1 ≤
        (C_L2 + 1) * (u.n + u.m + 1) * (logScale x) ^ P.d_td := by
      change I.d.n + I.d.m + xs2.length + 1 ≤ _
      rw [hn_eq, hm_eq, hxs2_len]
      have h1p : 1 ≤ (logScale x) ^ P.d_td := Nat.one_le_pow _ _ hlog1
      have ha : u.n + u.m + 1 ≤ (u.n + u.m + 1) * (logScale x) ^ P.d_td :=
        Nat.le_mul_of_pos_right _ h1p
      have hdist : (C_L2 + 1) * (u.n + u.m + 1) * (logScale x) ^ P.d_td =
          C_L2 * (u.n + u.m + 1) * (logScale x) ^ P.d_td +
          (u.n + u.m + 1) * (logScale x) ^ P.d_td := by ring
      rw [hdist]; omega
    have hcl : Nat.clog 2 dc.R + 1 ≤ C_logRdc * logScale x :=
      (Nat.add_le_add_right (Nat.clog_mono_right 2 hRdc_le) 1).trans hlogRdc_le
    calc dcReg.plan.cost (dc.toFlat, xs2)
        ≤ C_cd * ((C_L2 + 1) * (u.n + u.m + 1) * (logScale x) ^ P.d_td) *
            (C_logRdc * logScale x) ^ d_cd :=
          h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz) (Nat.pow_le_pow_left hcl d_cd))
      _ = C_cd * (C_L2 + 1) * C_logRdc ^ d_cd * (u.n + u.m + 1) *
            (logScale x) ^ (P.d_td + d_cd) := by rw [mul_pow, pow_add]; ring
      _ ≤ C_cd * (C_L2 + 1) * C_logRdc ^ d_cd * (u.n + u.m + 1) * (logScale x) ^ d_23 :=
          Nat.mul_le_mul_left _ (hlog_pow (P.d_td + d_cd) (by omega))
  set out := dcRun (built.2, xs2)
  set gIn : StDcGateIn := ((built.1, out), (cn.D_phi_cap, xs3))
  dsimp only [stStage23Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, VerifiedRegion.branch_cost]
  change ((((stBuildDualCertRegion.plan.cost I.toFlat + 1) +
      dcReg.plan.cost (built.2, xs2)) + 1) +
      (1 + if stDcGatePred gIn then
        ((1 + stBuildTaFlatRegion.plan.cost (built.1, out)) +
          taReg.plan.cost (stBuildTaFlatFn (built.1, out), xs3))
      else 1 + stFailOutFromZeroReg.plan.cost 0)) ≤ _
  have h1_pow : 1 ≤ (logScale x) ^ d_23 := Nat.one_le_pow _ _ hlog1
  have hnm_pow : u.n + u.m + 1 ≤ (u.n + u.m + 1) * (logScale x) ^ d_23 :=
    Nat.le_mul_of_pos_right _ h1_pow
  by_cases hgate : stDcGatePred gIn
  · rw [if_pos hgate]
    have hacc_dc : dc.Accepts hdc out := by
      have hf1 : out.1.1 = 1 := hgate.1
      have heq : out = dcRun (dc.toFlat, xs2) := by dsimp only [out]; rw [hbuilt2]
      rw [heq] at hf1 ⊢
      exact hdc_sound dc hdc xs2 hf1
    have hmet_out : inputMetric out ≤ cn.D_phi_cap := by
      have heq : out = dcRun (dc.toFlat, xs2) := by dsimp only [out]; rw [hbuilt2]
      rw [heq]
      refine (hdc_met dc hdc xs2).trans ?_
      rw [stCapNums_Dphi P (u.n, u.m, u.U)]
      have hRdc_le' : dc.R ≤ (stCapNums P (u.n, u.m, u.U)).R_dc_cap := hRdc_le
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) P.d_md)
    have hgate0 : stDcGatePred (((stBuildDualCertFn I.toFlat).1, out), cn.D_phi_cap, []) := hgate
    obtain ⟨ta, hta, htan, htam, htak, _, hta_flat, _, _, _, htaR_le, _⟩ :=
      stBuildTaFlat_spec P u hu hbi_noloop hbi_sym hbi_inj I hI hId hk_le hD_le hE_le hRI_le
        hkapN hkapD hdelN hdelD wVal hdc hbuilt1_w hell_eq hwVal_le out hgate0 hacc_dc hmet_out
    have hta_c : taReg.plan.cost (stBuildTaFlatFn (built.1, out), xs3) ≤
        C_cta * (C_k + 1) * C_logRta ^ d_cta * (u.n + u.m + 1) * (logScale x) ^ d_23 := by
      rw [hta_flat]
      have h1 := hta_cost ta hta xs3
      have htk : ta.k + 1 ≤ (C_k + 1) * (logScale x) ^ P.d_ks := by
        rw [htak]
        have h1p : 1 ≤ (logScale x) ^ P.d_ks := Nat.one_le_pow _ _ hlog1
        have h2 := hk_le.trans hk_cap_le
        have hdist : (C_k + 1) * (logScale x) ^ P.d_ks =
            C_k * (logScale x) ^ P.d_ks + (logScale x) ^ P.d_ks := by ring
        omega
      have hcl : Nat.clog 2 ta.R + 1 ≤ C_logRta * logScale x :=
        (Nat.add_le_add_right (Nat.clog_mono_right 2 htaR_le) 1).trans hlogRta_le
      calc taReg.plan.cost (ta.toFlat, xs3)
          ≤ C_cta * (u.n + u.m + 1) * ((C_k + 1) * (logScale x) ^ P.d_ks) *
              (C_logRta * logScale x) ^ d_cta := by
            rw [htan, htam] at h1
            exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ htk)
              (Nat.pow_le_pow_left hcl d_cta))
        _ = C_cta * (C_k + 1) * C_logRta ^ d_cta * (u.n + u.m + 1) *
              (logScale x) ^ (P.d_ks + d_cta) := by rw [mul_pow, pow_add]; ring
        _ ≤ C_cta * (C_k + 1) * C_logRta ^ d_cta * (u.n + u.m + 1) * (logScale x) ^ d_23 :=
            Nat.mul_le_mul_left _ (hlog_pow (P.d_ks + d_cta) (by omega))
    have hbt_c : stBuildTaFlatRegion.plan.cost (built.1, out) ≤
        (250 + 10 * (C_k + 1) + 10 * C_logRta) * (u.n + u.m + 1) * (logScale x) ^ d_23 := by
      have hc := stBuildTaFlatRegion_cost (built.1, out)
      dsimp only at hc
      have hwMax_le : (List.range I.d.m).foldl (stListMaxStep (I.d.m, built.1.2.2.2.2.2)) 0 ≤
          cn.wMaxCap := stListMaxFold_le I.d.m built.1.2.2.2.2.2 cn.wMaxCap fun i hi => by
        rw [hbuilt1_w, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
        exact hwVal_le ⟨i, hi⟩
      have hphi_mem := stDualCertOut_mem_le_inputMetric out
      have hphiMax_le : stMax ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.1)) 0)
          ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.2)) 0) ≤ cn.D_phi_cap := by
        rw [stMax_eq]
        refine max_le ?_ ?_
        · refine stListMaxFold_le I.d.n out.2.1 cn.D_phi_cap fun i _ => ?_
          by_cases h : i < out.2.1.length
          · rw [List.getD_eq_getElem _ _ h]
            exact (hphi_mem.2.1 _ (List.getElem_mem h)).trans hmet_out
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; omega
        · refine stListMaxFold_le I.d.n out.2.2 cn.D_phi_cap fun i _ => ?_
          by_cases h : i < out.2.2.length
          · rw [List.getD_eq_getElem _ _ h]
            exact (hphi_mem.2.2 _ (List.getElem_mem h)).trans hmet_out
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]; omega
      have hDphi_le : out.1.2 ≤ cn.D_phi_cap := hphi_mem.1.trans hmet_out
      have hgapCap_le : (List.range I.d.m).foldl (stListMaxStep (I.d.m, built.1.2.2.2.2.2)) 0 *
            out.1.2 + 2 * (I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1)) *
            stMax ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.1)) 0)
              ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.2)) 0) + 2 ≤
            cn.gapCap + 2 := by
        rw [stCapNums_gap P (u.n, u.m, u.U)]
        have h1 := Nat.mul_le_mul hwMax_le hDphi_le
        have hDell_le' : I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1) ≤
            cn.dEllCap := hDell_le
        have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hDell_le') hphiMax_le
        change _ ≤ cn.wMaxCap * cn.D_phi_cap + 2 * cn.dEllCap * cn.D_phi_cap + 2
        omega
      have hDy_le : I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1) * out.1.2 ≤
          cn.dYCap := by
        rw [stCapNums_dY P (u.n, u.m, u.U)]; exact Nat.mul_le_mul hDell_le hDphi_le
      have hK_eq : (if 3 ≤ u.U then u.U else 3) = u.K := by
        unfold UnifiedVertexCutData.K; split_ifs <;> omega
      have hUd : u.n * (if 3 ≤ u.U then u.U else 3) = I.d.U := by rw [hK_eq, hId]; rfl
      have hellB_le : ((List.range I.d.m).foldl (stListMaxStep (I.d.m, built.1.2.2.2.2.2)) 0 *
            out.1.2 + 2 * (I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1)) *
            stMax ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.1)) 0)
              ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.2)) 0) + 2) *
            (2 * (I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1) * out.1.2) *
              (I.d.U * I.d.U)) + 2 + 1 ≤
            8 * cn.U_ta_cap * cn.U_ta_cap := by
        have h1 : 1 ≤ cn.U_ta_cap := by rw [stCapNums_Uta P (u.n, u.m, u.U)]; omega
        have h2 : cn.ellMaxCap ≤ cn.U_ta_cap := by
          rw [stCapNums_Uta P (u.n, u.m, u.U)]
          change cn.ellMaxCap ≤ 128 + 2 * (2 + u.n + u.m + cn.k_cap + 2560 +
            u.n * (if 3 ≤ u.U then u.U else 3) + cn.M_cap * cn.qDenCap +
            u.n * (if 3 ≤ u.U then u.U else 3) * cn.dYCap + cn.qNumCap * cn.M_cap + cn.ellMaxCap)
          omega
        have h3 : 2 * cn.gapCap * cn.dYCap * (I.d.U * I.d.U) + 2 = cn.ellMaxCap := by
          rw [stCapNums_ellMax P (u.n, u.m, u.U)]; dsimp only; rw [hUd]
        have h4 : 2 * cn.dYCap * (I.d.U * I.d.U) ≤ cn.U_ta_cap * cn.U_ta_cap := by
          have ha : I.d.U * cn.dYCap ≤ cn.U_ta_cap := by
            rw [stCapNums_Uta P (u.n, u.m, u.U)]; dsimp only; rw [hUd]
            change I.d.U * cn.dYCap ≤ 128 + 2 * (2 + u.n + u.m + cn.k_cap + 2560 +
              I.d.U + cn.M_cap * cn.qDenCap + I.d.U * cn.dYCap +
                cn.qNumCap * cn.M_cap + cn.ellMaxCap)
            omega
          have hb : 2 * I.d.U ≤ cn.U_ta_cap := by
            rw [stCapNums_Uta P (u.n, u.m, u.U)]; dsimp only; rw [hUd]
            change 2 * I.d.U ≤ 128 + 2 * (2 + u.n + u.m + cn.k_cap + 2560 +
              I.d.U + cn.M_cap * cn.qDenCap + I.d.U * cn.dYCap +
                cn.qNumCap * cn.M_cap + cn.ellMaxCap)
            omega
          calc 2 * cn.dYCap * (I.d.U * I.d.U) = (2 * I.d.U) * (I.d.U * cn.dYCap) := by ring
            _ ≤ cn.U_ta_cap * cn.U_ta_cap := Nat.mul_le_mul hb ha
        have h5 : (cn.gapCap + 2) * (2 * cn.dYCap * (I.d.U * I.d.U)) =
            2 * cn.gapCap * cn.dYCap * (I.d.U * I.d.U) +
              2 * (2 * cn.dYCap * (I.d.U * I.d.U)) := by ring
        have hprod := Nat.mul_le_mul hgapCap_le
          (Nat.mul_le_mul_right (I.d.U * I.d.U) (Nat.mul_le_mul_left 2 hDy_le))
        have hU_sq : cn.U_ta_cap ≤ cn.U_ta_cap * cn.U_ta_cap := Nat.le_mul_of_pos_right _ h1
        have h8 : 8 * cn.U_ta_cap * cn.U_ta_cap = 8 * (cn.U_ta_cap * cn.U_ta_cap) := by ring
        omega
      have hlog_ell : (((List.range I.d.m).foldl (stListMaxStep (I.d.m, built.1.2.2.2.2.2)) 0 *
            out.1.2 + 2 * (I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1)) *
            stMax ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.1)) 0)
              ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.2)) 0) + 2) *
            (2 * (I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1) * out.1.2) *
              (I.d.U * I.d.U)) + 2 + 1).log2 ≤
            2 * C_logRta * logScale x + 3 := by
        have h1 : cn.U_ta_cap ≤ 2 ^ Nat.clog 2 cn.U_ta_cap := Nat.le_pow_clog (by decide) _
        have h2 : 8 * cn.U_ta_cap * cn.U_ta_cap ≤ 2 ^ (3 + 2 * Nat.clog 2 cn.U_ta_cap) := by
          rw [pow_add, two_mul, pow_add]
          calc 8 * cn.U_ta_cap * cn.U_ta_cap = 2 ^ 3 * (cn.U_ta_cap * cn.U_ta_cap) := by ring
            _ ≤ 2 ^ 3 * (2 ^ Nat.clog 2 cn.U_ta_cap * 2 ^ Nat.clog 2 cn.U_ta_cap) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h1)
        have h3 : (((List.range I.d.m).foldl (stListMaxStep (I.d.m, built.1.2.2.2.2.2)) 0 *
            out.1.2 + 2 * (I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1)) *
            stMax ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.1)) 0)
              ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.2)) 0) + 2) *
            (2 * (I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1) * out.1.2) *
              (I.d.U * I.d.U)) + 2 + 1).log2 ≤ 3 + 2 * Nat.clog 2 cn.U_ta_cap :=
          (stLog2_le_clog _).trans ((Nat.clog_le_iff_le_pow (by decide)).mpr (hellB_le.trans h2))
        have h2c : 2 * (C_logRta * logScale x) = 2 * C_logRta * logScale x := by ring
        omega
      have hIk_pow : I.k ≤ C_k * (logScale x) ^ d_23 :=
        (hk_le.trans hk_cap_le).trans (Nat.mul_le_mul_left _ (hlog_pow P.d_ks (by omega)))
      have hnk : u.n * I.k ≤ (C_k + 1) * (u.n + u.m + 1) * (logScale x) ^ d_23 := by
        calc u.n * I.k ≤ (u.n + u.m + 1) * (C_k * (logScale x) ^ d_23) :=
              Nat.mul_le_mul (by omega) hIk_pow
          _ = C_k * (u.n + u.m + 1) * (logScale x) ^ d_23 := by ring
          _ ≤ (C_k + 1) * (u.n + u.m + 1) * (logScale x) ^ d_23 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have hlog_d23 : logScale x ≤ (logScale x) ^ d_23 := by simpa using hlog_pow 1 (by omega)
      have hn_log : u.n * (5 * (2 * C_logRta * logScale x + 3) + 29) ≤
          (10 * C_logRta + 44) * (u.n + u.m + 1) * (logScale x) ^ d_23 := by
        have h1 : u.n * (10 * C_logRta * logScale x) ≤
            10 * C_logRta * (u.n + u.m + 1) * (logScale x) ^ d_23 := by
          calc u.n * (10 * C_logRta * logScale x)
              = 10 * C_logRta * u.n * logScale x := by ring
            _ ≤ 10 * C_logRta * (u.n + u.m + 1) * (logScale x) ^ d_23 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hlog_d23
        have h2 : u.n * 44 ≤ 44 * (u.n + u.m + 1) * (logScale x) ^ d_23 := by
          calc u.n * 44 = 44 * u.n := by ring
            _ ≤ 44 * ((u.n + u.m + 1) * (logScale x) ^ d_23) :=
              Nat.mul_le_mul_left 44 (by omega)
            _ = 44 * (u.n + u.m + 1) * (logScale x) ^ d_23 := by ring
        have h3 : u.n * (5 * (2 * C_logRta * logScale x + 3) + 29) =
            u.n * (10 * C_logRta * logScale x) + u.n * 44 := by ring
        have h4 : (10 * C_logRta + 44) * (u.n + u.m + 1) * (logScale x) ^ d_23 =
            10 * C_logRta * (u.n + u.m + 1) * (logScale x) ^ d_23 +
            44 * (u.n + u.m + 1) * (logScale x) ^ d_23 := by ring
        omega
      have hctx : built.1.1.1.1 = u.n ∧ built.1.1.1.2.1 = u.m ∧ built.1.1.1.2.2.1 = I.d.U ∧
          built.1.1.1.2.2.2.1 = I.k ∧
          built.1.1.2.2.2.2.2 = I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1) :=
        ⟨hn_eq, hm_eq, rfl, rfl, rfl⟩
      rw [hctx.1, hctx.2.1, hctx.2.2.1, hctx.2.2.2.1, hctx.2.2.2.2] at hc
      have hmul_log : u.n * (5 * (((List.range I.d.m).foldl
              (stListMaxStep (I.d.m, built.1.2.2.2.2.2)) 0 *
            out.1.2 + 2 * (I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1)) *
            stMax ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.1)) 0)
              ((List.range I.d.n).foldl (stListMaxStep (I.d.n, out.2.2)) 0) + 2) *
            (2 * (I.embedDen * norm.1.2.2.2.2.1 * (I.embedDen * norm.1.2.2.2.2.1) * out.1.2) *
              (I.d.U * I.d.U)) + 2 + 1).log2 + 29) ≤
          u.n * (5 * (2 * C_logRta * logScale x + 3) + 29) :=
        Nat.mul_le_mul_left u.n (by omega)
      have hdist : (250 + 10 * (C_k + 1) + 10 * C_logRta) * (u.n + u.m + 1) * (logScale x) ^ d_23 =
          206 * ((u.n + u.m + 1) * (logScale x) ^ d_23) +
          10 * ((C_k + 1) * (u.n + u.m + 1) * (logScale x) ^ d_23) +
          (10 * C_logRta + 44) * (u.n + u.m + 1) * (logScale x) ^ d_23 := by ring
      rw [hdist]
      have hhm : u.m = I.d.m := hm_eq.symm
      have hhn : u.n = I.d.n := hn_eq.symm
      rw [← hhm, ← hhn] at hmul_log
      have h1_nmL : 1 ≤ (u.n + u.m + 1) * (logScale x) ^ d_23 := Nat.mul_pos hnm1 h1_pow
      omega
    have h150 : 10 ≤ (150 + 2 * (C_k + 1) + 5 * C_logRdc) *
        ((u.n + u.m + 1) * (logScale x) ^ d_23) := by
      have h1_nmL : 1 ≤ (u.n + u.m + 1) * (logScale x) ^ d_23 := Nat.mul_pos hnm1 h1_pow
      calc 10 ≤ 150 * 1 := by omega
        _ ≤ (150 + 2 * (C_k + 1) + 5 * C_logRdc) * ((u.n + u.m + 1) * (logScale x) ^ d_23) :=
          Nat.mul_le_mul (by omega) h1_nmL
    have hdist : C_23 * (u.n + u.m + 1) * (logScale x) ^ d_23 =
        (200 + 13 * (C_k + 1) + 10 * C_logRdc) * (u.n + u.m + 1) * (logScale x) ^ d_23 +
        (250 + 10 * (C_k + 1) + 10 * C_logRta) * (u.n + u.m + 1) * (logScale x) ^ d_23 +
        C_cd * (C_L2 + 1) * C_logRdc ^ d_cd * (u.n + u.m + 1) * (logScale x) ^ d_23 +
        C_cta * (C_k + 1) * C_logRta ^ d_cta * (u.n + u.m + 1) * (logScale x) ^ d_23 +
        (150 + 2 * (C_k + 1) + 5 * C_logRdc) * ((u.n + u.m + 1) * (logScale x) ^ d_23) := by
      dsimp only [C_23]; ring
    rw [hdist]; omega
  · rw [if_neg hgate]
    have hf := stFailOutFromZeroReg_cost 0
    have h1_nmL : 1 ≤ (u.n + u.m + 1) * (logScale x) ^ d_23 := Nat.mul_pos hnm1 h1_pow
    have h400 : 100 ≤ (400 + 12 * (C_k + 1) + 5 * C_logRdc + 10 * C_logRta +
        C_cta * (C_k + 1) * C_logRta ^ d_cta) * ((u.n + u.m + 1) * (logScale x) ^ d_23) := by
      calc 100 ≤ 400 * 1 := by omega
        _ ≤ (400 + 12 * (C_k + 1) + 5 * C_logRdc + 10 * C_logRta +
              C_cta * (C_k + 1) * C_logRta ^ d_cta) * ((u.n + u.m + 1) * (logScale x) ^ d_23) :=
          Nat.mul_le_mul (by omega) h1_nmL
    have hdist : C_23 * (u.n + u.m + 1) * (logScale x) ^ d_23 =
        (200 + 13 * (C_k + 1) + 10 * C_logRdc) * (u.n + u.m + 1) * (logScale x) ^ d_23 +
        C_cd * (C_L2 + 1) * C_logRdc ^ d_cd * (u.n + u.m + 1) * (logScale x) ^ d_23 +
        (400 + 12 * (C_k + 1) + 5 * C_logRdc + 10 * C_logRta +
          C_cta * (C_k + 1) * C_logRta ^ d_cta) * ((u.n + u.m + 1) * (logScale x) ^ d_23) := by
      dsimp only [C_23]; ring
    rw [hdist]; omega

/-- End-to-end deterministic `Õ(n + m + |xs|)` Word-RAM cost bound for `stFullRegionImpl`
on EVERY `x : UnifiedVertexCutInput` and EVERY random tape `xs : List ℕ`. -/
theorem stFull_cost_bound (P : StParams)
    (C_cs d_cs C_cd d_cd C_cta d_cta : ℕ)
    {solveRun : DirectedSpectralFlat × List ℕ → Output} (solveReg : VerifiedRegion solveRun)
    {dcRun : DualCertFlat × List ℕ → DualCertOut} (dcReg : VerifiedRegion dcRun)
    {taRun : TaRoundFlat × List ℕ → Output} (taReg : VerifiedRegion taRun)
    (hsolve_cost : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, xs) ≤
        C_cs * (PublicInput.size xS + xs.length + 1) * (logScale xS) ^ d_cs)
    (hdc_sound : ∀ (dc : DualCertData) (hdc : dc.Valid) (xs : List ℕ),
      (dcRun (dc.toFlat, xs)).1.1 = 1 → dc.Accepts hdc (dcRun (dc.toFlat, xs)))
    (hdc_cost : ∀ (dc : DualCertData) (_ : dc.Valid) (xs : List ℕ),
      dcReg.plan.cost (dc.toFlat, xs) ≤
        C_cd * (dc.d.n + dc.d.m + xs.length + 1) * (Nat.clog 2 dc.R + 1) ^ d_cd)
    (hdc_met : ∀ (dc : DualCertData) (_ : dc.Valid) (xs : List ℕ),
      inputMetric (dcRun (dc.toFlat, xs)) ≤ P.C_md * (dc.R + 2) ^ P.d_md)
    (hta_cost : ∀ (ta : TaRoundData) (_ : ta.Valid) (xs : List ℕ),
      taReg.plan.cost (ta.toFlat, xs) ≤
        C_cta * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 ta.R + 1) ^ d_cta) :
    ∃ (C_cost d_cost : ℕ), ∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
      (stFullRegionImpl P solveReg dcReg taReg).plan.cost
        (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
        C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost := by
  obtain ⟨C_L1, C_k, C_Rdc, d_Rdc, C_logRdc, C_L2, C_Uta, d_Uta, C_logRta, C_L3,
    hCL1, hCk, _, _, hClogRdc, hCL2, _, _, hClogRta, _, hpb⟩ := stCaps_poly_bounds P
  let d_23 := max (P.d_ks + 1) (max (P.d_td + d_cd) (P.d_ks + d_cta))
  let C_23 := 600 + 25 * (C_k + 1) + 15 * C_logRdc + 10 * C_logRta +
    C_cd * (C_L2 + 1) * C_logRdc ^ d_cd + C_cta * (C_k + 1) * C_logRta ^ d_cta
  let d_cost := max (max (max 2 (P.d_ts + d_cs)) (max P.d_td (P.d_ks + P.d_tt))) d_23
  let C_cost := 450 + 6 * (P.d_ts + P.d_ks + P.d_ms + P.d_td + P.d_md + P.d_tt) +
    3 * (C_L1 + C_L2 + C_L3) + 20 * (C_logRdc + C_logRta) +
    C_cs * (2188 + C_L1) * 16 ^ d_cs + 30 * (C_k + 1) + C_23
  refine ⟨C_cost, d_cost, fun x xs => ?_⟩
  set u := x.1
  have hu := x.2
  set raw := Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x)
  set S := PublicInput.size x + xs.length + 1
  set L := (logScale x) ^ d_cost
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ hlog1
  have hpow : ∀ d : ℕ, d ≤ d_cost → (logScale x) ^ d ≤ L :=
    fun d hd => Nat.pow_le_pow_right hlog1 hd
  have hnmS : u.n + u.m + 1 ≤ S := by change u.n + u.m + 1 ≤ (u.n + u.m + 1) + xs.length + 1; omega
  have hSL : u.n + u.m + 1 ≤ S * L := hnmS.trans (Nat.le_mul_of_pos_right S hL1)
  have hparse_eq : parseUnifiedVertexCut raw = u.toFlat := parseUnifiedVertexCut_eq u
  have hparse_c : parseUnifiedVertexCutRegion.plan.cost raw ≤ 6 * u.m + 12 := by
    have h1 := parseUnifiedVertexCutRegion_cost raw
    have hget4 : raw.getD 4 0 = u.m := by
      change (Formalgo.Code.encode (Value := ℕ) u.sections).getD 4 0 = u.m
      rw [stUnified_encode_eq]; rfl
    rw [hget4] at h1; exact h1
  have hbi_c : stBiCheckKeepRegion.plan.cost u.toFlat ≤ 80 * (u.n + u.m + 1) * logScale x := by
    have h1 := stBiCheckKeepRegion_cost u.toFlat
    have hn2 : 2 ≤ u.n := hu.n_ge_two
    have hlognn : (u.n * u.n).log2 + 1 ≤ 2 * logScale x := by
      have hnu : u.n ≤ u.R := by unfold UnifiedVertexCutData.R; omega
      have hcl : u.n ≤ 2 ^ Nat.clog 2 u.R := hnu.trans (Nat.le_pow_clog (by decide) _)
      have hsq : u.n * u.n ≤ 2 ^ (2 * Nat.clog 2 u.R) := by
        rw [two_mul, pow_add]; exact Nat.mul_le_mul hcl hcl
      have h2 : (u.n * u.n).log2 ≤ 2 * Nat.clog 2 u.R :=
        (stLog2_le_clog _).trans ((Nat.clog_le_iff_le_pow (by decide)).mpr hsq)
      change (u.n * u.n).log2 + 1 ≤ 2 * (Nat.clog 2 u.R + 1); omega
    have hmul : 2 * ((u.n * u.n).log2 + 1) * (11 * u.m + 20) ≤
        60 * (u.n + u.m + 1) * logScale x := by
      calc 2 * ((u.n * u.n).log2 + 1) * (11 * u.m + 20)
          ≤ 2 * (2 * logScale x) * (15 * (u.n + u.m + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hlognn) (by omega)
        _ = 60 * (u.n + u.m + 1) * logScale x := by ring
    have htail : 10 * u.m + 40 ≤ 20 * (u.n + u.m + 1) * logScale x := by
      calc 10 * u.m + 40 ≤ 20 * (u.n + u.m + 1) * 1 := by omega
        _ ≤ 20 * (u.n + u.m + 1) * logScale x := Nat.mul_le_mul_left _ hlog1
    change stBiCheckKeepRegion.plan.cost u.toFlat ≤ _
    have hfm : u.toFlat.1.1 = u.n ∧ u.toFlat.1.2.1 = u.m := ⟨rfl, rfl⟩
    rw [hfm.1, hfm.2] at h1
    have h80 : 80 * (u.n + u.m + 1) * logScale x =
        60 * (u.n + u.m + 1) * logScale x + 20 * (u.n + u.m + 1) * logScale x := by ring
    omega
  dsimp only [stFullRegionImpl]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, VerifiedRegion.branch_cost]
  change ((parseUnifiedVertexCutRegion.plan.cost raw +
      stBiCheckKeepRegion.plan.cost (parseUnifiedVertexCut raw)) +
      (1 + if stIsBiPred (stBiCheckKeepFn (parseUnifiedVertexCut raw), xs) then
        (stBiBranchRegion P solveReg dcReg taReg).plan.cost
          (stBiCheckKeepFn (parseUnifiedVertexCut raw), xs)
      else 1 + stTrivOutFromZeroReg.plan.cost 0)) ≤ C_cost * S * L
  rw [hparse_eq]
  have hlog_L : logScale x ≤ L := by simpa using hpow 1 (by omega)
  by_cases hbi : stIsBiPred (stBiCheckKeepFn u.toFlat, xs)
  · rw [if_pos hbi]
    have hbi_eq : stBiCheckKeepFn u.toFlat = (1, u.toFlat) := Prod.ext hbi rfl
    obtain ⟨hbi_noloop, hbi_inj, hbi_sym⟩ := stBiCheckKeepFn_sound u hbi
    rw [hbi_eq]
    obtain ⟨hRS_eq, _, hlogS_le, _, hL1_le, _, hk_cap_le, _, _, hlogRdc_le, hL2_le, _,
      hlogRta_le, hL3_le⟩ := hpb x
    set d := u.toInvDegCutData
    set xD := x.toInvDegCutInput
    set xS : SpectralSolveInput := ⟨cutToSpectral d, cutToSpectral_valid xD.2⟩
    set cn := stCapNums P (u.n, u.m, u.U)
    have hcaps_eq := stCapsFn_eq_nums P (u.n, u.m, u.U)
    have hinv_eq : (unifiedBuildInvDegKeepFn u.toFlat).1 = DirectedCutData.toFlat d := by
      rw [unifiedBuildInvDegKeepFn_eq u]
    have hspec_eq :
        cutToSpectralFlat (DirectedCutData.toFlat d) = DirectedSpectralData.toFlat xS.1 :=
      cutToSpectralFlat_eq_toFlat d
    dsimp only [stBiBranchRegion]
    simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
      VerifiedRegion.action_cost]
    set caps := stCapsFn P (u.n, u.m, u.U)
    set xs1 := dcSliceBits 0 caps.1.1 xs
    set xs2 := dcSliceBits caps.1.1 caps.2.1 xs
    set xs3 := dcSliceBits (caps.1.1 + caps.2.1) caps.2.2.2 xs
    set ySolve := solveRun (DirectedSpectralData.toFlat xS.1, xs1)
    have hcaps1 : caps.1.1 = cn.L1 ∧ caps.1.2.1 = cn.k_cap ∧ caps.1.2.2 = cn.M_cap ∧
        caps.2.1 = cn.L2 ∧ caps.2.2.1 = cn.D_phi_cap ∧ caps.2.2.2 = cn.L3 := by
      rw [hcaps_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hinv_c : unifiedBuildInvDegKeepReg.plan.cost u.toFlat ≤ 9 * u.n + 12 * u.m + 40 :=
      unifiedBuildInvDegKeepReg_cost u.toFlat
    have hcs_c : cutToSpectralFlatKeepRegion.plan.cost (DirectedCutData.toFlat d) ≤
        6 * u.n + 9 * u.m + 30 := cutToSpectralFlatKeepRegion_cost (DirectedCutData.toFlat d)
    have hcap_c : (stCapsRegion P).plan.cost (u.n, u.m, u.U) ≤
        (120 + 6 * (P.d_ts + P.d_ks + P.d_ms + P.d_td + P.d_md + P.d_tt) +
          20 * (C_logRdc + C_logRta)) * (u.n + u.m + 1) * L := by
      have hc := stCapsRegion_cost P (u.n, u.m, u.U)
      dsimp only at hc
      have hRS_log : (stCapNums P (u.n, u.m, u.U)).R_S.log2 ≤ 16 * logScale x := by
        rw [hRS_eq]
        have h1 := stLog2_le_clog xS.1.R
        have h2 : Nat.clog 2 xS.1.R + 1 ≤ 16 * logScale x := hlogS_le
        omega
      have hRdc_log : (stCapNums P (u.n, u.m, u.U)).R_dc_cap.log2 ≤ C_logRdc * logScale x := by
        have h1 := stLog2_le_clog cn.R_dc_cap
        exact h1.trans (by omega)
      have hUta_log : (stCapNums P (u.n, u.m, u.U)).U_ta_cap.log2 ≤ C_logRta * logScale x := by
        have h1 := stLog2_le_clog cn.U_ta_cap
        exact h1.trans (by omega)
      have h1_SL : 1 ≤ (u.n + u.m + 1) * L := Nat.mul_pos (by omega) hL1
      have hlog_SL : logScale x ≤ (u.n + u.m + 1) * L :=
        hlog_L.trans (Nat.le_mul_of_pos_left L (by omega))
      have hdist : (120 + 6 * (P.d_ts + P.d_ks + P.d_ms + P.d_td + P.d_md + P.d_tt) +
            20 * (C_logRdc + C_logRta)) * (u.n + u.m + 1) * L =
          120 * ((u.n + u.m + 1) * L) +
          6 * (P.d_ts + P.d_ks + P.d_ms + P.d_td + P.d_md + P.d_tt) * ((u.n + u.m + 1) * L) +
          20 * C_logRdc * ((u.n + u.m + 1) * L) + 20 * C_logRta * ((u.n + u.m + 1) * L) := by ring
      rw [hdist]
      have h32 : 32 * logScale x ≤ 32 * ((u.n + u.m + 1) * L) := Nat.mul_le_mul_left 32 hlog_SL
      have hc1 : 2 * C_logRdc * logScale x ≤ 20 * C_logRdc * ((u.n + u.m + 1) * L) := by
        calc 2 * C_logRdc * logScale x ≤ 2 * C_logRdc * ((u.n + u.m + 1) * L) :=
              Nat.mul_le_mul_left _ hlog_SL
          _ ≤ 20 * C_logRdc * ((u.n + u.m + 1) * L) :=
              Nat.mul_le_mul_right _ (by omega)
      have hc2 : 2 * C_logRta * logScale x ≤ 20 * C_logRta * ((u.n + u.m + 1) * L) := by
        calc 2 * C_logRta * logScale x ≤ 2 * C_logRta * ((u.n + u.m + 1) * L) :=
              Nat.mul_le_mul_left _ hlog_SL
          _ ≤ 20 * C_logRta * ((u.n + u.m + 1) * L) :=
              Nat.mul_le_mul_right _ (by omega)
      have hc3 : 6 * (P.d_ts + P.d_ks + P.d_ms + P.d_td + P.d_md + P.d_tt) ≤
          6 * (P.d_ts + P.d_ks + P.d_ms + P.d_td + P.d_md + P.d_tt) * ((u.n + u.m + 1) * L) :=
        Nat.le_mul_of_pos_right _ h1_SL
      have h2_mul1 : 2 * (C_logRdc * logScale x) = 2 * C_logRdc * logScale x := by ring
      have h2_mul2 : 2 * (C_logRta * logScale x) = 2 * C_logRta * logScale x := by ring
      have hc4 : 80 ≤ 88 * ((u.n + u.m + 1) * L) := by omega
      omega
    have hsol_c : solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, xs1) ≤
        C_cs * (2188 + C_L1) * 16 ^ d_cs * (u.n + u.m + 1) * L := by
      have h1 := hsolve_cost xS xs1
      have hszS : PublicInput.size xS = 2187 * (u.n + u.m + 1) := cutToSpectral_size_eq xD.2
      have hlen1 : xs1.length = cn.L1 := by dsimp only [xs1]; rw [stSliceBits_length, hcaps1.1]
      have hL1_le' : cn.L1 ≤ C_L1 * (u.n + u.m + 1) * (logScale x) ^ P.d_ts := hL1_le
      have hsz_le : PublicInput.size xS + xs1.length + 1 ≤
          (2188 + C_L1) * (u.n + u.m + 1) * (logScale x) ^ P.d_ts := by
        rw [hszS, hlen1]
        have h1p : 1 ≤ (logScale x) ^ P.d_ts := Nat.one_le_pow _ _ hlog1
        have ha : 2187 * (u.n + u.m + 1) + 1 ≤ 2188 * (u.n + u.m + 1) * (logScale x) ^ P.d_ts := by
          calc 2187 * (u.n + u.m + 1) + 1 ≤ 2188 * (u.n + u.m + 1) := by omega
            _ ≤ 2188 * (u.n + u.m + 1) * (logScale x) ^ P.d_ts := Nat.le_mul_of_pos_right _ h1p
        have hdist : (2188 + C_L1) * (u.n + u.m + 1) * (logScale x) ^ P.d_ts =
            2188 * (u.n + u.m + 1) * (logScale x) ^ P.d_ts +
            C_L1 * (u.n + u.m + 1) * (logScale x) ^ P.d_ts := by ring
        omega
      calc solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, xs1)
          ≤ C_cs * ((2188 + C_L1) * (u.n + u.m + 1) * (logScale x) ^ P.d_ts) *
              (16 * logScale x) ^ d_cs :=
            h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hsz_le)
              (Nat.pow_le_pow_left hlogS_le d_cs))
        _ = C_cs * (2188 + C_L1) * 16 ^ d_cs * (u.n + u.m + 1) *
              (logScale x) ^ (P.d_ts + d_cs) := by rw [mul_pow, pow_add]; ring
        _ ≤ C_cs * (2188 + C_L1) * 16 ^ d_cs * (u.n + u.m + 1) * L :=
            Nat.mul_le_mul_left _ (hpow (P.d_ts + d_cs) (by omega))
    have hver_c : (stVerifyAndRunRegion dcReg taReg).plan.cost
        (DirectedCutData.toFlat d, ySolve, caps, xs2, xs3) ≤
        (100 + 30 * (C_k + 1) + C_23) * (u.n + u.m + 1) * L := by
      dsimp only [stVerifyAndRunRegion]
      simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.action_cost,
        VerifiedRegion.branch_cost]
      set zIn : StVerIn := (DirectedCutData.toFlat d, ySolve, caps, xs2, xs3)
      set sPre : StPreState :=
        ((ySolve.1, ySolve.2.1, (ySolve.2.2.1.getD 1 (0, 0)).1, ySolve.2.2.2.length), zIn)
      have h1_SL : 1 ≤ (u.n + u.m + 1) * L := Nat.mul_pos (by omega) hL1
      by_cases hpre : stPreCheckPred sPre
      · rw [if_pos hpre]
        have hk_le_cap : sPre.1.2.2.1 ≤ cn.k_cap := by
          have := hpre.2.2.2.2.1; simpa [sPre, zIn, hcaps1.2.1] using this
        have hnk_le : u.n * sPre.1.2.2.1 ≤ (C_k + 1) * (u.n + u.m + 1) * L := by
          have h1 : sPre.1.2.2.1 ≤ C_k * L :=
            (hk_le_cap.trans hk_cap_le).trans (Nat.mul_le_mul_left _ (hpow P.d_ks (by omega)))
          calc u.n * sPre.1.2.2.1 ≤ (u.n + u.m + 1) * (C_k * L) := Nat.mul_le_mul (by omega) h1
            _ = C_k * (u.n + u.m + 1) * L := by ring
            _ ≤ (C_k + 1) * (u.n + u.m + 1) * L :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        have hk_SL : sPre.1.2.2.1 ≤ (C_k + 1) * (u.n + u.m + 1) * L := by
          have h1 : sPre.1.2.2.1 ≤ C_k * L :=
            (hk_le_cap.trans hk_cap_le).trans (Nat.mul_le_mul_left _ (hpow P.d_ks (by omega)))
          calc sPre.1.2.2.1 ≤ C_k * L := h1
            _ ≤ (C_k + 1) * (u.n + u.m + 1) * L := by
              calc C_k * L = C_k * 1 * L := by ring
                _ ≤ (C_k + 1) * (u.n + u.m + 1) * L :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
        have hext_c :
            stExtractRegion.plan.cost sPre ≤ 10 * ((C_k + 1) * (u.n + u.m + 1) * L) + 20 := by
          have hc := stExtractRegion_cost sPre
          have hdn : sPre.2.1.1.1 = u.n := rfl
          rw [hdn] at hc; omega
        set uExt := stExtractFn sPre
        by_cases hem : stEMaxPred uExt
        · rw [if_pos hem]
          have hcn_c : stCentNormRegion.plan.cost uExt ≤
              16 * ((C_k + 1) * (u.n + u.m + 1) * L) + 35 := by
            have hc := stCentNormRegion_cost uExt
            have h1 : uExt.1.1 = sPre.1.2.2.1 := rfl
            have h2 : uExt.2.2.1.1.1 = u.n := rfl
            rw [h1, h2] at hc; omega
          set wChk := stCentNormFn uExt
          by_cases hfin : stFinalPred wChk
          · rw [if_pos hfin]
            have hvs := stVerifier_sound P u hu ySolve xs2 xs3 hpre hem hfin
            set I := dvBuildRoundCore d ySolve
            obtain ⟨hI, hflatI, hkI, hDI, hEI, hRI⟩ := hvs
            have hs23_eq : (stAssembleRoundFlat wChk, wChk.2.2.2.1.2.2.1,
                wChk.2.2.2.2.1, wChk.2.2.2.2.2) = (I.toFlat, cn.D_phi_cap, xs2, xs3) := by
              refine Prod.ext hflatI (Prod.ext ?_ (Prod.ext rfl rfl))
              exact hcaps1.2.2.2.2.1
            have hs23_c := stStage23_cost_bound P C_cd d_cd C_cta d_cta dcReg taReg
              hdc_sound hdc_cost hdc_met hta_cost C_k C_logRdc C_L2 C_logRta
              hCk hClogRdc hCL2 hClogRta x hk_cap_le hlogRdc_le hL2_le hlogRta_le
              hbi_noloop hbi_sym hbi_inj I hI rfl hkI hDI hEI hRI rfl rfl rfl rfl
              xs2 xs3 (by dsimp only [xs2]; rw [stSliceBits_length, hcaps1.2.2.2.1])
            dsimp only at hs23_c
            have hs23_L : (stStage23Region dcReg taReg).plan.cost
                (stAssembleRoundFlat wChk, wChk.2.2.2.1.2.2.1, wChk.2.2.2.2.1, wChk.2.2.2.2.2) ≤
                C_23 * (u.n + u.m + 1) * L := by
              rw [hs23_eq]
              exact hs23_c.trans (Nat.mul_le_mul_left _ (hpow d_23 (by omega)))
            have hdist : (100 + 30 * (C_k + 1) + C_23) * (u.n + u.m + 1) * L =
                100 * ((u.n + u.m + 1) * L) + 30 * ((C_k + 1) * (u.n + u.m + 1) * L) +
                C_23 * (u.n + u.m + 1) * L := by ring
            rw [hdist]; omega
          · rw [if_neg hfin]
            have hf := stFailOutFromZeroReg_cost 0
            have hdist : (100 + 30 * (C_k + 1) + C_23) * (u.n + u.m + 1) * L =
                100 * ((u.n + u.m + 1) * L) + 30 * ((C_k + 1) * (u.n + u.m + 1) * L) +
                C_23 * (u.n + u.m + 1) * L := by ring
            rw [hdist]; omega
        · rw [if_neg hem]
          have hf := stFailOutFromZeroReg_cost 0
          have hdist : (100 + 30 * (C_k + 1) + C_23) * (u.n + u.m + 1) * L =
              100 * ((u.n + u.m + 1) * L) + 30 * ((C_k + 1) * (u.n + u.m + 1) * L) +
              C_23 * (u.n + u.m + 1) * L := by ring
          rw [hdist]; omega
      · rw [if_neg hpre]
        have hf := stFailOutFromZeroReg_cost 0
        have hdist : (100 + 30 * (C_k + 1) + C_23) * (u.n + u.m + 1) * L =
            100 * ((u.n + u.m + 1) * L) + 30 * ((C_k + 1) * (u.n + u.m + 1) * L) +
            C_23 * (u.n + u.m + 1) * L := by ring
        rw [hdist]; omega
    have hL1_L : cn.L1 ≤ C_L1 * (u.n + u.m + 1) * L :=
      hL1_le.trans (Nat.mul_le_mul_left _ (hpow P.d_ts (by omega)))
    have hL2_L : cn.L2 ≤ C_L2 * (u.n + u.m + 1) * L :=
      hL2_le.trans (Nat.mul_le_mul_left _ (hpow P.d_td (by omega)))
    have hL3_L : cn.L3 ≤ C_L3 * (u.n + u.m + 1) * L :=
      hL3_le.trans (Nat.mul_le_mul_left _ (hpow (P.d_ks + P.d_tt) (by omega)))
    have hbi_L : stBiCheckKeepRegion.plan.cost u.toFlat ≤ 80 * (u.n + u.m + 1) * L :=
      hbi_c.trans (Nat.mul_le_mul_left _ hlog_L)
    have hsum_nmL : (u.n + u.m + 1) * L ≤ S * L := Nat.mul_le_mul_right L hnmS
    have hnm_L : u.n + u.m + 1 ≤ (u.n + u.m + 1) * L := Nat.le_mul_of_pos_right _ hL1
    have hfin_cost :
        parseUnifiedVertexCutRegion.plan.cost raw +
        stBiCheckKeepRegion.plan.cost u.toFlat + 1 +
        (1 + unifiedBuildInvDegKeepReg.plan.cost u.toFlat + 1 +
         cutToSpectralFlatKeepRegion.plan.cost (DirectedCutData.toFlat d) + 1 +
         (stCapsRegion P).plan.cost (u.n, u.m, u.U) + 1 +
         (3 * caps.1.1 + 4) + 1 + (3 * caps.2.1 + 4) + 1 + (3 * caps.2.2.2 + 4) + 1 +
         solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, xs1) + 1 +
         (stVerifyAndRunRegion dcReg taReg).plan.cost
           (DirectedCutData.toFlat d, ySolve, caps, xs2, xs3)) ≤
        C_cost * (u.n + u.m + 1) * L := by
      have hdist : C_cost * (u.n + u.m + 1) * L =
          230 * ((u.n + u.m + 1) * L) +
          (120 + 6 * (P.d_ts + P.d_ks + P.d_ms + P.d_td + P.d_md + P.d_tt) +
            20 * (C_logRdc + C_logRta)) * (u.n + u.m + 1) * L +
          3 * (C_L1 * (u.n + u.m + 1) * L) +
          3 * (C_L2 * (u.n + u.m + 1) * L) +
          3 * (C_L3 * (u.n + u.m + 1) * L) +
          C_cs * (2188 + C_L1) * 16 ^ d_cs * (u.n + u.m + 1) * L +
          (100 + 30 * (C_k + 1) + C_23) * (u.n + u.m + 1) * L := by
        dsimp only [C_cost]; ring
      rw [hdist]
      have h80_eq : 80 * (u.n + u.m + 1) * L = 80 * ((u.n + u.m + 1) * L) := by ring
      have h1_SL : 1 ≤ (u.n + u.m + 1) * L := Nat.mul_pos (by omega) hL1
      have hsmall : parseUnifiedVertexCutRegion.plan.cost raw +
          stBiCheckKeepRegion.plan.cost u.toFlat +
          unifiedBuildInvDegKeepReg.plan.cost u.toFlat +
          cutToSpectralFlatKeepRegion.plan.cost (DirectedCutData.toFlat d) + 21 ≤
          230 * ((u.n + u.m + 1) * L) := by omega
      rw [hcaps1.1, hcaps1.2.2.2.1, hcaps1.2.2.2.2.2]
      omega
    have hinv_snd : (unifiedBuildInvDegKeepFn u.toFlat).2 = u.toFlat := by
      rw [unifiedBuildInvDegKeepFn_eq u]
    have hgoal_le : C_cost * (u.n + u.m + 1) * L ≤ C_cost * S * L := by
      calc C_cost * (u.n + u.m + 1) * L = C_cost * ((u.n + u.m + 1) * L) := by ring
        _ ≤ C_cost * (S * L) := Nat.mul_le_mul_left C_cost hsum_nmL
        _ = C_cost * S * L := by ring
    have htotal := hfin_cost.trans hgoal_le
    have huf_hdr : (u.toFlat.1.1, u.toFlat.1.2.1, u.toFlat.1.2.2.1) = (u.n, u.m, u.U) := rfl
    have hslice_c : ∀ (off len : ℕ), stSliceReg.plan.cost ((off, len), xs) = 3 * len + 4 :=
      fun _ _ => rfl
    rw [hinv_eq, hinv_snd, hspec_eq, huf_hdr]
    simp only [hslice_c]
    exact (by omega : parseUnifiedVertexCutRegion.plan.cost raw +
        stBiCheckKeepRegion.plan.cost u.toFlat +
        (1 + (1 + unifiedBuildInvDegKeepReg.plan.cost u.toFlat + 1 +
          cutToSpectralFlatKeepRegion.plan.cost (DirectedCutData.toFlat d) + 1 +
          (stCapsRegion P).plan.cost (u.n, u.m, u.U) + 1 +
          (3 * caps.1.1 + 4) + 1 + (3 * caps.2.1 + 4) + 1 + (3 * caps.2.2.2 + 4) + 1 +
          solveReg.plan.cost (DirectedSpectralData.toFlat xS.1, xs1) + 1 +
          (stVerifyAndRunRegion dcReg taReg).plan.cost
            (DirectedCutData.toFlat d, ySolve, caps, xs2, xs3))) ≤ C_cost * S * L)
  · rw [if_neg hbi]
    have htriv := stTrivOutFromZeroReg_cost 0
    have hbi_L : stBiCheckKeepRegion.plan.cost u.toFlat ≤ 80 * (u.n + u.m + 1) * L :=
      hbi_c.trans (Nat.mul_le_mul_left _ hlog_L)
    have h1_SL : 1 ≤ S * L := Nat.mul_pos (by omega) hL1
    have hdist : C_cost * S * L =
        450 * (S * L) +
        (6 * (P.d_ts + P.d_ks + P.d_ms + P.d_td + P.d_md + P.d_tt) +
          3 * (C_L1 + C_L2 + C_L3) + 20 * (C_logRdc + C_logRta) +
          C_cs * (2188 + C_L1) * 16 ^ d_cs + 30 * (C_k + 1) + C_23) * (S * L) := by
      dsimp only [C_cost]; ring
    rw [hdist]
    have h80 : 80 * (u.n + u.m + 1) * L ≤ 80 * (S * L) := by
      calc 80 * (u.n + u.m + 1) * L = 80 * ((u.n + u.m + 1) * L) := by ring
        _ ≤ 80 * (S * L) := Nat.mul_le_mul_left 80 (Nat.mul_le_mul_right L hnmS)
    omega

end CompiledTaPipeline

/-! ### Stage 4.4: Public `TaCutAccepts` & End-to-End `tSpectralTaCut` -/

/-- Acceptance specification for the parameter-free genuine `Õ(n + m)` Word-RAM
`T_a`-rounded spectral vertex-cut algorithm `tSpectralTaCut`.

On any bidirected `UnifiedVertexCutInput` representing a simple graph `Γ`, for EVERY `β > 0`
such that `(Γ, d_ℓ)` admits a weak-diameter `β`-separating decomposition at scale `1/10`
for all vertex weights `ℓ ≥ 0`, `tSpectralTaCut` outputs a `((3 / 838860800))`-balanced cut `S`
(and component separator) with ZERO `√(log m)` factor:
`|∂⁺(S)| ≤ 1400000 · max(β, 1) · √((γ_{5/3}(Γ, π_unif, c_invDeg) + δEff) · (m + n))
          + 600000 · max(β, 1) · δEff`. -/
def TaCutAccepts (x : UnifiedVertexCutInput) (y : Output) : Prop :=
  let u := x.1
  let G := u.toDigraph
  let d := u.toInvDegCutData
  let hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
  let S := Output.cutSet (n := u.n) y
  let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
  ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
    ∀ (β : ℝ), 0 < β →
      (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
        HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) →
      let B := 1400000 * max β 1 *
          Real.sqrt ((d.targetGamma hd + u.δEff) * ((u.m : ℝ) + (u.n : ℝ))) +
        600000 * max β 1 * u.δEff
      y.2.2.1.length = u.n ∧
      3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
      ((G.outBoundary S).card : ℝ) ≤ B ∧
      HasComponentSeparator Γ π B (1 - 3 / 838860800)

/-- Pure real-number constant-folding for `TaCutAccepts` (isolated from RAM terms for speed). -/
private theorem stCutBound_algebra (bStar β γ δEff mn sum_ell : ℝ)
    (hmb_le : max bStar 1 ≤ (101 / 100 : ℝ) * max β 1)
    (hdel_nn : 0 ≤ δEff) (hgam_nn : 0 ≤ γ) (_hmn_nn : 0 ≤ mn)
    (hsum_ell : sum_ell ≤ Real.sqrt (6 * (γ + δEff)) * Real.sqrt mn + δEff) :
    18000 * max bStar 1 * Real.sqrt (2560 / 3 : ℝ) * sum_ell + 2 * δEff ≤
      1400000 * max β 1 * Real.sqrt ((γ + δEff) * mn) + 600000 * max β 1 * δEff := by
  have hmb_nn : (0 : ℝ) ≤ max bStar 1 := le_trans zero_le_one (le_max_right _ _)
  have hβ1 : (1 : ℝ) ≤ max β 1 := le_max_right _ _
  have hsq5120 : Real.sqrt (2560 / 3 : ℝ) * Real.sqrt 6 ≤ 72 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2560 / 3)]
    calc Real.sqrt (2560 / 3 * 6) ≤ Real.sqrt (72 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 72 := Real.sqrt_sq (by norm_num)
  have hsq853 : Real.sqrt (2560 / 3 : ℝ) ≤ 30 := by
    calc Real.sqrt (2560 / 3) ≤ Real.sqrt (30 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 30 := Real.sqrt_sq (by norm_num)
  have hsum_step :
      Real.sqrt (2560 / 3 : ℝ) * sum_ell ≤
        72 * Real.sqrt ((γ + δEff) * mn) + 30 * δEff := by
    have h1 := mul_le_mul_of_nonneg_left hsum_ell (Real.sqrt_nonneg (2560 / 3 : ℝ))
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), mul_assoc (Real.sqrt 6),
      ← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ γ + δEff)] at h1
    have h2 : Real.sqrt (2560 / 3 : ℝ) * (Real.sqrt 6 * Real.sqrt ((γ + δEff) * mn)) =
        (Real.sqrt (2560 / 3 : ℝ) * Real.sqrt 6) * Real.sqrt ((γ + δEff) * mn) := by ring
    have h3 := mul_le_mul_of_nonneg_right hsq5120 (Real.sqrt_nonneg ((γ + δEff) * mn))
    have h4 := mul_le_mul_of_nonneg_right hsq853 hdel_nn
    linarith
  have hprod := mul_le_mul_of_nonneg_left hsum_step
    (by linarith : (0 : ℝ) ≤ 18000 * max bStar 1)
  have hsr := Real.sqrt_nonneg ((γ + δEff) * mn)
  have hterm1 : 18000 * max bStar 1 * (72 * Real.sqrt ((γ + δEff) * mn)) ≤
      1400000 * max β 1 * Real.sqrt ((γ + δEff) * mn) := by nlinarith
  have hterm2 : 18000 * max bStar 1 * (30 * δEff) + 2 * δEff ≤
      600000 * max β 1 * δEff := by nlinarith
  linarith

/-- Stage 1 deterministic reduction: when `y1` passes spectral acceptance and cap bounds,
the verifier passes cleanly and reduces `stVerifyAndRunFn` to `stStage23Fn`. -/
theorem stStage1_reduce (P : StParams)
    (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (taRun : TaRoundFlat × List ℕ → Output)
    (x : UnifiedVertexCutInput) (y1 : Output)
    (hf1 : y1.1 = 1)
    (hacc1 : SpectralSolveInput.accepts
      ⟨cutToSpectral x.1.toInvDegCutData,
        cutToSpectral_valid (UnifiedVertexCutData.toInvDegCutData_valid x.2)⟩ y1)
    (hmet1 : inputMetric y1 ≤ (stCapNums P (x.1.n, x.1.m, x.1.U)).M_cap)
    (hdim1 : Output.embedDim y1 ≤ (stCapNums P (x.1.n, x.1.m, x.1.U)).k_cap) :
    let u := x.1
    let d := u.toInvDegCutData
    let cn := stCapNums P (u.n, u.m, u.U)
    let I := dvBuildRoundCore d y1
    I.Valid ∧ I.k ≤ cn.k_cap ∧ I.embedDen ≤ cn.M_cap ∧ I.embedMax ≤ cn.M_cap ∧
    I.R ≤ cn.R_I ∧
    (∀ xs2 xs3 : List ℕ,
      stVerifyAndRunFn dcRun taRun
        (DirectedCutData.toFlat d, y1, stCapsFn P (u.n, u.m, u.U), xs2, xs3) =
      stStage23Fn dcRun taRun (I.toFlat, cn.D_phi_cap, xs2, xs3)) := by
  set u := x.1; have hu := x.2; set d := u.toInvDegCutData; set cn := stCapNums P (u.n, u.m, u.U)
  have hcomp0 := stVerifier_complete P u hu y1 [] [] hf1 hacc1 hmet1 hdim1
  have hvs0 := stVerifier_sound P u hu y1 [] [] hcomp0.1 hcomp0.2.1 hcomp0.2.2
  refine ⟨hvs0.1, hvs0.2.2.1, hvs0.2.2.2.1, hvs0.2.2.2.2.1, hvs0.2.2.2.2.2, fun xs2 xs3 => ?_⟩
  have hc' := stVerifier_complete P u hu y1 xs2 xs3 hf1 hacc1 hmet1 hdim1
  have hvs' := stVerifier_sound P u hu y1 xs2 xs3 hc'.1 hc'.2.1 hc'.2.2
  unfold stVerifyAndRunFn; dsimp only
  rw [if_pos hc'.1, if_pos hc'.2.1, if_pos hc'.2.2]
  have hDphi : (stCapsFn P (u.n, u.m, u.U)).2.2.1 = cn.D_phi_cap := by
    rw [stCapsFn_eq_nums]
  have hflat' := hvs'.2.1
  dsimp only [stCentNormFn, stExtractFn] at hflat' ⊢
  rw [hflat', hDphi]

/-- Helper bounding `embedCost (roundScaledEmbed I)` directly from Stage 1 acceptance. -/
theorem stEmbedCost_roundScaled_le (u : UnifiedVertexCutData) (hu : u.Valid)
    (y1 : Output)
    (hacc1 : SpectralSolveInput.accepts
      ⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ y1)
    (hI : (dvBuildRoundCore u.toInvDegCutData y1).Valid) :
    let d := u.toInvDegCutData
    let hd := UnifiedVertexCutData.toInvDegCutData_valid hu
    embedCost d.toDigraph (d.toCapacities hd) (roundScaledEmbed (dvBuildRoundCore d y1)) ≤
      (3 / 2 : ℝ) * d.targetGamma hd + u.δEff := by
  set d := u.toInvDegCutData
  set hd := UnifiedVertexCutData.toInvDegCutData_valid hu
  set I := dvBuildRoundCore d y1
  have hns := roundComputeNorm_spec I hI
  have h1 : embedCost d.toDigraph (d.toCapacities hd) (roundScaledEmbed I) ≤
      embedCost d.toDigraph (d.toCapacities hd) (normalizeEmbed (d.toMeasure hd) I.toEmbedding) :=
    hns.2.2.2.2.2.2.2.2.2.2.2.2
  have h2 : embedCost d.toDigraph (d.toCapacities hd)
      (normalizeEmbed (d.toMeasure hd) I.toEmbedding) ≤
      (1 + (cutToSpectral d).ε) * (cutToSpectral d).targetGamma (cutToSpectral_valid hd) +
      (cutToSpectral d).δ := by
    have ha := hacc1.2.2.2.2.2.2.2.1.trans hacc1.2.2.2.2.2.2.2.2
    rw [cutToSpectral_measure_eq hd, cutToSpectral_capacities_eq hd] at ha
    have hemb := dvBuildRoundCore_toEmbedding d y1
    change embedCost d.toDigraph (d.toCapacities hd)
      (normalizeEmbed (d.toMeasure hd) (Output.embedding (n := d.n)
        (k := Output.embedDim y1) y1)) ≤ _ at ha
    rw [← hemb] at ha; exact ha
  rw [cutToSpectral_eps_eq hd, cutToSpectral_targetGamma_eq hd] at h2
  have hdelS_le : (cutToSpectral d).δ ≤ u.δEff := by
    have hsc_ge : 1 ≤ cutToSpectralScale d := by
      have hsc2 : 2 ≤ cutToSpectralScale d := cutToSpectralScale_ge_two hd
      omega
    have hd_del : d.δ = u.δEff := by
      unfold DirectedCutData.δ UnifiedVertexCutData.δEff
      change ((u.delta * u.n : ℕ) : ℝ) / ((u.n * u.K : ℕ) : ℝ) = (u.delta : ℝ) / (u.K : ℝ)
      push_cast
      have hn_ne : (u.n : ℝ) ≠ 0 := by
        exact_mod_cast (by have := hu.n_ge_two; omega : u.n ≠ 0)
      field_simp [hn_ne]
    rw [← hd_del]
    unfold DirectedSpectralData.δ DirectedCutData.δ cutToSpectral; dsimp only
    have hdU_pos : (0 : ℝ) < (d.U : ℝ) := by exact_mod_cast hd.U_pos
    have hmul_ge : (d.U : ℝ) ≤ (d.U : ℝ) * (cutToSpectralScale d : ℝ) := by
      have h1 : (1 : ℝ) ≤ (cutToSpectralScale d : ℝ) := by exact_mod_cast hsc_ge
      nlinarith
    have hdel1 : (1 : ℝ) ≤ (d.delta : ℝ) := by exact_mod_cast hd.delta_pos
    push_cast
    calc (1 : ℝ) / ((d.U : ℝ) * (cutToSpectralScale d : ℝ))
        ≤ (1 : ℝ) / (d.U : ℝ) := div_le_div_of_nonneg_left zero_le_one hdU_pos hmul_ge
      _ ≤ (d.delta : ℝ) / (d.U : ℝ) := div_le_div_of_nonneg_right hdel1 (le_of_lt hdU_pos)
  linarith

/-- End-to-end 3-stage adaptive Monte Carlo risk bound for `stFullRunFn` on
`UnifiedVertexCutInput`. -/
private theorem stFull_risk_bound (a : ℕ) (P : StParams)
    (solveRun : DirectedSpectralFlat × List ℕ → Output)
    (dcRun : DualCertFlat × List ℕ → DualCertOut)
    (taRun : TaRoundFlat × List ℕ → Output)
    (hSolve_met : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      inputMetric (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        P.C_ms * (inputMetric (DirectedSpectralData.toFlat xS.1) +
          inputMetric xs + PublicInput.R xS + 2) ^ P.d_ms)
    (hSolve_dim : ∀ (xS : SpectralSolveInput) (xs : List ℕ),
      Output.embedDim (solveRun (DirectedSpectralData.toFlat xS.1, xs)) ≤
        P.C_ks * (xS.1.U / xS.1.eps + 1) ^ P.d_ks * (logScale xS) ^ P.d_ks)
    (hSolve_risk : ∀ (xS : SpectralSolveInput) (N : ℕ),
      P.C_ts * PublicInput.size xS * (logScale xS) ^ P.d_ts ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R xS : ℝ) ^ (a + 2) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            let y := solveRun (DirectedSpectralData.toFlat xS.1, bs.map fun b => if b then 1 else 0)
            y.1 = 1 ∧ SpectralSolveInput.accepts xS y)
    (hDc_sound : ∀ (dc : DualCertData) (hdc : dc.Valid) (xs : List ℕ),
      (dcRun (dc.toFlat, xs)).1.1 = 1 → dc.Accepts hdc (dcRun (dc.toFlat, xs)))
    (hDc_met : ∀ (dc : DualCertData) (_ : dc.Valid) (xs : List ℕ),
      inputMetric (dcRun (dc.toFlat, xs)) ≤ P.C_md * (dc.R + 2) ^ P.d_md)
    (hDc_risk : ∀ (dc : DualCertData) (_ : dc.Valid) (N : ℕ),
      P.C_td * (dc.d.n + dc.d.m + 1) * (Nat.clog 2 dc.R + 1) ^ P.d_td ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (dc.R : ℝ) ^ (a + 2) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            (dcRun (dc.toFlat, bs.map fun b => if b then 1 else 0)).1.1 = 1)
    (hTa_flag : ∀ (ta : TaRoundData) (_ : ta.Valid) (xs : List ℕ),
      (taRun (ta.toFlat, xs)).1 = 1)
    (hTa_risk : ∀ (ta : TaRoundData) (hta : ta.Valid) (β : ℝ), 0 < β →
      HasWeakDiamSeparatingDecomp ta.toSimpleGraph ta.ellReal (1 / 10) β →
      ∀ (N : ℕ), P.C_tt * (ta.n + ta.m + 1) * (ta.k + 1) * (Nat.clog 2 ta.R + 1) ^ P.d_tt ≤ N →
        ∃ bad : List Bool → Prop,
          (tapeFraction N bad : ℝ) ≤ 1 / (ta.R : ℝ) ^ (a + 2) ∧
          ∀ bs : List Bool, bs.length = N → ¬ bad bs →
            TaRoundInput.AcceptsCut ⟨ta, hta⟩
              (18000 * max β 1 * Real.sqrt ta.kappaReal * (∑ v : Fin ta.n, ta.ellReal v) +
                2 * ta.deltaReal)
              (taRun (ta.toFlat, bs.map fun b => if b then 1 else 0)))
    (u : UnifiedVertexCutData) (hu : u.Valid) (N : ℕ)
    (hL123_le : (stCapNums P (u.n, u.m, u.U)).L1 +
      (stCapNums P (u.n, u.m, u.U)).L2 + (stCapNums P (u.n, u.m, u.U)).L3 ≤ N)
    (hRu_le_RS : u.R ≤ (cutToSpectral u.toInvDegCutData).R)
    (hL1_eq : (stCapNums P (u.n, u.m, u.U)).L1 =
      P.C_ts * PublicInput.size (⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput) *
        (logScale (⟨cutToSpectral u.toInvDegCutData,
          cutToSpectral_valid
            (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput)) ^ P.d_ts)
    (hk_ge : P.C_ks * ((⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid
          (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput).1.U /
      (⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid
          (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ :
        SpectralSolveInput).1.eps + 1) ^ P.d_ks *
      (logScale (⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid
          (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput)) ^ P.d_ks ≤
      (stCapNums P (u.n, u.m, u.U)).k_cap)
    (hM_ge : ∀ xs : List ℕ,
      P.C_ms * (inputMetric (DirectedSpectralData.toFlat (⟨cutToSpectral u.toInvDegCutData,
        cutToSpectral_valid
          (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput).1) +
        inputMetric (dcSliceBits 0 (stCapNums P (u.n, u.m, u.U)).L1 xs) +
        PublicInput.R (⟨cutToSpectral u.toInvDegCutData,
          cutToSpectral_valid
            (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩ : SpectralSolveInput) + 2) ^ P.d_ms ≤
      (stCapNums P (u.n, u.m, u.U)).M_cap) :
    ∃ bad : List Bool → Prop,
      (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R (⟨u, hu⟩ : UnifiedVertexCutInput) : ℝ) ^ a ∧
      ∀ bs : List Bool, bs.length = N → ¬ bad bs →
        let y := stFullRunFn P solveRun dcRun taRun
          (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (⟨u, hu⟩ : UnifiedVertexCutInput)),
            bs.map fun b => if b then 1 else 0)
        y.1 = 1 ∧ TaCutAccepts ⟨u, hu⟩ y := by
  classical
  set d := u.toInvDegCutData
  set hd := UnifiedVertexCutData.toInvDegCutData_valid hu
  let xS : SpectralSolveInput :=
    ⟨cutToSpectral u.toInvDegCutData,
      cutToSpectral_valid (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩
  let cn := stCapNums P (u.n, u.m, u.U)
  have hR_ge8 : 8 ≤ u.R := by
    have : 2 ≤ u.n := hu.n_ge_two; have : 1 ≤ u.U := hu.U_pos
    unfold UnifiedVertexCutData.R; omega
  have hR_pos : (0 : ℝ) < (u.R : ℝ) := by exact_mod_cast (by omega : 0 < u.R)
  have h3_div : 1 / (u.R : ℝ) ^ (a + 2) + 1 / (u.R : ℝ) ^ (a + 2) + 1 / (u.R : ℝ) ^ (a + 2) ≤
      1 / (u.R : ℝ) ^ a := by
    have hsq : (3 : ℝ) ≤ (u.R : ℝ) ^ 2 := by
      have h8 : (8 : ℝ) ≤ (u.R : ℝ) := by exact_mod_cast hR_ge8
      nlinarith
    have hpow_pos : (0 : ℝ) < (u.R : ℝ) ^ a := pow_pos hR_pos a
    have hpow2 : (u.R : ℝ) ^ (a + 2) = (u.R : ℝ) ^ a * (u.R : ℝ) ^ 2 := pow_add _ a 2
    rw [hpow2]
    have hsum : 1 / ((u.R : ℝ) ^ a * (u.R : ℝ) ^ 2) +
        1 / ((u.R : ℝ) ^ a * (u.R : ℝ) ^ 2) + 1 / ((u.R : ℝ) ^ a * (u.R : ℝ) ^ 2) =
        3 / ((u.R : ℝ) ^ a * (u.R : ℝ) ^ 2) := by ring
    rw [hsum, div_le_div_iff₀ (mul_pos hpow_pos (pow_pos hR_pos 2)) hpow_pos]
    nlinarith
  by_cases hbi_ex : ∃ Γ : SimpleGraph (Fin u.n), IsBidirectedOf u.toDigraph Γ
  · obtain ⟨Γ, hbiΓ⟩ := hbi_ex
    have hbi_eq : stBiCheckKeepFn u.toFlat = (1, u.toFlat) :=
      Prod.ext (stBiCheckKeepFn_complete u hbiΓ) rfl
    obtain ⟨bad1, hfrac1, hok1⟩ := hSolve_risk xS cn.L1 (le_of_eq hL1_eq.symm)
    have hfrac1' : (tapeFraction cn.L1 bad1 : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) :=
      hfrac1.trans (one_div_le_one_div_of_le (pow_pos hR_pos _)
        (pow_le_pow_left₀ (le_of_lt hR_pos) (by exact_mod_cast hRu_le_RS) _))
    let y1Of : List Bool → Output := fun bs1 =>
      solveRun (DirectedSpectralData.toFlat (cutToSpectral u.toInvDegCutData),
        bs1.map fun b => if b then 1 else 0)
    have hstage1 : ∀ bs1 : List Bool, bs1.length = cn.L1 → ¬ bad1 bs1 →
        let y1 := y1Of bs1
        let I := dvBuildRoundCore d y1
        y1.1 = 1 ∧ SpectralSolveInput.accepts xS y1 ∧
        I.Valid ∧ I.k ≤ cn.k_cap ∧ I.embedDen ≤ cn.M_cap ∧ I.embedMax ≤ cn.M_cap ∧
        I.R ≤ cn.R_I ∧
        (∀ xs2 xs3 : List ℕ,
          stVerifyAndRunFn dcRun taRun
            (DirectedCutData.toFlat d, y1, stCapsFn P (u.n, u.m, u.U), xs2, xs3) =
          stStage23Fn dcRun taRun (I.toFlat, cn.D_phi_cap, xs2, xs3)) := by
      intro bs1 hlen1 hnb1
      have ⟨hf1, hacc1⟩ := hok1 bs1 hlen1 hnb1
      have hxs1_eq : (bs1.map fun b => if b then 1 else 0) =
          dcSliceBits 0 (stCapNums P (u.n, u.m, u.U)).L1 (bs1.map fun b => if b then 1 else 0) := by
        have hlen1' : bs1.length = (stCapNums P (u.n, u.m, u.U)).L1 := hlen1
        have h1 := stSliceBits_of_bools 0 (stCapNums P (u.n, u.m, u.U)).L1 bs1 (by omega)
        rw [List.drop_zero, List.take_of_length_le (by omega)] at h1
        exact h1.symm
      have hmet1 : inputMetric (y1Of bs1) ≤ (stCapNums P (u.n, u.m, u.U)).M_cap := by
        have h1 := hSolve_met ⟨cutToSpectral u.toInvDegCutData,
          cutToSpectral_valid (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩
          (bs1.map fun b => if b then 1 else 0)
        have hM' := hM_ge (bs1.map fun b => if b then 1 else 0)
        rw [← hxs1_eq] at hM'
        exact h1.trans hM'
      have hdim1 : Output.embedDim (y1Of bs1) ≤ (stCapNums P (u.n, u.m, u.U)).k_cap :=
        (hSolve_dim ⟨cutToSpectral u.toInvDegCutData,
          cutToSpectral_valid (UnifiedVertexCutData.toInvDegCutData_valid hu)⟩
          (bs1.map fun b => if b then 1 else 0)).trans hk_ge
      have hred := stStage1_reduce P dcRun taRun ⟨u, hu⟩ (y1Of bs1) hf1 hacc1 hmet1 hdim1
      exact ⟨hf1, hacc1, hred⟩
    have hstage2 : ∀ bs1 : List Bool, bs1.length = cn.L1 → ¬ bad1 bs1 →
        ∃ bad2 : List Bool → Prop,
          (tapeFraction cn.L2 bad2 : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) ∧
          ∀ bs2 : List Bool, bs2.length = cn.L2 → ¬ bad2 bs2 →
            let I := dvBuildRoundCore d (y1Of bs1)
            let built := stBuildDualCertFn I.toFlat
            let out2 := dcRun (built.2, bs2.map fun b => if b then 1 else 0)
            stDcGatePred ((built.1, out2), (cn.D_phi_cap, [])) ∧
            ∃ (ta : TaRoundData) (hta : ta.Valid) (htan : ta.n = u.n) (htam : ta.m = u.m),
              ta.k = I.k ∧
              (∀ e : Fin ta.m, (ta.tail e).val = (u.tail (e.cast htam)).val ∧
                (ta.head e).val = (u.head (e.cast htam)).val) ∧
              stBuildTaFlatFn (built.1, out2) = ta.toFlat ∧
              ta.kappaReal = 2560 / 3 ∧ ta.deltaReal = u.δEff ∧
              u.R ≤ ta.R ∧ ta.R ≤ cn.U_ta_cap ∧
              (∑ v : Fin ta.n, ta.ellReal v) ≤
                Real.sqrt (6 * (d.targetGamma hd + u.δEff)) * Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) +
                  u.δEff := by
      intro bs1 hlen1 hnb1
      obtain ⟨_, hacc1, hI, hkI, hDI, hEI, hRI, _⟩ := hstage1 bs1 hlen1 hnb1
      set I := dvBuildRoundCore d (y1Of bs1)
      obtain ⟨wVal, hdc, hbuilt2, hbuilt1_w, hell_eq, hwMax, _, _, _, hRdc_ge, hRdc_le⟩ :=
        stBuildDualCert_spec P u hu I hI rfl hkI hDI hEI hRI rfl rfl
      let dc : DualCertData := ⟨I.d,
        I.embedDen * (roundComputeNorm I.toFlat).1.2.2.2.2.1 *
          (I.embedDen * (roundComputeNorm I.toFlat).1.2.2.2.2.1),
        wVal, I.deltaNum, I.deltaDen⟩
      have hneed2 : P.C_td * (dc.d.n + dc.d.m + 1) * (Nat.clog 2 dc.R + 1) ^ P.d_td ≤ cn.L2 := by
        rw [stCapNums_L2 P (u.n, u.m, u.U)]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.clog_mono_right 2 hRdc_le) 1) P.d_td)
      obtain ⟨bad2, hfrac2, hok2⟩ := hDc_risk dc hdc cn.L2 hneed2
      have hfrac2' : (tapeFraction cn.L2 bad2 : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) :=
        hfrac2.trans (one_div_le_one_div_of_le (pow_pos hR_pos _)
          (pow_le_pow_left₀ (le_of_lt hR_pos) (by exact_mod_cast hRdc_ge) _))
      refine ⟨bad2, hfrac2', fun bs2 hlen2 hnb2 => ?_⟩
      have hf2 : (dcRun (dc.toFlat, bs2.map fun b => if b then 1 else 0)).1.1 = 1 :=
        hok2 bs2 hlen2 hnb2
      have hacc2 := hDc_sound dc hdc (bs2.map fun b => if b then 1 else 0) hf2
      have hmet2 : inputMetric (dcRun (dc.toFlat, bs2.map fun b => if b then 1 else 0)) ≤
          cn.D_phi_cap := by
        refine (hDc_met dc hdc (bs2.map fun b => if b then 1 else 0)).trans ?_
        rw [stCapNums_Dphi P (u.n, u.m, u.U)]
        have hRdc_le' : dc.R ≤ (stCapNums P (u.n, u.m, u.U)).R_dc_cap := hRdc_le
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) P.d_md)
      have hgate2 : stDcGatePred
          (((stBuildDualCertFn I.toFlat).1, dcRun (dc.toFlat, bs2.map fun b => if b then 1 else 0)),
            (cn.D_phi_cap, [])) :=
        ⟨hf2, hacc2.1, (stDualCertOut_mem_le_inputMetric _).1.trans hmet2,
          hacc2.2.1, hacc2.2.2.1⟩
      obtain ⟨ta, hta, htan, htam, htak, hth, hta_flat, hkap, hdel, htaR_ge, htaR_le, hsum_ell0⟩ :=
        stBuildTaFlat_spec P u hu
          (fun e => Γ.ne_of_adj (hbiΓ.adj_of_arc e))
          (fun e => hbiΓ.exists_arc (u.head e) (u.tail e) (hbiΓ.adj_of_arc e).symm)
          hbiΓ.injective I hI rfl hkI hDI hEI hRI
          rfl rfl rfl rfl wVal hdc hbuilt1_w hell_eq hwMax _ hgate2 hacc2 hmet2
      have hcost_fT := stEmbedCost_roundScaled_le u hu (y1Of bs1) hacc1 hI
      have hsum_ell : (∑ v : Fin ta.n, ta.ellReal v) ≤
          Real.sqrt (6 * (d.targetGamma hd + u.δEff)) * Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) +
            u.δEff := by
        have hle_in : 2 * (2 * embedCost d.toDigraph (d.toCapacities hd) (roundScaledEmbed I) +
            u.δEff) ≤ 6 * (d.targetGamma hd + u.δEff) := by linarith
        have hsq_le := Real.sqrt_le_sqrt hle_in
        have hmul := mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg ((u.m : ℝ) + (u.n : ℝ)))
        change (∑ v : Fin ta.n, ta.ellReal v) ≤
          Real.sqrt (2 * (2 * embedCost d.toDigraph (d.toCapacities hd) (roundScaledEmbed I) +
            u.δEff)) *
            Real.sqrt ((u.m : ℝ) + (u.n : ℝ)) + u.δEff at hsum_ell0
        linarith
      dsimp only; rw [hbuilt2]
      exact ⟨hgate2, ta, hta, htan, htam, htak, hth, hta_flat, hkap, hdel,
        htaR_ge, htaR_le, hsum_ell⟩
    let bad2Of : List Bool → List Bool → Prop := fun bs1 =>
      if h : bs1.length = cn.L1 ∧ ¬ bad1 bs1 then Classical.choose (hstage2 bs1 h.1 h.2)
      else fun _ => False
    have hbad2_frac : ∀ bs1 : List Bool, bs1.length = cn.L1 → ¬ bad1 bs1 →
        (tapeFraction cn.L2 (bad2Of bs1) : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) := by
      intro bs1 h1 h2
      dsimp only [bad2Of]; rw [dif_pos ⟨h1, h2⟩]
      exact (Classical.choose_spec (hstage2 bs1 h1 h2)).1
    have hstage3 : ∀ bs1 bs2 : List Bool, bs1.length = cn.L1 → bs2.length = cn.L2 →
        ¬ bad1 bs1 → ¬ bad2Of bs1 bs2 →
        ∃ bad3 : List Bool → Prop,
          (tapeFraction cn.L3 bad3 : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) ∧
          ∀ bs3 : List Bool, bs3.length = cn.L3 → ¬ bad3 bs3 →
            let I := dvBuildRoundCore d (y1Of bs1)
            let built := stBuildDualCertFn I.toFlat
            let out2 := dcRun (built.2, bs2.map fun b => if b then 1 else 0)
            let out3 := taRun (stBuildTaFlatFn (built.1, out2), bs3.map fun b => if b then 1 else 0)
            out3.1 = 1 ∧ TaCutAccepts ⟨u, hu⟩ out3 := by
      intro bs1 bs2 hlen1 hlen2 hnb1 hnb2
      have hnb2' : ¬ Classical.choose (hstage2 bs1 hlen1 hnb1) bs2 := by
        dsimp only [bad2Of] at hnb2; rw [dif_pos ⟨hlen1, hnb1⟩] at hnb2; exact hnb2
      have hs1 := hstage1 bs1 hlen1 hnb1
      have hs2 := (Classical.choose_spec (hstage2 bs1 hlen1 hnb1)).2 bs2 hlen2 hnb2'
      obtain ⟨_, ta, hta, htan, htam, htak, hth, hta_flat, hkap, hdel,
        htaR_ge, htaR_le, hsum_ell⟩ := hs2
      have hneed3 : P.C_tt * (ta.n + ta.m + 1) * (ta.k + 1) *
          (Nat.clog 2 ta.R + 1) ^ P.d_tt ≤ cn.L3 := by
        rw [stCapNums_L3 P (u.n, u.m, u.U), htan, htam, htak]
        have hkI : (dvBuildRoundCore d (y1Of bs1)).k ≤ (stCapNums P (u.n, u.m, u.U)).k_cap :=
          hs1.2.2.2.1
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
          (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.clog_mono_right 2 htaR_le) 1) P.d_tt)
      let S_ta : Set ℝ :=
        { β : ℝ | 0 < β ∧ HasWeakDiamSeparatingDecomp ta.toSimpleGraph ta.ellReal (1 / 10) β }
      by_cases hne : S_ta.Nonempty
      · obtain ⟨bStar, ⟨hbStar_pos, hbStar_sep⟩, hbStar_opt⟩ :=
          stNearInf S_ta hne (fun _ hb => hb.1)
        obtain ⟨bad3, hfrac3, hok3⟩ := hTa_risk ta hta bStar hbStar_pos hbStar_sep cn.L3 hneed3
        have hfrac3' : (tapeFraction cn.L3 bad3 : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) :=
          hfrac3.trans (one_div_le_one_div_of_le (pow_pos hR_pos _)
            (pow_le_pow_left₀ (le_of_lt hR_pos) (by exact_mod_cast htaR_ge) _))
        refine ⟨bad3, hfrac3', fun bs3 hlen3 hnb3 => ?_⟩
        have hacc3 := hok3 bs3 hlen3 hnb3
        dsimp only; rw [hta_flat]
        refine ⟨hacc3.1, ?_⟩
        intro Γ' hbiΓ' β hβ_pos hβ_sep
        have htr := stTransport_taAccepts u hu Γ' hbiΓ' ta hta htan htam hkap hth
        have hopt := hbStar_opt β ⟨hβ_pos, htr.1 β hβ_sep⟩
        have hB_le :
            18000 * max bStar 1 * Real.sqrt ta.kappaReal * (∑ v : Fin ta.n, ta.ellReal v) +
              2 * ta.deltaReal ≤
            1400000 * max β 1 * Real.sqrt ((d.targetGamma hd + u.δEff) * ((u.m : ℝ) + (u.n : ℝ))) +
              600000 * max β 1 * u.δEff := by
          rw [hkap, hdel]
          exact stCutBound_algebra bStar β (d.targetGamma hd) u.δEff ((u.m : ℝ) + (u.n : ℝ))
            (∑ v : Fin ta.n, ta.ellReal v) hopt
            (by unfold UnifiedVertexCutData.δEff; positivity) hd.targetGamma_nonneg (by positivity)
            hsum_ell
        have hres := htr.2 _ _ (TaRoundInput.AcceptsCut.mono hB_le hacc3)
        exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩
      · refine ⟨fun _ => False, by simp [tapeFraction], fun bs3 _ _ => ?_⟩
        dsimp only; rw [hta_flat]
        refine ⟨hTa_flag ta hta _, ?_⟩
        intro Γ' hbiΓ' β hβ_pos hβ_sep
        have htr := stTransport_taAccepts u hu Γ' hbiΓ' ta hta htan htam hkap hth
        exact (hne ⟨β, hβ_pos, htr.1 β hβ_sep⟩).elim
    let bad3Of : List Bool → List Bool → List Bool → Prop := fun bs1 bs2 =>
      if h : bs1.length = cn.L1 ∧ bs2.length = cn.L2 ∧ ¬ bad1 bs1 ∧ ¬ bad2Of bs1 bs2 then
        Classical.choose (hstage3 bs1 bs2 h.1 h.2.1 h.2.2.1 h.2.2.2)
      else fun _ => False
    have hbad3_frac : ∀ bs1 bs2 : List Bool, bs1.length = cn.L1 → bs2.length = cn.L2 →
        ¬ bad1 bs1 → ¬ bad2Of bs1 bs2 →
        (tapeFraction cn.L3 (bad3Of bs1 bs2) : ℝ) ≤ 1 / (u.R : ℝ) ^ (a + 2) := by
      intro bs1 bs2 h1 h2 h3 h4
      dsimp only [bad3Of]; rw [dif_pos ⟨h1, h2, h3, h4⟩]
      exact (Classical.choose_spec (hstage3 bs1 bs2 h1 h2 h3 h4)).1
    let badAll : List Bool → Prop := fun bs =>
      bad1 (bs.take cn.L1) ∨
      bad2Of (bs.take cn.L1) ((bs.drop cn.L1).take cn.L2) ∨
      bad3Of (bs.take cn.L1) ((bs.drop cn.L1).take cn.L2) ((bs.drop (cn.L1 + cn.L2)).take cn.L3)
    have hfracAll : (tapeFraction N badAll : ℝ) ≤ 1 / (u.R : ℝ) ^ a :=
      (stThreeStage_tapeFraction_le cn.L1 cn.L2 cn.L3 N hL123_le bad1 bad2Of bad3Of
        (by positivity) (by positivity) hfrac1' hbad2_frac hbad3_frac).trans h3_div
    refine ⟨badAll, hfracAll, fun bs hbs hnb => ?_⟩
    set bs1 := bs.take cn.L1
    set bs2 := (bs.drop cn.L1).take cn.L2
    set bs3 := (bs.drop (cn.L1 + cn.L2)).take cn.L3
    have hL123_cn : cn.L1 + cn.L2 + cn.L3 ≤ N := hL123_le
    have hlen1 : bs1.length = cn.L1 := by simp [bs1, hbs]; omega
    have hlen2 : bs2.length = cn.L2 := by simp [bs2, hbs]; omega
    have hlen3 : bs3.length = cn.L3 := by simp [bs3, hbs]; omega
    have hnb1 : ¬ bad1 bs1 := fun h => hnb (Or.inl h)
    have hnb2 : ¬ bad2Of bs1 bs2 := fun h => hnb (Or.inr (Or.inl h))
    have hnb3 : ¬ bad3Of bs1 bs2 bs3 := fun h => hnb (Or.inr (Or.inr h))
    have hnb3' : ¬ Classical.choose (hstage3 bs1 bs2 hlen1 hlen2 hnb1 hnb2) bs3 := by
      dsimp only [bad3Of] at hnb3; rw [dif_pos ⟨hlen1, hlen2, hnb1, hnb2⟩] at hnb3; exact hnb3
    have hres3 := (Classical.choose_spec (hstage3 bs1 bs2 hlen1 hlen2 hnb1 hnb2)).2 bs3 hlen3 hnb3'
    have hnb2' : ¬ Classical.choose (hstage2 bs1 hlen1 hnb1) bs2 := by
      dsimp only [bad2Of] at hnb2; rw [dif_pos ⟨hlen1, hnb1⟩] at hnb2; exact hnb2
    have hs1 := hstage1 bs1 hlen1 hnb1
    have hs2 := (Classical.choose_spec (hstage2 bs1 hlen1 hnb1)).2 bs2 hlen2 hnb2'
    have hrun_eq :
        stFullRunFn P solveRun dcRun taRun
          (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode (⟨u, hu⟩ : UnifiedVertexCutInput)),
            bs.map fun b => if b then 1 else 0) =
        taRun (stBuildTaFlatFn ((stBuildDualCertFn (dvBuildRoundCore d (y1Of bs1)).toFlat).1,
            dcRun ((stBuildDualCertFn (dvBuildRoundCore d (y1Of bs1)).toFlat).2,
              bs2.map fun b => if b then 1 else 0)),
            bs3.map fun b => if b then 1 else 0) := by
      have hparse : parseUnifiedVertexCut (Formalgo.Code.encode (Value := ℕ)
          (PublicInput.encode (⟨u, hu⟩ : UnifiedVertexCutInput))) = u.toFlat :=
        parseUnifiedVertexCut_eq u
      have hcaps_eq := stCapsFn_eq_nums P (u.n, u.m, u.U)
      have hxs1 : dcSliceBits 0 (stCapsFn P (u.n, u.m, u.U)).1.1
          (bs.map fun b => if b then 1 else 0) = bs1.map fun b => if b then 1 else 0 := by
        rw [hcaps_eq]; simpa [bs1] using stSliceBits_of_bools 0 cn.L1 bs (by omega)
      have hxs2 : dcSliceBits (stCapsFn P (u.n, u.m, u.U)).1.1
          (stCapsFn P (u.n, u.m, u.U)).2.1 (bs.map fun b => if b then 1 else 0) =
          bs2.map fun b => if b then 1 else 0 := by
        rw [hcaps_eq]; exact stSliceBits_of_bools cn.L1 cn.L2 bs (by omega)
      have hxs3 : dcSliceBits ((stCapsFn P (u.n, u.m, u.U)).1.1 +
          (stCapsFn P (u.n, u.m, u.U)).2.1) (stCapsFn P (u.n, u.m, u.U)).2.2.2
          (bs.map fun b => if b then 1 else 0) = bs3.map fun b => if b then 1 else 0 := by
        rw [hcaps_eq]; exact stSliceBits_of_bools (cn.L1 + cn.L2) cn.L3 bs (by omega)
      unfold stFullRunFn; dsimp only
      rw [hparse, hbi_eq]
      have hpred : stIsBiPred ((1, u.toFlat), bs.map fun b => if b then 1 else 0) := rfl
      rw [if_pos hpred]
      unfold stBiBranchFn; dsimp only
      have huf_hdr : (u.toFlat.1.1, u.toFlat.1.2.1, u.toFlat.1.2.2.1) = (u.n, u.m, u.U) := rfl
      rw [huf_hdr, unifiedBuildInvDegKeepFn_eq u, cutToSpectralFlat_eq_toFlat d, hxs1, hxs2, hxs3]
      change stVerifyAndRunFn dcRun taRun
        (DirectedCutData.toFlat d, y1Of bs1, stCapsFn P (u.n, u.m, u.U),
          bs2.map fun b => if b then 1 else 0, bs3.map fun b => if b then 1 else 0) = _
      rw [hs1.2.2.2.2.2.2.2]
      unfold stStage23Fn; dsimp only
      have hgate : stDcGatePred
          (((stBuildDualCertFn (dvBuildRoundCore d (y1Of bs1)).toFlat).1,
            dcRun ((stBuildDualCertFn (dvBuildRoundCore d (y1Of bs1)).toFlat).2,
              bs2.map fun b => if b then 1 else 0)),
            (cn.D_phi_cap, bs3.map fun b => if b then 1 else 0)) := hs2.1
      rw [if_pos hgate]
    dsimp only; rw [hrun_eq]; exact hres3
  · refine ⟨fun _ => False, by simp [tapeFraction], fun bs _ _ => ?_⟩
    have hparse : parseUnifiedVertexCut (Formalgo.Code.encode (Value := ℕ)
        (PublicInput.encode (⟨u, hu⟩ : UnifiedVertexCutInput))) = u.toFlat :=
      parseUnifiedVertexCut_eq u
    have hnotbi : ¬ stIsBiPred (stBiCheckKeepFn u.toFlat, bs.map fun b => if b then 1 else 0) := by
      intro h1
      obtain ⟨hnl, hinj, hsym⟩ := stBiCheckKeepFn_sound u h1
      let Γ0 : SimpleGraph (Fin u.n) :=
        SimpleGraph.fromRel fun a b => ∃ e : Fin u.m, u.tail e = a ∧ u.head e = b
      have hbi0 : IsBidirectedOf u.toDigraph Γ0 :=
        { adj_of_arc := fun e => ⟨hnl e, Or.inl ⟨e, rfl, rfl⟩⟩
          exists_arc := fun a b hab => by
            rcases hab with ⟨_, ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩⟩
            · exact ⟨e, h1, h2⟩
            · obtain ⟨e', he1, he2⟩ := hsym e
              exact ⟨e', he1.trans h2, he2.trans h1⟩
          injective := hinj }
      exact hbi_ex ⟨Γ0, hbi0⟩
    dsimp only; unfold stFullRunFn; dsimp only
    rw [hparse, if_neg hnotbi]
    refine ⟨rfl, fun Γ hbiΓ => (hbi_ex ⟨Γ, hbiΓ⟩).elim⟩

/-- Reusable compiled genuine `Õ(n + m)` core region for `tSpectralTaCut`
(directly composable by `MasterUnifiedCut.lean`!). -/
theorem spectralTaCoreRegion (a : ℕ) :
    ∃ (run : List ℕ × List ℕ → Output) (reg : VerifiedRegion run)
      (C_tape d_tape C_cost d_cost : ℕ),
      (∀ (x : UnifiedVertexCutInput) (xs : List ℕ),
        reg.plan.cost (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x), xs) ≤
          C_cost * (PublicInput.size x + xs.length + 1) * (logScale x) ^ d_cost) ∧
      (∀ (x : UnifiedVertexCutInput) (N : ℕ),
        C_tape * PublicInput.size x * (logScale x) ^ d_tape ≤ N →
          ∃ bad : List Bool → Prop,
            (tapeFraction N bad : ℝ) ≤ 1 / (PublicInput.R x : ℝ) ^ a ∧
            ∀ bs : List Bool, bs.length = N → ¬ bad bs →
              let y := run (Formalgo.Code.encode (Value := ℕ) (PublicInput.encode x),
                bs.map fun b => if b then 1 else 0)
              y.1 = 1 ∧ TaCutAccepts x y) := by
  classical
  obtain ⟨solveRun, solveReg, C_ts, d_ts, C_cs, d_cs, C_ms, d_ms, C_ks, d_ks, hSolve⟩ :=
    spectralSolveCoreRegion (a + 2)
  obtain ⟨dcRun, dcReg, C_td, d_td, C_cd, d_cd, C_md, d_md, hDc⟩ :=
    dualCertSolverRegion (a + 2)
  obtain ⟨taRun, taReg, C_tt, d_tt, C_cta, d_cta, hTa⟩ :=
    taRoundCoreRegion (a + 2)
  let P : StParams :=
    { C_ts := C_ts, d_ts := d_ts, C_ms := C_ms, d_ms := d_ms, C_ks := C_ks, d_ks := d_ks,
      C_td := C_td, d_td := d_td, C_md := C_md, d_md := d_md, C_tt := C_tt, d_tt := d_tt }
  obtain ⟨C_L1, C_k, C_Rdc, d_Rdc, C_logRdc, C_L2, C_Uta, d_Uta, C_logRta, C_L3,
    hCL1, hCk, _, _, hClogRdc, hCL2, _, _, hClogRta, hCL3, hpb⟩ := stCaps_poly_bounds P
  obtain ⟨C_cost, d_cost, hcost⟩ := stFull_cost_bound P C_cs d_cs C_cd d_cd C_cta d_cta
    solveReg dcReg taReg
    (fun xS xs => (hSolve xS).2.1 xs)
    (fun dc hdc xs hf => (hDc dc hdc).1 xs hf)
    (fun dc hdc xs => (hDc dc hdc).2.2.1 xs)
    (fun dc hdc xs => (hDc dc hdc).2.2.2.1 xs)
    (fun ta hta xs => (hTa ta hta).2.1 xs)
  let d_tape := max P.d_ts (max P.d_td (P.d_ks + P.d_tt))
  let C_tape := C_L1 + C_L2 + C_L3
  refine ⟨stFullRunFn P solveRun dcRun taRun, stFullRegionImpl P solveReg dcReg taReg,
    C_tape, d_tape, C_cost, d_cost, hcost, fun x N hN => ?_⟩
  obtain ⟨_, hRu_le_RS, _, hL1_eq, hL1_le, hk_ge, _, hM_ge, _, _, hL2_le, _, _, hL3_le⟩ := hpb x
  have hlog1 : 1 ≤ logScale x := by unfold logScale; omega
  have hL123_le : (stCapNums P (x.1.n, x.1.m, x.1.U)).L1 +
      (stCapNums P (x.1.n, x.1.m, x.1.U)).L2 + (stCapNums P (x.1.n, x.1.m, x.1.U)).L3 ≤ N := by
    have h1 : (stCapNums P (x.1.n, x.1.m, x.1.U)).L1 ≤
        C_L1 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape :=
      hL1_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left _ _)))
    have h2 : (stCapNums P (x.1.n, x.1.m, x.1.U)).L2 ≤
        C_L2 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape :=
      hL2_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1
        ((le_max_left _ _).trans (le_max_right _ _))))
    have h3 : (stCapNums P (x.1.n, x.1.m, x.1.U)).L3 ≤
        C_L3 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape :=
      hL3_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1
        ((le_max_right _ _).trans (le_max_right _ _))))
    have hdist : C_tape * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape =
        C_L1 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape +
        C_L2 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape +
        C_L3 * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape := by dsimp only [C_tape]; ring
    change C_tape * (x.1.n + x.1.m + 1) * (logScale x) ^ d_tape ≤ N at hN
    omega
  exact stFull_risk_bound a P solveRun dcRun taRun
    (fun xS xs => (hSolve xS).2.2.1 xs)
    (fun xS xs => (hSolve xS).2.2.2.1 xs)
    (fun xS N' hN' => (hSolve xS).2.2.2.2 N' hN')
    (fun dc hdc xs hf => (hDc dc hdc).1 xs hf)
    (fun dc hdc xs => (hDc dc hdc).2.2.2.1 xs)
    (fun dc hdc N' hN' => (hDc dc hdc).2.2.2.2 N' hN')
    (fun ta hta xs => (hTa ta hta).1 xs)
    (fun ta hta β hβ hsep N' hN' => (hTa ta hta).2.2 β hβ hsep N' hN')
    x.1 x.2 N hL123_le hRu_le_RS hL1_eq hk_ge hM_ge

/-- **Main Compiled Algorithm (`tSpectralTaCut`):**
Parameter-free genuine `Õ(n + m)` Word-RAM `T_a`-rounded spectral vertex-cut algorithm on
`UnifiedVertexCutInput` (`tdWordRAM [.less, .add, .sub, .mul, .div]`), achieving ZERO `√(log m)`
loss simultaneously for ALL weak-diameter `β`-separating / `(σ, τ)`-sparse-cover / padded
graph classes! -/
theorem tSpectralTaCut (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput TaCutAccepts a := by
  obtain ⟨_, reg, C_tape, d_tape, C_cost, d_cost, hcost, hrisk⟩ := spectralTaCoreRegion a
  refine solvesNearLinearMC_of_region reg C_tape d_tape C_cost d_cost 20 2 1 ?_ ?_ ?_ ?_ ?_
    hcost hrisk
  · intro x; change 1 ≤ x.1.n + x.1.m + 1; omega
  · intro x; change 2 ≤ 2 * (2 + x.1.n + x.1.m + x.1.U); omega
  · intro x
    change x.1.n + x.1.m + 1 ≤ (2 * (2 + x.1.n + x.1.m + x.1.U) + 2) ^ 1
    rw [pow_one]; omega
  · intro x
    have hlen := stUnified_encode_len_eq x.1
    have hlog1 : 1 ≤ (logScale x) ^ 2 := Nat.one_le_pow 2 _ (by unfold logScale; omega)
    change (Formalgo.Code.encode (Value := ℕ) x.1.sections).length ≤ _
    rw [hlen]
    calc 8 + 3 * x.1.m ≤ 20 * (PublicInput.size x + 1) * 1 := by
          change 8 + 3 * x.1.m ≤ 20 * ((x.1.n + x.1.m + 1) + 1) * 1; omega
      _ ≤ 20 * (PublicInput.size x + 1) * (logScale x) ^ 2 := Nat.mul_le_mul_left _ hlog1
  · intro x; exact stUnified_encode_metric_le x

/-! ## Section 5: Zero-`√(log m)` End-to-End Corollaries of `tSpectralTaCut`

Every corollary below is a direct `SolvesNearLinearMC.mono` specialization of the single
parameter-free genuine `Õ(n + m)` Word-RAM algorithm `tSpectralTaCut` — zero graph-class
parameters passed to the algorithm, zero `√(log m)` loss! -/

/-- `K_3^{(1)}`-induced-minor-freeness implies `K_4^{(1)}`-induced-minor-freeness
(since `K_3^{(1)}` is an induced subgraph of `K_4^{(1)}`). -/
theorem k3SubdivInducedMinorFree_to_k4 {n : ℕ} {Γ : SimpleGraph (Fin n)}
    (hfree : IsKSubdivInducedMinorFree 3 Γ) : IsKSubdivInducedMinorFree 4 Γ := by
  intro ⟨B, hne, hdisj, hconn, hadj⟩
  apply hfree
  let embRaw : Subdiv1Vert 3 → Subdiv1Vert 4 := fun
    | Sum.inl a => Sum.inl ⟨a.val, by omega⟩
    | Sum.inr ⟨(a, b), hab⟩ => Sum.inr ⟨(⟨a.val, by omega⟩, ⟨b.val, by omega⟩), hab⟩
  have hemb_inj : Function.Injective embRaw := by
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        simp only [embRaw, Sum.inl.injEq, Fin.mk.injEq] at hxy
        exact congrArg Sum.inl (Fin.ext hxy)
      | inr q => simp [embRaw] at hxy
    | inr p =>
      cases y with
      | inl b => simp [embRaw] at hxy
      | inr q =>
        rcases p with ⟨⟨a1, b1⟩, h1⟩; rcases q with ⟨⟨a2, b2⟩, h2⟩
        simp only [embRaw, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq, Fin.mk.injEq] at hxy
        congr 1; apply Subtype.ext; exact Prod.ext (Fin.ext hxy.1) (Fin.ext hxy.2)
  have hemb_adj : ∀ x y : Subdiv1Vert 3,
      (subdiv1CliqueRaw 3).Adj x y ↔ (subdiv1CliqueRaw 4).Adj (embRaw x) (embRaw y) := by
    intro x y
    cases x with
    | inl a =>
      cases y with
      | inl b => simp [subdiv1CliqueRaw, embRaw]
      | inr q =>
        rcases q with ⟨⟨q1, q2⟩, hq⟩
        simp [subdiv1CliqueRaw, embRaw, Fin.ext_iff]
    | inr p =>
      cases y with
      | inl b =>
        rcases p with ⟨⟨p1, p2⟩, hp⟩
        simp [subdiv1CliqueRaw, embRaw, Fin.ext_iff]
      | inr q => simp [subdiv1CliqueRaw, embRaw]
  let ι : Fin (subdiv1Card 3) → Fin (subdiv1Card 4) :=
    fun x => subdiv1Equiv 4 (embRaw ((subdiv1Equiv 3).symm x))
  have hι_inj : Function.Injective ι :=
    (subdiv1Equiv 4).injective.comp (hemb_inj.comp (subdiv1Equiv 3).symm.injective)
  refine ⟨fun x => B (ι x), fun x => hne (ι x), fun x y hxy => hdisj _ _ (hι_inj.ne hxy),
    fun x => hconn (ι x), fun x y hxy => ?_⟩
  rw [← hadj (ι x) (ι y) (hι_inj.ne hxy)]
  unfold subdiv1Clique; dsimp only [ι]
  rw [SimpleGraph.comap_adj, SimpleGraph.comap_adj,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hemb_adj _ _

/-! ### Private Section 5 Helpers -/

theorem stSimpleGraph_m_add_n_le_sq {n m : ℕ} {G : DSDigraph n m} {Γ : SimpleGraph (Fin n)}
    (hbi : IsBidirectedOf G Γ) : m + n ≤ n * n := by
  classical
  have hdeg_sum : ∑ v : Fin n, deg Γ v = m := by
    have hdeg_eq : ∀ v : Fin n,
        deg Γ v = (Finset.univ.filter fun e : Fin m => G.tail e = v).card := by
      intro v
      unfold deg
      refine Finset.card_bij (fun w hw => Classical.choose (hbi.exists_arc v w
        (Finset.mem_filter.mp hw).2)) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Classical.choose_spec (hbi.exists_arc v w (Finset.mem_filter.mp hw).2)).1
      · intro w1 hw1 w2 hw2 heq
        have h1 := Classical.choose_spec (hbi.exists_arc v w1 (Finset.mem_filter.mp hw1).2)
        have h2 := Classical.choose_spec (hbi.exists_arc v w2 (Finset.mem_filter.mp hw2).2)
        rw [heq] at h1; exact h1.2.symm.trans h2.2
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hadj : Γ.Adj v (G.head e) := by rw [← he]; exact hbi.adj_of_arc e
        refine ⟨G.head e, by simp [hadj], ?_⟩
        have hspec := Classical.choose_spec (hbi.exists_arc v (G.head e) hadj)
        exact hbi.injective _ e (hspec.1.trans he.symm) hspec.2
    simp_rw [hdeg_eq]
    have := Finset.card_eq_sum_card_fiberwise
      (f := G.tail) (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)
    simpa using this.symm
  have hdeg_le : ∀ v : Fin n, deg Γ v + 1 ≤ n := by
    intro v
    have hlt : deg Γ v < n := by
      unfold deg
      have hss : (Finset.univ.filter fun w : Fin n => Γ.Adj v w) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hv : v ∈ Finset.univ.filter (fun w : Fin n => Γ.Adj v w) := by
          rw [heq]; exact Finset.mem_univ v
        exact Γ.loopless.irrefl v (Finset.mem_filter.mp hv).2
      simpa using Finset.card_lt_card hss
    omega
  calc m + n = (∑ v : Fin n, deg Γ v) + ∑ _v : Fin n, 1 := by rw [hdeg_sum]; simp
    _ = ∑ v : Fin n, (deg Γ v + 1) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ _v : Fin n, n := Finset.sum_le_sum fun v _ => hdeg_le v
    _ = n * n := by simp

private theorem stTaCut_linearize {n m : ℕ} (hn : 1 ≤ n) (hmn_sq : m + n ≤ n * n)
    {β γ γ_ub δ : ℝ} (hγ : γ ≤ γ_ub) (hγ_ub : 1 ≤ γ_ub) (hδ : 0 ≤ δ) :
    1400000 * max β 1 * Real.sqrt ((γ + δ) * ((m : ℝ) + (n : ℝ))) + 600000 * max β 1 * δ ≤
      1400000 * max β 1 * Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) +
        2000000 * max β 1 * (n : ℝ) * δ := by
  have hmb : 0 ≤ max β 1 := le_trans zero_le_one (le_max_right _ _)
  have hmn_nn : 0 ≤ (m : ℝ) + (n : ℝ) := by positivity
  have hsq_ub : Real.sqrt (γ + δ) ≤ Real.sqrt γ_ub + δ := by
    have h1 : Real.sqrt (γ + δ) ≤ Real.sqrt (γ_ub + δ) := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (γ_ub + δ) ≤ Real.sqrt γ_ub + δ := by
      have hge1 : 1 ≤ Real.sqrt γ_ub := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hγ_ub
      have hsq : γ_ub + δ ≤ (Real.sqrt γ_ub + δ) ^ 2 := by
        have hsq0 : Real.sqrt γ_ub ^ 2 = γ_ub := Real.sq_sqrt (by linarith)
        nlinarith
      calc Real.sqrt (γ_ub + δ) ≤ Real.sqrt ((Real.sqrt γ_ub + δ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt γ_ub + δ := Real.sqrt_sq (by linarith)
    exact h1.trans h2
  have hsq_mn_le_2m : Real.sqrt ((m : ℝ) + (n : ℝ)) ≤ Real.sqrt (2 * (m : ℝ) + (n : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hsq_mn_le_n : Real.sqrt ((m : ℝ) + (n : ℝ)) ≤ (n : ℝ) := by
    have hR : (m : ℝ) + (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : ((m + n : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hmn_sq
      push_cast at this; linarith
    calc Real.sqrt ((m : ℝ) + (n : ℝ)) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hR
      _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hprod : Real.sqrt ((γ + δ) * ((m : ℝ) + (n : ℝ))) ≤
      Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) + (n : ℝ) * δ := by
    by_cases hgd : 0 ≤ γ + δ
    · rw [Real.sqrt_mul hgd]
      have h1 := mul_le_mul_of_nonneg_right hsq_ub (Real.sqrt_nonneg ((m : ℝ) + (n : ℝ)))
      have h2 := mul_le_mul_of_nonneg_left hsq_mn_le_2m (Real.sqrt_nonneg γ_ub)
      have h3 := mul_le_mul_of_nonneg_left hsq_mn_le_n hδ
      linarith
    · push Not at hgd
      have h0 : Real.sqrt ((γ + δ) * ((m : ℝ) + (n : ℝ))) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hgd) hmn_nn)
      rw [h0]
      have : 0 ≤ Real.sqrt γ_ub * Real.sqrt (2 * (m : ℝ) + (n : ℝ)) := by positivity
      have : 0 ≤ (n : ℝ) * δ := by positivity
      linarith
  have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 1400000 * max β 1)
  have hdel_le : 600000 * max β 1 * δ ≤ 600000 * max β 1 * (n : ℝ) * δ := by
    have : 0 ≤ 600000 * max β 1 * δ := by positivity
    nlinarith
  linarith

theorem stInvDeg_cV_pos (u : UnifiedVertexCutData) (hu : u.Valid) (v : Fin u.n) :
    0 < (u.toInvDegCutData.cVNum v : ℝ) / (u.toInvDegCutData.U : ℝ) := by
  have hd := UnifiedVertexCutData.toInvDegCutData_valid hu
  have hposN : 0 < u.toInvDegCutData.cVNum v := by
    change 0 < u.K * ((u.n + u.degOut v) / (u.degOut v + 1))
    have hK := u.K_ge_three
    have hdiv : 1 ≤ (u.n + u.degOut v) / (u.degOut v + 1) :=
      Nat.div_pos (by have := hu.n_ge_two; omega) (by omega)
    exact Nat.mul_pos (by omega) hdiv
  exact div_pos (by exact_mod_cast hposN) (by exact_mod_cast hd.U_pos)

theorem stInvDeg_targetGamma_eq_vertexCost (u : UnifiedVertexCutData) (hu : u.Valid) :
    let d := u.toInvDegCutData
    let hd := UnifiedVertexCutData.toInvDegCutData_valid hu
    let cV : Fin u.n → ℝ := fun v => (d.cVNum v : ℝ) / (d.U : ℝ)
    let hcV : ∀ v : Fin u.n, 0 < cV v := stInvDeg_cV_pos u hu
    d.targetGamma hd =
      gammaKappa u.toDigraph (unifProbMeasure u.n (by have := hu.n_ge_two; omega))
        (vertexCostCapacities u.toDigraph cV hcV) (5 / 3) := by
  intro d hd cV hcV
  unfold DirectedCutData.targetGamma
  have hmeas : d.toMeasure hd = unifProbMeasure u.n (by have := hu.n_ge_two; omega) :=
    stInvDeg_measure_eq u hu
  have hcap : d.toCapacities hd = vertexCostCapacities u.toDigraph cV hcV := by
    unfold DirectedCutData.toCapacities DirectedSpectralData.toCapacities
      DirectedCutData.toSpectralData vertexCostCapacities
    congr 1
    funext v
    have hposN : u.toInvDegCutData.cVNum v ≠ 0 := by
      have h1 := stInvDeg_cV_pos u hu v
      intro h0; rw [h0] at h1; simp at h1
    change (if d.cVNum v = 0 then none else some ((d.cVNum v : ℝ) / (d.U : ℝ))) = some (cV v)
    rw [if_neg hposN]
  have hkn : d.kappaNum ≠ 0 := by change (5 : ℕ) ≠ 0; decide
  have hkap : d.κ = (5 : ℝ) / 3 := by
    unfold DirectedCutData.κ
    change (5 : ℝ) / (3 : ℝ) = 5 / 3; rfl
  change (if d.kappaNum = 0 then
      gammaInfty u.toDigraph (d.toMeasure hd) (d.toCapacities hd)
    else gammaKappa u.toDigraph (d.toMeasure hd) (d.toCapacities hd) d.κ) = _
  rw [if_neg hkn, hmeas, hcap, hkap]

theorem stInvDeg_cV_bounds (u : UnifiedVertexCutData) (hu : u.Valid)
    {Γ : SimpleGraph (Fin u.n)} (hbi : IsBidirectedOf u.toDigraph Γ) :
    let d := u.toInvDegCutData
    let cV : Fin u.n → ℝ := fun v => (d.cVNum v : ℝ) / (d.U : ℝ)
    (∀ v : Fin u.n, u.degOut v = deg Γ v) ∧
    (∀ v : Fin u.n, cV v ≤ 2 * ((deg Γ v : ℝ) + 1)⁻¹) ∧
    (∀ v : Fin u.n, (deg Γ v : ℝ) * cV v ≤ 2) := by
  classical
  intro d cV
  have hdeg : ∀ v : Fin u.n, u.degOut v = deg Γ v := by
    intro v
    unfold UnifiedVertexCutData.degOut deg
    refine Finset.card_bij (fun e _ => u.head e) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      have := hbi.adj_of_arc e
      rwa [show u.toDigraph.tail e = v from he] at this
    · intro e1 he1 e2 he2 hhead
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      exact hbi.injective e1 e2 (he1.trans he2.symm) hhead
    · intro w hw
      obtain ⟨e, ht, hh⟩ := hbi.exists_arc v w (Finset.mem_filter.mp hw).2
      exact ⟨e, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ht, hh⟩
  have hdeg_le : ∀ v : Fin u.n, u.degOut v ≤ u.n := fun v => by
    rw [hdeg v]; unfold deg
    have hle : (Finset.univ.filter fun w : Fin u.n => Γ.Adj v w).card ≤
        (Finset.univ : Finset (Fin u.n)).card := Finset.card_le_univ _
    simpa using hle
  have hcV_le : ∀ v : Fin u.n, cV v ≤ 2 * ((deg Γ v : ℝ) + 1)⁻¹ := fun v => by
    have happrox := UnifiedVertexCutData.toInvDegCutData_cV_approx hu v (hdeg_le v)
    have hK_ne : (u.K : ℝ) ≠ 0 := by exact_mod_cast (by have := u.K_ge_three; omega : u.K ≠ 0)
    have hcV_eq : cV v = (((u.n + u.degOut v) / (u.degOut v + 1) : ℕ) : ℝ) / (u.n : ℝ) := by
      dsimp only [cV, d, UnifiedVertexCutData.toInvDegCutData]
      push_cast; field_simp [hK_ne]
    rw [hcV_eq, ← hdeg v]
    have h2 : (((u.n + u.degOut v) / (u.degOut v + 1) : ℕ) : ℝ) / (u.n : ℝ) ≤
        2 / ((u.degOut v : ℝ) + 1) := happrox.2.2
    simpa only [div_eq_mul_inv] using h2
  refine ⟨hdeg, hcV_le, fun v => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hcV_le v) (Nat.cast_nonneg (deg Γ v))
  have h2 : (deg Γ v : ℝ) * (2 * ((deg Γ v : ℝ) + 1)⁻¹) ≤ 2 := by
    have hpos : (0 : ℝ) < (deg Γ v : ℝ) + 1 := by positivity
    rw [show (deg Γ v : ℝ) * (2 * ((deg Γ v : ℝ) + 1)⁻¹) =
        2 * ((deg Γ v : ℝ) / ((deg Γ v : ℝ) + 1)) by ring]
    have hfrac : (deg Γ v : ℝ) / ((deg Γ v : ℝ) + 1) ≤ 1 :=
      (div_le_one hpos).mpr (by linarith)
    linarith
  exact h1.trans h2

private theorem stEmbedCost_vertexCost_le_mul {n m k : ℕ}
    (G : DSDigraph n m)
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
    apply Finset.sum_congr rfl; intro e _; dsimp only [z']; field_simp [ne_of_gt hα]
  rw [hsum]
  exact mul_le_mul_of_nonneg_left
    (le_embedCost G (vertexCostCapacities G cV₂ hcV₂) f hz') (le_of_lt hα)

theorem stGammaKappa_vertexCost_le_mul {n m : ℕ}
    (G : DSDigraph n m) (π : ProbMeasure n)
    {cV₁ cV₂ : Fin n → ℝ} (hcV₁ : ∀ v, 0 < cV₁ v) (hcV₂ : ∀ v, 0 < cV₂ v)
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
    have h2 := stEmbedCost_vertexCost_le_mul G hcV₁ hcV₂ hα hle f
    linarith
  exact ((div_le_iff₀ hα).mp hdiv_le).trans_eq (mul_comm _ _)

theorem stExists_balanced_five_thirds {n : ℕ} (hn : 4 ≤ n)
    (π : ProbMeasure n) (hπ : ∀ v : Fin n, π v = 1 / (n : ℝ)) :
    ∃ f₀ : Fin n → Fin n → ℝ, IsBalanced π (5 / 3) f₀ := by
  refine (exists_isBalanced_iff π (by norm_num : (1 : ℝ) ≤ 5 / 3)).mpr ⟨by omega, fun v => ?_⟩
  rw [hπ v]
  have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  linarith

theorem stUnif_le_quarter {n : ℕ} (hn : 4 ≤ n) :
    ∀ v : Fin n, unifProbMeasure n (by omega) v ≤ 1 / 4 := fun v => by
  unfold unifProbMeasure; dsimp only
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)

private theorem stKSubdiv_targetGamma_le {u : UnifiedVertexCutData} (hu : u.Valid) (hn4 : 4 ≤ u.n)
    {Γ : SimpleGraph (Fin u.n)} (hbi : IsBidirectedOf u.toDigraph Γ)
    {h : ℕ} (hh : 2 ≤ h) (hfree : IsKSubdivInducedMinorFree h Γ) :
    let d := u.toInvDegCutData
    let hd := UnifiedVertexCutData.toInvDegCutData_valid hu
    d.targetGamma hd ≤ 320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2 := by
  intro d hd
  rw [stInvDeg_targetGamma_eq_vertexCost u hu]
  have h1 := kSubdivInducedMinorFree_gamma_balanced_le hh hbi hfree
    (unifProbMeasure u.n (by omega)) (stUnif_le_quarter hn4)
    (stInvDeg_cV_pos u hu) (by norm_num : (0 : ℝ) < 2) (stInvDeg_cV_bounds u hu hbi).2.2
  have h2 : 80000 * (1536 * Real.log (4 * (h : ℝ) ^ 2)) ^ 2 * (2 * (h : ℝ) ^ 2) * 2 =
      320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2 := by ring
  linarith

/-! ### Section 5(a): Generic Weak-Diameter Separating / Sparse-Cover / Padded-Decomp Corollaries -/

/-- **(a1) Generic weak-diameter `β`-separating decomposition corollary** of `tSpectralTaCut`:
for ANY bidirected graph admitting weak-diameter `β`-separating decompositions at scale `1/10`
and `γ_{5/3}(G, π_unif, c_invDeg) ≤ γ_ub` (`1 ≤ γ_ub`), returns a balanced separator of size
`O(max β 1 · √γ_ub · √(2m + n) + max β 1 · n · δEff)` in genuine `Õ(n + m)` Word-RAM time
with **ZERO `√(log m)` factor**. -/
theorem tSpectralTaCut_separatingDecomp (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let d := u.toInvDegCutData
        let hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ (β γ_ub : ℝ), 0 < β → 1 ≤ γ_ub → d.targetGamma hd ≤ γ_ub →
            (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
              HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) →
            let B := 1400000 * max β 1 * Real.sqrt γ_ub * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              2000000 * max β 1 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tSpectralTaCut a).mono fun x y hacc => ?_
  dsimp only
  intro Γ hbi β γ_ub hβ hγ_ub hγ hsep
  obtain ⟨hlen, hbal, hcut, hcomp⟩ := hacc Γ hbi β hβ hsep
  have hB : 1400000 * max β 1 * Real.sqrt ((x.1.toInvDegCutData.targetGamma
        (UnifiedVertexCutData.toInvDegCutData_valid x.2) + x.1.δEff) *
        ((x.1.m : ℝ) + (x.1.n : ℝ))) + 600000 * max β 1 * x.1.δEff ≤
      1400000 * max β 1 * Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * max β 1 * (x.1.n : ℝ) * x.1.δEff :=
    stTaCut_linearize (by have := x.2.n_ge_two; omega) (stSimpleGraph_m_add_n_le_sq hbi)
      hγ hγ_ub (by unfold UnifiedVertexCutData.δEff; positivity)
  refine ⟨hlen, hbal, hcut.trans hB, ?_⟩
  obtain ⟨W, hW_card, hW_comp⟩ := hcomp
  exact ⟨W, hW_card.trans hB, hW_comp⟩

/-- **(a2) Generic `(σ, τ)`-sparse-cover corollary** of `tSpectralTaCut` (NO `Γ.Connected` needed,
via `sparseCover_to_separatingDecomp_general`): returns a balanced separator of size
`O(σ log(4τ) · √γ_ub · √(2m + n) + σ log(4τ) · n · δEff)` in genuine `Õ(n + m)` Word-RAM time
with **ZERO `√(log m)` factor**. -/
theorem tSpectralTaCut_sparseCover (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let d := u.toInvDegCutData
        let hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ (σ γ_ub : ℝ) (τ : ℕ), 1 ≤ σ → 1 ≤ τ → 1 ≤ γ_ub → d.targetGamma hd ≤ γ_ub →
            (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
              HasSparseCover Γ ℓ (1 / 10) σ τ) →
            let α := 28 * σ * Real.log (4 * (τ : ℝ))
            let B := 1400000 * α * Real.sqrt γ_ub * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              2000000 * α * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tSpectralTaCut_separatingDecomp a).mono fun x y hacc => ?_
  dsimp only
  intro Γ hbi σ γ_ub τ hσ hτ hγ_ub hγ hcov
  have hτ_ge1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hlog_ge : (1 : ℝ) < Real.log (4 * (τ : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 4 * (τ : ℝ) := by linarith
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      have he : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
    linarith
  have hα_ge1 : (1 : ℝ) ≤ 28 * σ * Real.log (4 * (τ : ℝ)) := by nlinarith
  have hsep : ∀ (ℓ : Fin x.1.n → ℝ), (∀ v, 0 ≤ ℓ v) →
      HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) (28 * σ * Real.log (4 * (τ : ℝ))) :=
    fun ℓ hℓ => sparseCover_to_separatingDecomp_general hℓ (by norm_num) hσ hτ (hcov ℓ hℓ)
  have hres := hacc Γ hbi (28 * σ * Real.log (4 * (τ : ℝ))) γ_ub (by linarith) hγ_ub hγ hsep
  simpa only [max_eq_left hα_ge1] using hres

/-- **(a3) Generic `(α, δ_pad, 1/10)`-padded decomposition corollary** of `tSpectralTaCut`
(NO `Γ.Connected` needed, via `paddedDecomp_to_separatingDecomp`): returns a balanced separator
of size `O(max α 1 · √γ_ub · √(2m + n) + max α 1 · n · δEff)` in genuine `Õ(n + m)` Word-RAM
time with **ZERO `√(log m)` factor**. -/
theorem tSpectralTaCut_paddedDecomp (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let d := u.toInvDegCutData
        let hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ (α δ_pad γ_ub : ℝ), 0 < α → 1 ≤ γ_ub → d.targetGamma hd ≤ γ_ub →
            (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
              HasPaddedDecompDist Γ ℓ (1 / 10) α δ_pad) →
            let B := 2800000 * max α 1 * Real.sqrt γ_ub * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              4000000 * max α 1 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tSpectralTaCut_separatingDecomp a).mono fun x y hacc => ?_
  dsimp only
  intro Γ hbi α δ_pad γ_ub hα hγ_ub hγ hpad
  have hsep : ∀ (ℓ : Fin x.1.n → ℝ), (∀ v, 0 ≤ ℓ v) →
      HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) (2 * α) :=
    fun ℓ hℓ => paddedDecomp_to_separatingDecomp hℓ (by norm_num) hα (hpad ℓ hℓ)
  obtain ⟨hlen, hbal, hcut, hcomp⟩ := hacc Γ hbi (2 * α) γ_ub (by linarith) hγ_ub hγ hsep
  have hmax : max (2 * α) 1 ≤ 2 * max α 1 :=
    max_le (by have := le_max_left α 1; linarith) (by have := le_max_right α 1; linarith)
  have hB :
      1400000 * max (2 * α) 1 * Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * max (2 * α) 1 * (x.1.n : ℝ) * x.1.δEff ≤
      2800000 * max α 1 * Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        4000000 * max α 1 * (x.1.n : ℝ) * x.1.δEff := by
    have h1 : 0 ≤ Real.sqrt γ_ub * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by positivity
    have h2 : 0 ≤ (x.1.n : ℝ) * x.1.δEff := by unfold UnifiedVertexCutData.δEff; positivity
    nlinarith
  refine ⟨hlen, hbal, hcut.trans hB, ?_⟩
  obtain ⟨W, hW_card, hW_comp⟩ := hcomp
  exact ⟨W, hW_card.trans hB, hW_comp⟩

/-! ### Section 5(b): Unconditional `O(√(2m + n) + n δ)` for `K_3^{(1)}`/`K_4^{(1)}`-Free Graphs -/

/-- **(b1) Unconditional `K_4^{(1)}`-induced-minor-free corollary** of `tSpectralTaCut`:
for EVERY bidirected graph `Γ` with `4 ≤ n` and `IsKSubdivInducedMinorFree 4 Γ` (**ZERO** cover
assumption, **ZERO** connectivity assumption, **ZERO** `√(log m)` factor!), returns a balanced
vertex separator of exact size **`O(√(2m + n) + n · δEff)`** in genuine `Õ(n + m)` Word-RAM time! -/
theorem tSpectralTaCut_k4SubdivInducedMinorFree (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          IsKSubdivInducedMinorFree 4 Γ →
          let B := (2 : ℝ) * 10 ^ 23 * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
            (2 : ℝ) * 10 ^ 16 * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          ((G.outBoundary S).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tSpectralTaCut_sparseCover a).mono fun x y hacc => ?_
  dsimp only
  intro hn4 Γ hbi hfree
  have hcov : ∀ (ℓ : Fin x.1.n → ℝ), (∀ v, 0 ≤ ℓ v) → HasSparseCover Γ ℓ (1 / 10) 60000000 4 :=
    fun ℓ hℓ => k4SubdivInducedMinorFree_sparseCover Γ hfree hℓ (by norm_num)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog64 : Real.log (4 * (4 : ℝ) ^ 2) ≤ 6 := by
    have h1 : (4 * (4 : ℝ) ^ 2 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h1, Real.log_pow]; push_cast; linarith
  have hlog16 : Real.log (4 * ((4 : ℕ) : ℝ)) ≤ 4 := by
    have h1 : (4 * ((4 : ℕ) : ℝ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h1, Real.log_pow]; push_cast; linarith
  have hlog64_nn : 0 ≤ Real.log (4 * (4 : ℝ) ^ 2) := Real.log_nonneg (by norm_num)
  have hgam0 := stKSubdiv_targetGamma_le x.2 hn4 hbi (by decide : 2 ≤ 4) hfree
  have hgam : x.1.toInvDegCutData.targetGamma (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤
      (20865024 : ℝ) ^ 2 := by
    have h1 : (320000 : ℝ) * (1536 * (4 : ℝ) * Real.log (4 * (4 : ℝ) ^ 2)) ^ 2 ≤
        (20865024 : ℝ) ^ 2 := by
      have h2 : 1536 * (4 : ℝ) * Real.log (4 * (4 : ℝ) ^ 2) ≤ 1536 * 4 * 6 := by nlinarith
      have h3 : (1536 * (4 : ℝ) * Real.log (4 * (4 : ℝ) ^ 2)) ^ 2 ≤ (1536 * 4 * 6 : ℝ) ^ 2 := by
        nlinarith
      nlinarith
    exact hgam0.trans h1
  obtain ⟨hlen, hbal, hcut, hcomp⟩ := hacc Γ hbi 60000000 ((20865024 : ℝ) ^ 2) 4
    (by norm_num) (by decide) (by norm_num) hgam hcov
  have hα_le : 28 * (60000000 : ℝ) * Real.log (4 * ((4 : ℕ) : ℝ)) ≤ 6720000000 := by nlinarith
  have hB :
      1400000 * (28 * (60000000 : ℝ) * Real.log (4 * ((4 : ℕ) : ℝ))) *
          Real.sqrt ((20865024 : ℝ) ^ 2) * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * (28 * (60000000 : ℝ) * Real.log (4 * ((4 : ℕ) : ℝ))) *
          (x.1.n : ℝ) * x.1.δEff ≤
      (2 : ℝ) * 10 ^ 23 * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        (2 : ℝ) * 10 ^ 16 * (x.1.n : ℝ) * x.1.δEff := by
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20865024)]
    have h1 : 0 ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by positivity
    have h2 : 0 ≤ (x.1.n : ℝ) * x.1.δEff := by unfold UnifiedVertexCutData.δEff; positivity
    nlinarith
  refine ⟨hlen, hbal, hcut.trans hB, ?_⟩
  obtain ⟨W, hW_card, hW_comp⟩ := hcomp
  exact ⟨W, hW_card.trans hB, hW_comp⟩

/-- **(b2) Unconditional `K_3^{(1)}`-induced-minor-free corollary** of `tSpectralTaCut`:
for EVERY bidirected graph `Γ` with `4 ≤ n` and `IsKSubdivInducedMinorFree 3 Γ`, returns a balanced
vertex separator of exact size **`O(√(2m + n) + n · δEff)`** in genuine `Õ(n + m)` Word-RAM time
with **ZERO `√(log m)` factor**! -/
theorem tSpectralTaCut_k3SubdivInducedMinorFree (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          IsKSubdivInducedMinorFree 3 Γ →
          let B := (2 : ℝ) * 10 ^ 23 * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
            (2 : ℝ) * 10 ^ 16 * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          ((G.outBoundary S).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a :=
  (tSpectralTaCut_k4SubdivInducedMinorFree a).mono fun _ _ hacc => by
    dsimp only; intro hn4 Γ hbi hfree
    exact hacc hn4 Γ hbi (k3SubdivInducedMinorFree_to_k4 hfree)

/-! ### Section 5(c): 2D Disk Graphs & 2D Mixed Disk–Circle Graphs (ZERO `√(log m)`) -/

/-- **(c1) 2D disk graphs (`IsBallGraph 2 Γ`) corollary** of `tSpectralTaCut`:
ZERO nesting height `L`, ZERO ply, ZERO `√(log m)`! For any 2D disk graph (`4 ≤ n`) admitting
weak-diameter `β`-separating decompositions at scale `1/10`, returns a balanced separator of size
`O(max β 1 · √(2m + n) + max β 1 · n · δEff)` in genuine `Õ(n + m)` Word-RAM time. -/
theorem tSpectralTaCut_diskGraph_2D (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          IsBallGraph 2 Γ →
          ∀ (β : ℝ), 0 < β →
            (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
              HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) →
            let B := 2100000000 * max β 1 * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              2000000 * max β 1 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tSpectralTaCut_separatingDecomp a).mono fun x y hacc => ?_
  dsimp only
  intro hn4 Γ hbi hball β hβ hsep
  set d := x.1.toInvDegCutData
  set hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
  let cV : Fin x.1.n → ℝ := fun v => (d.cVNum v : ℝ) / (d.U : ℝ)
  let hcV : ∀ v : Fin x.1.n, 0 < cV v := stInvDeg_cV_pos x.1 x.2
  let w : Fin x.1.n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (2 : ℕ))
  have hw : ∀ v : Fin x.1.n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
  have hw_eq : ∀ v : Fin x.1.n, w v = ((deg Γ v : ℝ) + 1)⁻¹ := fun v => by
    dsimp only [w]
    rw [show (-(2 : ℝ) / ((2 : ℕ) : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hgam : d.targetGamma hd ≤ 2097152 := by
    rw [stInvDeg_targetGamma_eq_vertexCost x.1 x.2]
    have hle : ∀ v : Fin x.1.n, cV v ≤ 2 * w v := fun v => by
      rw [hw_eq v]; exact (stInvDeg_cV_bounds x.1 x.2 hbi).2.1 v
    have h1 := stGammaKappa_vertexCost_le_mul x.1.toDigraph
      (unifProbMeasure x.1.n (by omega)) hcV hw (by norm_num : (0 : ℝ) < 2) hle
      (stExists_balanced_five_thirds hn4 _ (fun _ => rfl))
    have h2 := ballGraph_gamma_balanced_degWeighted_le hn4 (le_refl 2) hbi hball
      (π := unifProbMeasure x.1.n (by omega)) (fun _ => rfl)
    have hpow0 : ((x.1.n : ℝ) ^ (1 - (2 : ℝ) / ((2 : ℕ) : ℝ))) = 1 := by
      rw [show (1 - (2 : ℝ) / ((2 : ℕ) : ℝ)) = 0 by norm_num, Real.rpow_zero]
    rw [hpow0, mul_one] at h2
    dsimp only at h2
    dsimp only [cV, w] at h1
    linarith
  obtain ⟨hlen, hbal, hcut, hcomp⟩ := hacc Γ hbi β 2097152 hβ (by norm_num) hgam hsep
  have hsq : Real.sqrt 2097152 ≤ 1449 := by
    calc Real.sqrt 2097152 ≤ Real.sqrt (1449 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1449 := Real.sqrt_sq (by norm_num)
  have hB :
      1400000 * max β 1 * Real.sqrt 2097152 * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * max β 1 * (x.1.n : ℝ) * x.1.δEff ≤
      2100000000 * max β 1 * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * max β 1 * (x.1.n : ℝ) * x.1.δEff := by
    have hmb : 0 ≤ max β 1 := le_trans zero_le_one (le_max_right _ _)
    have h1 : 0 ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by positivity
    have h2 : 1400000 * max β 1 * Real.sqrt 2097152 ≤ 2100000000 * max β 1 := by
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 1400000 * max β 1)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 h1
    linarith
  refine ⟨hlen, hbal, hcut.trans hB, ?_⟩
  obtain ⟨W, hW_card, hW_comp⟩ := hcomp
  exact ⟨W, hW_card.trans hB, hW_comp⟩

/-- **(c2) 2D mixed disk–circle graphs with nesting height `L` corollary** of `tSpectralTaCut`:
ZERO ply, ZERO `√(log m)`! Returns a balanced separator of size
`O(max β 1 · √L · √(2m + n) + max β 1 · n · δEff)` in genuine `Õ(n + m)` Word-RAM time. -/
theorem tSpectralTaCut_mixedDiskCircle_2D_nested (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          ∀ (L : ℕ), 1 ≤ L →
          ∀ (isBall : Fin u.n → Bool) (c : Fin u.n → EuclideanSpace ℝ (Fin 2)) (r : Fin u.n → ℝ),
            (∀ v, 0 < r v) →
            (∀ u' v', Γ.Adj u' v' ↔
              u' ≠ v' ∧
                (mixedObj (isBall u') (c u') (r u') ∩
                  mixedObj (isBall v') (c v') (r v')).Nonempty) →
            HasNestingHeight isBall c r L →
            ∀ (β : ℝ), 0 < β →
              (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
                HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) →
              let B := 2100000000 * max β 1 * Real.sqrt (L : ℝ) *
                  Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
                2000000 * max β 1 * (u.n : ℝ) * u.δEff
              y.2.2.1.length = u.n ∧
              3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
              ((G.outBoundary S).card : ℝ) ≤ B ∧
              HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tSpectralTaCut_separatingDecomp a).mono fun x y hacc => ?_
  dsimp only
  intro hn4 Γ hbi L hL isBall c r hr hadj hnest β hβ hsep
  set d := x.1.toInvDegCutData
  set hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
  let cV : Fin x.1.n → ℝ := fun v => (d.cVNum v : ℝ) / (d.U : ℝ)
  let hcV : ∀ v : Fin x.1.n, 0 < cV v := stInvDeg_cV_pos x.1 x.2
  let w : Fin x.1.n → ℝ := fun v => ((deg Γ v : ℝ) + 1) ^ (-(2 : ℝ) / (2 : ℕ))
  have hw : ∀ v : Fin x.1.n, 0 < w v := fun v => Real.rpow_pos_of_pos (by positivity) _
  have hw_eq : ∀ v : Fin x.1.n, w v = ((deg Γ v : ℝ) + 1)⁻¹ := fun v => by
    dsimp only [w]
    rw [show (-(2 : ℝ) / ((2 : ℕ) : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hgam : d.targetGamma hd ≤ 2097152 * (L : ℝ) := by
    rw [stInvDeg_targetGamma_eq_vertexCost x.1 x.2]
    have hle : ∀ v : Fin x.1.n, cV v ≤ 2 * w v := fun v => by
      rw [hw_eq v]; exact (stInvDeg_cV_bounds x.1 x.2 hbi).2.1 v
    have h1 := stGammaKappa_vertexCost_le_mul x.1.toDigraph
      (unifProbMeasure x.1.n (by omega)) hcV hw (by norm_num : (0 : ℝ) < 2) hle
      (stExists_balanced_five_thirds hn4 _ (fun _ => rfl))
    have h2 := mixedBallSphere_nested_gamma_balanced_le hn4 (le_refl 2) hL hbi hr hadj hnest
      (π := unifProbMeasure x.1.n (by omega)) (fun _ => rfl)
    have hpow1 : ((L : ℝ) ^ ((2 : ℝ) / ((2 : ℕ) : ℝ))) = (L : ℝ) := by
      rw [show ((2 : ℝ) / ((2 : ℕ) : ℝ)) = 1 by norm_num, Real.rpow_one]
    have hpow0 : ((x.1.n : ℝ) ^ (1 - (2 : ℝ) / ((2 : ℕ) : ℝ))) = 1 := by
      rw [show (1 - (2 : ℝ) / ((2 : ℕ) : ℝ)) = 0 by norm_num, Real.rpow_zero]
    rw [hpow1, hpow0, mul_one] at h2
    dsimp only at h2
    dsimp only [cV, w] at h1
    linarith
  obtain ⟨hlen, hbal, hcut, hcomp⟩ :=
    hacc Γ hbi β (2097152 * (L : ℝ)) hβ (by nlinarith) hgam hsep
  have hsq : Real.sqrt (2097152 * (L : ℝ)) ≤ 1449 * Real.sqrt (L : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2097152)]
    have h1 : Real.sqrt 2097152 ≤ 1449 := by
      calc Real.sqrt 2097152 ≤ Real.sqrt (1449 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 1449 := Real.sqrt_sq (by norm_num)
    exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hB :
      1400000 * max β 1 * Real.sqrt (2097152 * (L : ℝ)) *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * max β 1 * (x.1.n : ℝ) * x.1.δEff ≤
      2100000000 * max β 1 * Real.sqrt (L : ℝ) * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * max β 1 * (x.1.n : ℝ) * x.1.δEff := by
    have hmb : 0 ≤ max β 1 := le_trans zero_le_one (le_max_right _ _)
    have h1 : 0 ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by positivity
    have h2 : 1400000 * max β 1 * Real.sqrt (2097152 * (L : ℝ)) ≤
        2100000000 * max β 1 * Real.sqrt (L : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 1400000 * max β 1)
      have hml : 0 ≤ max β 1 * Real.sqrt (L : ℝ) := mul_nonneg hmb (Real.sqrt_nonneg _)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 h1
    linarith
  refine ⟨hlen, hbal, hcut.trans hB, ?_⟩
  obtain ⟨W, hW_card, hW_comp⟩ := hcomp
  exact ⟨W, hW_card.trans hB, hW_comp⟩

/-- **(c3) 2D mixed disk–circle graphs excluding `K_5^{(1)}` corollary** of `tSpectralTaCut`:
ZERO nesting height `L`, ZERO ply, ZERO `√(log m)`! Returns a balanced separator of size
`O(max β 1 · √(2m + n) + max β 1 · n · δEff)` in genuine `Õ(n + m)` Word-RAM time. -/
theorem tSpectralTaCut_mixedDiskCircle_2D_k5Free (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (Γ : SimpleGraph (Fin u.n)), IsBidirectedOf G Γ →
          IsMixedBallSphereGraph 2 Γ →
          IsKSubdivInducedMinorFree 5 Γ →
          ∀ (β : ℝ), 0 < β →
            (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
              HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) →
            let B := (5 : ℝ) * 10 ^ 13 * max β 1 * Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              2000000 * max β 1 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tSpectralTaCut_separatingDecomp a).mono fun x y hacc => ?_
  dsimp only
  intro hn4 Γ hbi _hmix hfree β hβ hsep
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog100 : Real.log (4 * (5 : ℝ) ^ 2) ≤ 7 := by
    have h1 : Real.log (4 * (5 : ℝ) ^ 2) ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlog_nn : 0 ≤ Real.log (4 * (5 : ℝ) ^ 2) := Real.log_nonneg (by norm_num)
  have hgam0 := stKSubdiv_targetGamma_le x.2 hn4 hbi (by decide : 2 ≤ 5) hfree
  have hgam : x.1.toInvDegCutData.targetGamma (UnifiedVertexCutData.toInvDegCutData_valid x.2) ≤
      (30428160 : ℝ) ^ 2 := by
    dsimp only at hgam0
    push_cast at hgam0
    have h1 : 1536 * (5 : ℝ) * Real.log (4 * (5 : ℝ) ^ 2) ≤ 1536 * 5 * 7 := by nlinarith
    have h2 : (1536 * (5 : ℝ) * Real.log (4 * (5 : ℝ) ^ 2)) ^ 2 ≤ (1536 * 5 * 7 : ℝ) ^ 2 := by
      nlinarith
    nlinarith
  obtain ⟨hlen, hbal, hcut, hcomp⟩ := hacc Γ hbi β ((30428160 : ℝ) ^ 2) hβ (by norm_num) hgam hsep
  have hB :
      1400000 * max β 1 * Real.sqrt ((30428160 : ℝ) ^ 2) *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * max β 1 * (x.1.n : ℝ) * x.1.δEff ≤
      (5 : ℝ) * 10 ^ 13 * max β 1 * Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * max β 1 * (x.1.n : ℝ) * x.1.δEff := by
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30428160)]
    have hmb : 0 ≤ max β 1 := le_trans zero_le_one (le_max_right _ _)
    have h1 : 0 ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by positivity
    nlinarith
  refine ⟨hlen, hbal, hcut.trans hB, ?_⟩
  obtain ⟨W, hW_card, hW_comp⟩ := hcomp
  exact ⟨W, hW_card.trans hB, hW_comp⟩

/-! ### Section 5(d): `K_h`-Minor-Free Region-Intersection Graphs (ZERO `√(log m)`) -/

/-- **(d1) `K_h`-minor-free region-intersection graphs corollary** of `tSpectralTaCut`:
for EVERY region-intersection graph `Γ` over a `K_h`-minor-free host graph (`2 ≤ h`, `4 ≤ n`)
admitting weak-diameter `β`-separating decompositions at scale `1/10`, returns a balanced separator
of size `O(max β 1 · h · log(4 h²) · √(2m + n) + max β 1 · n · δEff)` in genuine `Õ(n + m)`
Word-RAM time with **ZERO `√(log m)` factor**. -/
theorem tSpectralTaCut_regionIntersection (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (N h : ℕ), 2 ≤ h →
        ∀ (H_host : SimpleGraph (Fin N)) (Γ : SimpleGraph (Fin u.n)),
          IsBidirectedOf G Γ →
          IsKhMinorFree H_host h →
          IsRegionIntersectionGraph H_host Γ →
          ∀ (β : ℝ), 0 < β →
            (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
              HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) β) →
            let B := (13 : ℝ) * 10 ^ 11 * max β 1 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2) *
                Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
              2000000 * max β 1 * (u.n : ℝ) * u.δEff
            y.2.2.1.length = u.n ∧
            3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
            ((G.outBoundary S).card : ℝ) ≤ B ∧
            HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tSpectralTaCut_separatingDecomp a).mono fun x y hacc => ?_
  dsimp only
  intro hn4 N h hh H_host Γ hbi hfree hreg β hβ hsep
  set d := x.1.toInvDegCutData
  set hd := UnifiedVertexCutData.toInvDegCutData_valid x.2
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (4 * (h : ℝ) ^ 2) := by
    have h4 : (4 : ℝ) ≤ 4 * (h : ℝ) ^ 2 := by nlinarith
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4
    have hlog4 : (1 : ℝ) < Real.log 4 := by
      have he : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
    linarith
  have hgam : d.targetGamma hd ≤
      320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2 :=
    stKSubdiv_targetGamma_le x.2 hn4 hbi hh
      (regionIntersection_isKSubdivInducedMinorFree hfree hreg)
  have hγ_ub_ge1 : (1 : ℝ) ≤ 320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2 := by
    have : (1 : ℝ) ≤ 1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2) := by nlinarith
    nlinarith
  obtain ⟨hlen, hbal, hcut, hcomp⟩ := hacc Γ hbi β
    (320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2) hβ hγ_ub_ge1 hgam hsep
  have hsq : Real.sqrt (320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2) ≤
      566 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 320000), Real.sqrt_sq (by nlinarith)]
    have h1 : Real.sqrt 320000 ≤ 566 := by
      calc Real.sqrt 320000 ≤ Real.sqrt (566 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 566 := Real.sqrt_sq (by norm_num)
    exact mul_le_mul_of_nonneg_right h1 (by nlinarith)
  have hB :
      1400000 * max β 1 *
          Real.sqrt (320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2) *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * max β 1 * (x.1.n : ℝ) * x.1.δEff ≤
      (13 : ℝ) * 10 ^ 11 * max β 1 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2) *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * max β 1 * (x.1.n : ℝ) * x.1.δEff := by
    have hmb : 0 ≤ max β 1 := le_trans zero_le_one (le_max_right _ _)
    have h1 : 0 ≤ Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) := by positivity
    have h2 : 1400000 * max β 1 *
          Real.sqrt (320000 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2)) ^ 2) ≤
        1400000 * max β 1 * (566 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2))) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h3 : 1400000 * max β 1 * (566 * (1536 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2))) ≤
        (13 : ℝ) * 10 ^ 11 * max β 1 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2) := by
      have hp : 0 ≤ max β 1 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2) :=
        mul_nonneg (mul_nonneg hmb (by linarith)) (by linarith)
      linarith
    have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) h1
    linarith
  refine ⟨hlen, hbal, hcut.trans hB, ?_⟩
  obtain ⟨W, hW_card, hW_comp⟩ := hcomp
  exact ⟨W, hW_card.trans hB, hW_comp⟩

/-- **(d2) `K_h`-minor-free region-intersection graphs (`β = h²`)** of `tSpectralTaCut`:
gives **`O(h³ · log(4 h²) · √(2m + n) + h² · n · δEff)`** with **ZERO `√(log m)` factor** in
genuine `Õ(n + m)` Word-RAM time! -/
theorem tSpectralTaCut_regionIntersection_h2 (a : ℕ) :
    SolvesNearLinearMC UnifiedVertexCutInput
      (fun x y =>
        let u := x.1
        let G := u.toDigraph
        let S := Output.cutSet (n := u.n) y
        let π := unifProbMeasure u.n (by have : 2 ≤ u.n := x.2.n_ge_two; omega)
        4 ≤ u.n →
        ∀ (N h : ℕ), 2 ≤ h →
        ∀ (H_host : SimpleGraph (Fin N)) (Γ : SimpleGraph (Fin u.n)),
          IsBidirectedOf G Γ →
          IsKhMinorFree H_host h →
          IsRegionIntersectionGraph H_host Γ →
          (∀ (ℓ : Fin u.n → ℝ), (∀ v, 0 ≤ ℓ v) →
            HasWeakDiamSeparatingDecomp Γ ℓ (1 / 10) ((h : ℝ) ^ 2)) →
          let B := (13 : ℝ) * 10 ^ 11 * (h : ℝ) ^ 3 * Real.log (4 * (h : ℝ) ^ 2) *
              Real.sqrt (2 * (u.m : ℝ) + (u.n : ℝ)) +
            2000000 * (h : ℝ) ^ 2 * (u.n : ℝ) * u.δEff
          y.2.2.1.length = u.n ∧
          3 * u.n ≤ 838860800 * min S.card Sᶜ.card ∧
          ((G.outBoundary S).card : ℝ) ≤ B ∧
          HasComponentSeparator Γ π B (1 - 3 / 838860800)) a := by
  refine (tSpectralTaCut_regionIntersection a).mono fun x y hacc => ?_
  dsimp only
  intro hn4 N h hh H_host Γ hbi hfree hreg hsep
  have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh2_ge1 : (1 : ℝ) ≤ (h : ℝ) ^ 2 := by nlinarith
  have hres := hacc hn4 N h hh H_host Γ hbi hfree hreg ((h : ℝ) ^ 2) (by nlinarith) hsep
  rw [max_eq_left hh2_ge1] at hres
  have hEq :
      (13 : ℝ) * 10 ^ 11 * (h : ℝ) ^ 2 * (h : ℝ) * Real.log (4 * (h : ℝ) ^ 2) *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * (h : ℝ) ^ 2 * (x.1.n : ℝ) * x.1.δEff =
      (13 : ℝ) * 10 ^ 11 * (h : ℝ) ^ 3 * Real.log (4 * (h : ℝ) ^ 2) *
          Real.sqrt (2 * (x.1.m : ℝ) + (x.1.n : ℝ)) +
        2000000 * (h : ℝ) ^ 2 * (x.1.n : ℝ) * x.1.δEff := by ring
  simpa only [hEq] using hres

end BlockFlow.Word.DirectedSpectral
