import SdpBounds.Proofs.CenteredVertexSquares
import SdpBounds.Proofs.CapMetricGluing
import SdpBounds.Proofs.ConstantRibbonAssembly
import SdpBounds.Proofs.ContinuousRibbonAssembly
import SdpBounds.Proofs.Internal.EmbeddingSDP
import SdpBounds.Proofs.Internal.RotationSystem
import SdpBounds.Proofs.FiniteReduction
import SdpBounds.Proofs.PolygonalComplexAtlasConstruction
import SdpBounds.Proofs.PolygonalSurfaceComponents
import SdpBounds.Proofs.PolygonalSurfaceQuotient
import SdpBounds.Proofs.RibbonCellComplex
import SdpBounds.Proofs.RibbonBandGluing
import SdpBounds.Proofs.RibbonBoundarySegments
import SdpBounds.Proofs.SdpAttainment
import SdpBounds.Proofs.StereographicConformal
import SdpBounds.Proofs.UniversalFallback

/-!
# Proof assembly

All finite SDP duality, Hersch centering, low-pole meromorphic input, local
square/collar/band estimates, and numerical bookkeeping are assembled here.

The finite rotation-system blueprint is realized by the explicit closed
polygonal Riemann surface.  Its cellular period presentation bounds the
analytic genus by twice the rotation genus.  The final numerical bookkeeping
gives the explicit constants `1824 * π` and `1008 * π`.
-/

namespace SdpBounds

open Multigraph

/-- Internal interface between the explicit polygonal construction and the
finite SDP argument.  It is discharged below by
`dominantRibbonRealization`. -/
def RibbonRealizationProperty : Prop :=
  ∀ (G : Multigraph) (g : ℕ),
    Nonempty G.Edge →
    2 ≤ Fintype.card G.Vertex →
    g + 1 < Fintype.card G.Vertex →
    ∀ (B : RibbonBlueprint G), B.genus ≤ g →
    Nonempty (RibbonAnalyticAssembly.Data G (2 * g) B)

/-- The only realization case not supplied by componentwise constants:
one rotation-system component contains strictly more than half of all
vertices. -/
def DominantRibbonRealizationProperty : Prop :=
  ∀ (G : Multigraph) (g : ℕ),
    Nonempty G.Edge →
    2 ≤ Fintype.card G.Vertex →
    g + 1 < Fintype.card G.Vertex →
    ∀ (B : RibbonBlueprint G), B.genus ≤ g →
    ∀ c : B.rotationSystem.Component,
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c →
      Nonempty (RibbonAnalyticAssembly.Data G (2 * g) B)

/-- The dominant realization property furnished by the canonical
polygonal atlas and its explicit cellular genus comparison. -/
theorem dominantRibbonRealization :
    DominantRibbonRealizationProperty := by
  intro G g _hEdge hn _hlarge B hBg c hdominant
  letI : Nonempty G.Vertex :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by omega) hn)
  let A :=
    PolygonalComplexAtlasConstruction.canonicalCertificate
      B c hn hdominant
  exact
    PolygonalComplexCertificate.nonempty_dominant_data
      B hBg c hdominant A

/-- It is enough to realize the unique possible component containing more
than half the vertices.  If there is no such component, the sharp finite
Hersch construction gives a centered componentwise-constant unit map and
therefore a zero-energy ribbon realization. -/
theorem ribbonRealization_of_dominant
    (hdominant : DominantRibbonRealizationProperty) :
    RibbonRealizationProperty := by
  intro G g hEdge hn hlarge B hBg
  letI : Nonempty G.Vertex :=
    Fintype.card_pos_iff.mp (lt_of_lt_of_le (by omega) hn)
  by_cases hdom :
      ∃ c : B.rotationSystem.Component,
        Fintype.card G.Vertex <
          2 * ComponentSphereCentering.componentSize
            B.rotationSystem c
  · obtain ⟨c, hc⟩ := hdom
    exact hdominant G g hEdge hn hlarge B hBg c hc
  · obtain ⟨D⟩ :=
      ConstantRibbonAssembly.nonempty_data_of_components_le_half
        (2 * g) B (fun c => by
          have hc :
              ¬Fintype.card G.Vertex <
                2 * ComponentSphereCentering.componentSize
                  B.rotationSystem c := by
            intro h
            exact hdom ⟨c, h⟩
          omega)
    exact ⟨D.toRibbonAnalyticData⟩

/-- The global realization property produces the geometric certificate
needed for every fractional matching.  This is a noncomputable selection
function because both the ribbon blueprint and its realization are obtained
from existential theorems. -/
noncomputable def geometricCertificates_of_ribbonRealization
    (hrealize : RibbonRealizationProperty)
    {G : Multigraph} {g : ℕ}
    (hEdge : Nonempty G.Edge)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hlarge : g + 1 < Fintype.card G.Vertex)
    (hemb : G.EmbeddableInOrientableGenus g) :
    ∀ a, G.IsFractionalMatching a →
      GeometricCertificate G (2 * g) a := by
  intro a ha
  let B : RibbonBlueprint G :=
    Classical.choose (exists_ribbonBlueprint hemb a ha)
  have hB :=
    Classical.choose_spec (exists_ribbonBlueprint hemb a ha)
  have hBg : B.genus ≤ g := hB.1
  have haw : ∀ e, a e ≤ 2 * B.width e := hB.2
  let R : RibbonAnalyticAssembly.Data G (2 * g) B :=
    Classical.choice (hrealize G g hEdge hn hlarge B hBg)
  exact R.certificate a ha B haw

/-- Theorem 1.3 with the explicit constant produced by the construction. -/
theorem unrestrictedGenusBound_of_ribbonRealization
    (hrealize : RibbonRealizationProperty)
    (G : Multigraph) (g : ℕ)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hemb : G.EmbeddableInOrientableGenus g) :
    G.gamma ≤
      (1824 * Real.pi) * (g + 1) / Fintype.card G.Vertex := by
  cases isEmpty_or_nonempty G.Edge with
  | inl hEmpty =>
      letI : IsEmpty G.Edge := hEmpty
      exact
        (UniversalFallback.gamma_le_zero_of_isEmpty_edge hn).trans
          (by positivity)
  | inr hEdge =>
      by_cases hsmall : Fintype.card G.Vertex ≤ g + 1
      · refine
          (UniversalFallback.gamma_le_three_genus_div_card
            hn hsmall).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hπ := Real.pi_gt_three
        have hg : (0 : ℝ) ≤ (g : ℝ) + 1 := by positivity
        nlinarith
      · have hlarge : g + 1 < Fintype.card G.Vertex := by omega
        exact FiniteReduction.unrestricted_of_geometric_certificates hn
          (geometricCertificates_of_ribbonRealization
            hrealize hEdge hn hlarge hemb) |>.trans (by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have hπ := Real.pi_pos
              have hg : (0 : ℝ) ≤ g := by positivity
              push_cast
              nlinarith)

/-- The estimate in Theorem 1.4, valid for every `ξ ≥ 1`. -/
theorem centeredGenusBound_of_ribbonRealization
    (hrealize : RibbonRealizationProperty)
    (G : Multigraph) (g : ℕ) (ξ : ℝ)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hξ : 1 ≤ ξ)
    (hemb : G.EmbeddableInOrientableGenus g) :
    G.gammaXi ξ ≤
      (1008 * Real.pi) * (g + 1) / Fintype.card G.Vertex := by
  cases isEmpty_or_nonempty G.Edge with
  | inl hEmpty =>
      letI : IsEmpty G.Edge := hEmpty
      exact
        (UniversalFallback.gammaXi_le_zero_of_isEmpty_edge
          hn hξ).trans (by positivity)
  | inr hEdge =>
      by_cases hsmall : Fintype.card G.Vertex ≤ g + 1
      · refine
          (UniversalFallback.gammaXi_le_three_genus_div_card
            hn hξ hsmall).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hπ := Real.pi_gt_three
        have hg : (0 : ℝ) ≤ (g : ℝ) + 1 := by positivity
        nlinarith
      · have hlarge : g + 1 < Fintype.card G.Vertex := by omega
        exact FiniteReduction.centered_of_geometric_certificates hn hξ
          (geometricCertificates_of_ribbonRealization
            hrealize hEdge hn hlarge hemb) |>.trans (by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have hπ := Real.pi_pos
              have hg : (0 : ℝ) ≤ g := by positivity
              push_cast
              nlinarith)

/-- At `ξ = 1`, the centered SDP attains its infimum with every squared
vertex norm exactly `1 / |V|`. -/
theorem pointwiseNormMinimizer_fromFiniteSdp
    (G : Multigraph) (hn : 2 ≤ Fintype.card G.Vertex) :
    ∃ f y,
      G.Feasible f y ∧
      G.PointwiseNormBound 1 f ∧
      G.potentialCost y = G.gammaXi 1 ∧
      ∀ v, normSq (f v) = 1 / Fintype.card G.Vertex :=
  SdpAttainment.exists_pointwiseNorm_minimizer G hn

/-- The fully discharged unrestricted bound. -/
theorem unrestrictedGenusBound_fromConstruction
    (G : Multigraph) (g : ℕ)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hemb : G.EmbeddableInOrientableGenus g) :
    G.gamma ≤
      (1824 * Real.pi) * (g + 1) / Fintype.card G.Vertex :=
  unrestrictedGenusBound_of_ribbonRealization
    (ribbonRealization_of_dominant dominantRibbonRealization)
    G g hn hemb

/-- The fully discharged centered bound. -/
theorem centeredGenusBound_fromConstruction
    (G : Multigraph) (g : ℕ) (ξ : ℝ)
    (hn : 2 ≤ Fintype.card G.Vertex)
    (hξ : 1 ≤ ξ)
    (hemb : G.EmbeddableInOrientableGenus g) :
    G.gammaXi ξ ≤
      (1008 * Real.pi) * (g + 1) / Fintype.card G.Vertex :=
  centeredGenusBound_of_ribbonRealization
    (ribbonRealization_of_dominant dominantRibbonRealization)
    G g ξ hn hξ hemb

end SdpBounds
