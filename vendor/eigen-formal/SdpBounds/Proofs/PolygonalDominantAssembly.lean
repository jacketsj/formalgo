import SdpBounds.Proofs.DominantRibbonAssembly
import SdpBounds.Proofs.PolygonalCapPole
import SdpBounds.Proofs.PolygonalSquareEnergyBound
import SdpBounds.Proofs.PolygonalStripEnergyBound

/-!
# Dominant-component assembly from the polygonal complex atlas

This file joins the independently constructed square and strip Sobolev
packages.  Once the strict Euclidean charts belong to the polygonal complex
atlas and the selected low-pole point lies in a cap interior, every analytic
field of `RibbonAnalyticAssembly.Data` is now an explicit theorem.
-/

open scoped BigOperators ENNReal Manifold ContDiff Topology unitInterval
  RealInnerProductSpace

namespace SdpBounds
namespace PolygonalDominantAssembly

open Jacobians Jacobians.Dolbeault MeasureTheory
open Multigraph
open PolygonalEnergyCells
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- Fully assembled dominant-component ribbon data from one centered
low-pole meromorphic map. -/
noncomputable def dataOfCenteredMap
    (g : ℕ)
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (hsquareChart :
      ∀ v : ComponentVertex B c,
        PolygonalComponentStrictCharts.squareChart B c v ∈
          atlas ℂ (ComponentSurface B c))
    (hbandChart :
      ∀ e : ComponentEdge B c,
        PolygonalComponentStrictCharts.bandChart B c e ∈
          atlas ℂ (ComponentSurface B c))
    (P : ComponentSurface B c)
    (hPsquare :
      ∀ (v : G.Vertex) (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (hPband :
      ∀ (e : G.Edge)
        (p : PolygonalInteriorCharts.OpenBandRectangleCell B e),
        P.1 ≠ PolygonalInteriorCharts.openBandMap B e p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1)))
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (hd : d ≤ genus (ComponentSurface B c) + 1)
    (hgenus : genus (ComponentSurface B c) ≤ g)
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1)
    (hcenter :
      ∑ v : G.Vertex,
        ∫ p,
          DominantRibbonFunctions.vertexFunction B c
            (DominantRibbonFunctions.centeredMap q a)
            (DominantRibbonFunctions.outsideValue a) v p
          ∂SquareEstimate.squareMeasure = 0) :
    RibbonAnalyticAssembly.Data G g B := by
  let S :=
    PolygonalSquareEnergyBound.squareDataOfDegree
      B c hsquareChart P hPsquare q hq hnc d hpoles a ha
  let T :=
    PolygonalStripEnergyBound.rectangleDataOfDegree
      B c hsquareChart hbandChart P hPsquare hPband
      q hq hnc d hpoles a ha
  have hdg : d ≤ g + 1 := by omega
  have hsquare :
      (∑ v,
        VertexSquareAssembly.Data.squareEnergy
          S.toVertexSquareData v) ≤
        8 * Real.pi * (g + 1) := by
    calc
      _ ≤ 8 * Real.pi * d := by
        simpa only [S,
          PolygonalSquareEnergyBound.vertexSquareDataOfDegree] using
          (PolygonalSquareEnergyBound.vertexSquareData_sum_energy_le_degree
            B c hsquareChart P hPsquare q hq
            hnc d hpoles a ha)
      _ ≤ 8 * Real.pi * (g + 1) := by
        exact mul_le_mul_of_nonneg_left
          (by exact_mod_cast hdg)
          (mul_nonneg (by norm_num) Real.pi_nonneg)
  have hband :
      (∑ e, T.toRectangleBandData.bandEnergy e) ≤
        8 * Real.pi * (g + 1) := by
    calc
      _ ≤ 8 * Real.pi * d := by
        simpa only [T,
          PolygonalStripEnergyBound.rectangleBandDataOfDegree] using
          (PolygonalStripEnergyBound.sum_rectangleBandData_bandEnergy_le_degree
            B c hsquareChart hbandChart P hPsquare hPband
            q hq hnc d hpoles a ha)
      _ ≤ 8 * Real.pi * (g + 1) := by
        exact mul_le_mul_of_nonneg_left
          (by exact_mod_cast hdg)
          (mul_nonneg (by norm_num) Real.pi_nonneg)
  have hS :
      ∀ (v : G.Vertex) (p : unitInterval × unitInterval),
        S.F v (p.1, p.2) =
          DominantRibbonFunctions.vertexFunction B c
            (DominantRibbonFunctions.centeredMap q a)
            (DominantRibbonFunctions.outsideValue a) v p := by
    intro v p
    change
      PolygonalSquarePullbacks.globalAmbientMap
          B c q a v ((p.1 : ℝ), (p.2 : ℝ)) =
        DominantRibbonFunctions.vertexFunction B c
          (DominantRibbonFunctions.centeredMap q a)
          (DominantRibbonFunctions.outsideValue a) v p
    unfold PolygonalSquarePullbacks.globalAmbientMap
    rw [show ((p.1 : ℝ), (p.2 : ℝ)) =
        RibbonCollarCompatibility.unitSquareCoe p by rfl,
      RibbonCollarCompatibility.ambientExtension_unitSquareCoe]
    rfl
  have hT :
      ∀ (e : G.Edge) (p : unitInterval × unitInterval),
        T.F e (p.1, p.2) =
          DominantRibbonFunctions.stripFunction B c
            (DominantRibbonFunctions.centeredMap q a)
            (DominantRibbonFunctions.outsideValue a) e p := by
    intro e p
    change
      PolygonalStripPullbacks.globalF B c q a e
          ((p.1 : ℝ), (p.2 : ℝ)) =
        DominantRibbonFunctions.stripFunction B c
          (DominantRibbonFunctions.centeredMap q a)
          (DominantRibbonFunctions.outsideValue a) e p
    unfold PolygonalStripPullbacks.globalF
      PolygonalStripPullbacks.normalizedAmbientMap
    rw [show ((p.1 : ℝ), (p.2 : ℝ)) =
        RibbonCollarCompatibility.unitSquareCoe p by rfl,
      RibbonCollarCompatibility.ambientExtension_unitSquareCoe]
  exact
    DominantRibbonAssembly.ofInteriorPullbacks
      g B c
      (DominantRibbonFunctions.centeredMap q a)
      (CenteredLowPole.continuous_centeredSphereMap q a ha)
      (DominantRibbonFunctions.outsideValue a)
      S T hS hT hcenter hsquare hband

/-- The complete dominant-component construction once the natural
polygonal complex structure and its genus bound are available.  The pole,
meromorphic map, proper-map degree, and Hersch parameter are all produced
here; none of them is an input to the statement. -/
theorem nonempty_data_of_polygonalAtlas
    [Nonempty G.Vertex]
    (g : ℕ)
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (hsquareChart :
      ∀ v : ComponentVertex B c,
        PolygonalComponentStrictCharts.squareChart B c v ∈
          atlas ℂ (ComponentSurface B c))
    (hbandChart :
      ∀ e : ComponentEdge B c,
        PolygonalComponentStrictCharts.bandChart B c e ∈
          atlas ℂ (ComponentSurface B c))
    (hgenus : genus (ComponentSurface B c) ≤ g) :
    Nonempty (RibbonAnalyticAssembly.Data G g B) := by
  obtain ⟨P, hPsquare, hPband⟩ :=
    PolygonalCapPole.exists_point B c
  obtain ⟨q, d, a, hq, hnc, hpoles, hd, ha, _hcont,
      _hunit, _hout, _hvertex, hcenter, _hstrip⟩ :=
    DominantRibbonFunctions.exists_centered_continuous_cellFunctions_at
      B c P hdominant
  exact ⟨dataOfCenteredMap
    g B c hsquareChart hbandChart P hPsquare hPband
    q hq hnc d hpoles hd hgenus a ha hcenter⟩

end PolygonalDominantAssembly
end SdpBounds
