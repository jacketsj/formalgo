import SdpBounds.Proofs.DominantComponentCenteredMap
import SdpBounds.Proofs.PolygonalRibbonStrip

/-!
# Cell functions induced by a dominant-component map

A map on the dominant component is evaluated on the literal square and
collar--band--collar parameterizations.  Every other graph component is
assigned one common value.  This file proves continuity, the unit constraint,
and the exact global square-average identity before any derivative or energy
bookkeeping is introduced.
-/

open scoped BigOperators unitInterval RealInnerProductSpace
  Manifold ContDiff Topology

namespace SdpBounds
namespace DominantRibbonFunctions

open Multigraph MeasureTheory
open PolygonalSurfaceComponents
open Jacobians Jacobians.Dolbeault

variable {G : Multigraph}

/-- The centered sphere map selected on the dominant component. -/
noncomputable def centeredMap
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [Nonempty X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    (q : MeromorphicFunction X) (a : CenteredLowPole.Sphere3) :
    X → CenteredLowPole.Sphere3 :=
  fun x => Hersch.transform a (CenteredLowPole.sphereMap q x)

/-- Common value used on all components outside the dominant one. -/
noncomputable def outsideValue
    (a : CenteredLowPole.Sphere3) :
    CenteredLowPole.Sphere3 :=
  Hersch.transform a StandardSphere.north

/-- Pull a component map back to each vertex square, extending it by a
constant on every other component. -/
noncomputable def vertexFunction
    {E : Type*}
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E)
    (z : E)
    (v : G.Vertex)
    (p : unitInterval × unitInterval) : E :=
  if h : B.rotationSystem.componentOf v = c then
    F (PolygonalComponentSquareMeasure.componentSquareMap
      B c ⟨v, h⟩ p)
  else z

/-- Pull the component map back to the exact normalized strip around each
edge, again extending by the common outside value. -/
noncomputable def stripFunction
    {E : Type*}
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E)
    (z : E)
    (e : G.Edge)
    (p : unitInterval × unitInterval) : E :=
  if h : B.rotationSystem.componentOf (G.source e) = c then
    F (PolygonalRibbonStrip.componentStripMap B c e h p)
  else z

theorem continuous_vertexFunction
    {E : Type*} [TopologicalSpace E]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E)
    (hF : Continuous F)
    (z : E)
    (v : G.Vertex) :
    Continuous (vertexFunction B c F z v) := by
  classical
  by_cases h : B.rotationSystem.componentOf v = c
  · rw [show vertexFunction B c F z v =
        fun p =>
          F (PolygonalComponentSquareMeasure.componentSquareMap
            B c ⟨v, h⟩ p) by
      funext p
      simp [vertexFunction, h]]
    exact hF.comp
      (PolygonalComponentSquareMeasure.continuous_componentSquareMap
        B c ⟨v, h⟩)
  · rw [show vertexFunction B c F z v =
        fun _p : unitInterval × unitInterval => z by
      funext p
      simp [vertexFunction, h]]
    exact continuous_const

theorem continuous_stripFunction
    {E : Type*} [TopologicalSpace E]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E)
    (hF : Continuous F)
    (z : E)
    (e : G.Edge) :
    Continuous (stripFunction B c F z e) := by
  classical
  by_cases h :
      B.rotationSystem.componentOf (G.source e) = c
  · rw [show stripFunction B c F z e =
        fun p =>
          F (PolygonalRibbonStrip.componentStripMap B c e h p) by
      funext p
      simp [stripFunction, h]]
    exact hF.comp
      (PolygonalRibbonStrip.continuous_componentStripMap B c e h)
  · rw [show stripFunction B c F z e =
        fun _p : unitInterval × unitInterval => z by
      funext p
      simp [stripFunction, h]]
    exact continuous_const

theorem normSq_vertexFunction
    {E : Type*} [Norm E]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E)
    (z : E)
    (hF : ∀ x, normSq (F x) = 1)
    (hz : normSq z = 1)
    (v : G.Vertex) (p : unitInterval × unitInterval) :
    normSq (vertexFunction B c F z v p) = 1 := by
  classical
  by_cases h : B.rotationSystem.componentOf v = c
  · simp only [vertexFunction, dif_pos h]
    exact hF _
  · simp only [vertexFunction, dif_neg h]
    exact hz

theorem normSq_stripFunction
    {E : Type*} [Norm E]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E)
    (z : E)
    (hF : ∀ x, normSq (F x) = 1)
    (hz : normSq z = 1)
    (e : G.Edge) (p : unitInterval × unitInterval) :
    normSq (stripFunction B c F z e p) = 1 := by
  classical
  by_cases h :
      B.rotationSystem.componentOf (G.source e) = c
  · simp only [stripFunction, dif_pos h]
    exact hF _
  · simp only [stripFunction, dif_neg h]
    exact hz

/-- The square integral of the extended cell function is exactly the
component integral used in `componentExtendedValue`. -/
theorem integral_vertexFunction
    {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E)
    (z : E)
    (v : G.Vertex) :
    (∫ p, vertexFunction B c F z v p
        ∂SquareEstimate.squareMeasure) =
      DominantComponentCenteredMap.componentExtendedValue B c
        (fun w =>
          ∫ p,
            F (PolygonalComponentSquareMeasure.componentSquareMap
              B c w p)
            ∂SquareEstimate.squareMeasure)
        z v := by
  classical
  by_cases h : B.rotationSystem.componentOf v = c
  · have hfun :
        vertexFunction B c F z v =
          fun p =>
            F (PolygonalComponentSquareMeasure.componentSquareMap
              B c ⟨v, h⟩ p) := by
        funext p
        simp [vertexFunction, h]
    rw [hfun]
    simp [DominantComponentCenteredMap.componentExtendedValue, h]
  · have hfun :
        vertexFunction B c F z v =
          fun _p : unitInterval × unitInterval => z := by
        funext p
        simp [vertexFunction, h]
    rw [hfun]
    simp only [DominantComponentCenteredMap.componentExtendedValue,
      dif_neg h]
    rw [integral_const, probReal_univ, one_smul]

/-- Exact centering of all pulled-back vertex-square averages. -/
theorem sum_integral_vertexFunction_eq_zero
    {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (F : ComponentSurface B c → E)
    (z : E)
    (hcenter :
      ∑ v : G.Vertex,
        DominantComponentCenteredMap.componentExtendedValue B c
          (fun w =>
            ∫ p,
              F (PolygonalComponentSquareMeasure.componentSquareMap
                B c w p)
              ∂SquareEstimate.squareMeasure)
          z v = 0) :
    (∑ v : G.Vertex,
      ∫ p, vertexFunction B c F z v p
        ∂SquareEstimate.squareMeasure) = 0 := by
  simpa only [integral_vertexFunction B c F z] using hcenter

/-- The dominant-component Hersch theorem already supplies continuous
unit-valued functions on every literal vertex square and every exact
collar--band--collar strip, with the global square averages summing to
zero.  Derivatives and the degree--energy estimate are intentionally kept
out of this statement. -/
theorem exists_centered_continuous_cellFunctions
    [Nonempty G.Vertex]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)] :
    ∃ (P : ComponentSurface B c)
        (q : MeromorphicFunction (ComponentSurface B c)) (d : ℕ)
        (a : CenteredLowPole.Sphere3),
      q ∈ linearSystem
          (Finsupp.single P
            ((genus (ComponentSurface B c) : ℤ) + 1)) ∧
      ¬ IsGermConstant q ∧
      polesCount q = (d : ℤ) ∧
      d ≤ genus (ComponentSurface B c) + 1 ∧
      normSq a < 1 ∧
      Continuous (centeredMap q a) ∧
      (∀ x, normSq (centeredMap q a x) = 1) ∧
      normSq (outsideValue a) = 1 ∧
      (∀ v, Continuous
        (vertexFunction B c (centeredMap q a)
          (outsideValue a) v)) ∧
      (∑ v : G.Vertex,
        ∫ p,
          vertexFunction B c (centeredMap q a)
            (outsideValue a) v p
          ∂SquareEstimate.squareMeasure) = 0 ∧
      ∀ e, Continuous
        (stripFunction B c (centeredMap q a)
          (outsideValue a) e) := by
  obtain ⟨P, q, d, a, hq, hnconst, hpoles, hdegree, ha,
    hunit, hout, hcenter⟩ :=
    DominantComponentCenteredMap.exists_centered_globalSquareAverages
      B c hdominant
  have hcont : Continuous (centeredMap q a) := by
    exact CenteredLowPole.continuous_centeredSphereMap q a ha
  refine ⟨P, q, d, a, hq, hnconst, hpoles, hdegree, ha,
    hcont, hunit, hout, ?_, ?_, ?_⟩
  · intro v
    exact continuous_vertexFunction B c (centeredMap q a)
      hcont (outsideValue a) v
  · apply sum_integral_vertexFunction_eq_zero
    exact hcenter
  · intro e
    exact continuous_stripFunction B c (centeredMap q a)
      hcont (outsideValue a) e

/-- Prescribed-pole version of
`exists_centered_continuous_cellFunctions`.  This is the form used by the
polygonal energy assembly: choosing `P` in a cap interior ensures that all
strict square and band coordinate representatives are finite. -/
theorem exists_centered_continuous_cellFunctions_at
    [Nonempty G.Vertex]
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (P : ComponentSurface B c)
    (hdominant :
      Fintype.card G.Vertex <
        2 * ComponentSphereCentering.componentSize
          B.rotationSystem c)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)] :
    ∃ (q : MeromorphicFunction (ComponentSurface B c)) (d : ℕ)
        (a : CenteredLowPole.Sphere3),
      q ∈ linearSystem
          (Finsupp.single P
            ((genus (ComponentSurface B c) : ℤ) + 1)) ∧
      ¬ IsGermConstant q ∧
      polesCount q = (d : ℤ) ∧
      d ≤ genus (ComponentSurface B c) + 1 ∧
      normSq a < 1 ∧
      Continuous (centeredMap q a) ∧
      (∀ x, normSq (centeredMap q a x) = 1) ∧
      normSq (outsideValue a) = 1 ∧
      (∀ v, Continuous
        (vertexFunction B c (centeredMap q a)
          (outsideValue a) v)) ∧
      (∑ v : G.Vertex,
        ∫ p,
          vertexFunction B c (centeredMap q a)
            (outsideValue a) v p
          ∂SquareEstimate.squareMeasure) = 0 ∧
      ∀ e, Continuous
        (stripFunction B c (centeredMap q a)
          (outsideValue a) e) := by
  obtain ⟨q, d, a, hq, hnconst, hpoles, hdegree, ha,
    hunit, hout, hcenter⟩ :=
    DominantComponentCenteredMap.exists_centered_globalSquareAverages_at
      B c P hdominant
  have hcont : Continuous (centeredMap q a) := by
    exact CenteredLowPole.continuous_centeredSphereMap q a ha
  refine ⟨q, d, a, hq, hnconst, hpoles, hdegree, ha,
    hcont, hunit, hout, ?_, ?_, ?_⟩
  · intro v
    exact continuous_vertexFunction B c (centeredMap q a)
      hcont (outsideValue a) v
  · apply sum_integral_vertexFunction_eq_zero
    exact hcenter
  · intro e
    exact continuous_stripFunction B c (centeredMap q a)
      hcont (outsideValue a) e

end DominantRibbonFunctions
end SdpBounds
