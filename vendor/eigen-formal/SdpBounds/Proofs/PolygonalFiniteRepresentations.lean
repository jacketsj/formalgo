import SdpBounds.Proofs.LowPole
import SdpBounds.Proofs.PolygonalCapPole
import SdpBounds.Proofs.PolygonalDegreeEnergy
import SdpBounds.Proofs.MeromorphicLocalHolomorphy
import SdpBounds.Proofs.PolygonalComponentStrictCharts
import SdpBounds.Proofs.PolygonalStripHolomorphicCoordinates

/-!
# Finite meromorphic representations on energy cells

The one possible pole has been placed in a strict cap interior.  Therefore
`q.holoRepr` is a genuine finite complex representation at every strict
square and strip point.  This file defines those representations and proves
their exact commutation with `q.toRiemannSphere`.

Differentiability is intentionally not asserted here: it is the one place
where the eventual polygonal complex atlas is used.  Once that atlas proves
these parameterizations holomorphic, the two degree--energy theorems apply
without any further pole case.
-/

open scoped Manifold ContDiff Topology

namespace SdpBounds
namespace PolygonalFiniteRepresentations

open Jacobians Jacobians.Dolbeault
open PolygonalDegreeEnergy
open PolygonalEnergyCells
open PolygonalStripHolomorphicCoordinates
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- Finite complex representation on a strict component square. -/
noncomputable def squareRepresentation
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (v : ComponentVertex B c) (z : ℂ) : ℂ :=
  q.holoRepr (squareParameterization B c v z)

/-- A cap-interior point is distinct from every strict-square
parameterization. -/
theorem pole_ne_squareParameterization
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (P : ComponentSurface B c)
    (hP :
      ∀ (v : G.Vertex) (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (v : ComponentVertex B c) (z : ℂ)
    (hz : z ∈ squareDomain B c v) :
    squareParameterization B c v z ≠ P := by
  rw [squareDomain, PolygonalEnergyCells.domain,
    PolygonalStrictCharts.squareChart_target] at hz
  obtain ⟨p, rfl⟩ := hz
  rw [squareParameterization,
    PolygonalEnergyCells.parameterization_square_coord]
  intro heq
  exact hP v p (congrArg Subtype.val heq).symm

/-- Exact finite-target commutation on every strict component square. -/
theorem square_comm
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (P : ComponentSurface B c)
    (hP :
      ∀ (v : G.Vertex) (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1)))
    (v : ComponentVertex B c) (z : ℂ)
    (hz : z ∈ squareDomain B c v) :
    q.toRiemannSphere (squareParameterization B c v z) =
      ((squareRepresentation B c q v z : ℂ) : RiemannSphere) := by
  exact q.toRiemannSphere_of_nonneg
    (LowPole.orderAtPoint_nonneg_of_mem_onePoint
      P q hq (pole_ne_squareParameterization B c P hP v z hz))

/-- The finite square representations are holomorphic as soon as the
literal restricted square charts are members of the chosen complex atlas.
No global no-pole hypothesis is used. -/
theorem squareRepresentation_differentiableOn
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (hchart :
      ∀ v : ComponentVertex B c,
        PolygonalComponentStrictCharts.squareChart B c v ∈
          atlas ℂ (ComponentSurface B c))
    (P : ComponentSurface B c)
    (hP :
      ∀ (v : G.Vertex) (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1))) :
    ∀ v, DifferentiableOn ℂ (squareRepresentation B c q v)
      (squareDomain B c v) := by
  intro v z hz
  let e :=
    PolygonalComponentStrictCharts.squareChart B c v
  have hzt : z ∈ e.target := by
    rw [PolygonalComponentStrictCharts.squareChart_target]
    simpa only [squareDomain, PolygonalEnergyCells.domain] using hz
  have hparam :
      squareParameterization B c v z = e.symm z :=
    PolygonalComponentStrictCharts.squareParameterization_eq_symm
      B c v hz
  have horder :
      0 ≤ q.orderAtPoint (e.symm z) := by
    rw [← hparam]
    exact LowPole.orderAtPoint_nonneg_of_mem_onePoint
      P q hq (pole_ne_squareParameterization B c P hP v z hz)
  have hd :
      DifferentiableAt ℂ (q.holoRepr ∘ e.symm) z :=
    SdpBounds.MeromorphicFunction.differentiableAt_holoRepr_comp_atlas_symm
      q e (hchart v) hzt horder
  have heq :
      squareRepresentation B c q v =ᶠ[nhds z]
        q.holoRepr ∘ e.symm := by
    filter_upwards
      [(isOpen_squareDomain B c v).mem_nhds hz] with w hw
    simp only [squareRepresentation, Function.comp_apply]
    rw [PolygonalComponentStrictCharts.squareParameterization_eq_symm
      B c v hw]
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

/-- Finite complex representation on a strict physical strip piece. -/
noncomputable def stripRepresentation
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (i : PolygonalStripEnergyCells.StripCell B c)
    (z : ℂ) : ℂ :=
  q.holoRepr
    (PolygonalStripEnergyCells.parameterization B c i z)

/-- A cap-interior point is distinct from every strict physical strip
parameterization. -/
theorem pole_ne_stripParameterization
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (P : ComponentSurface B c)
    (hPsquare :
      ∀ (v : G.Vertex) (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (hPband :
      ∀ (e : G.Edge)
        (p : PolygonalInteriorCharts.OpenBandRectangleCell B e),
        P.1 ≠ PolygonalInteriorCharts.openBandMap B e p)
    (i : PolygonalStripEnergyCells.StripCell B c)
    (z : ℂ)
    (hz : z ∈ PolygonalStripEnergyCells.domain B c i) :
    PolygonalStripEnergyCells.parameterization B c i z ≠ P := by
  rcases i with ⟨e, k⟩
  cases k with
  | source =>
      simp only [PolygonalStripEnergyCells.domain,
        Set.mem_setOf_eq] at hz
      intro heq
      apply hPsquare (G.source e.1)
        ⟨⟨(RibbonPlacement.intervalStart B (e.1, false) + z.im,
              -z.re),
            PolygonalStripEnergyCells.sourceSquare_mem B e.1 hz⟩,
          PolygonalStripEnergyCells.sourcePoint_open B e.1 hz⟩
      have hval := (congrArg Subtype.val heq).symm
      rw [PolygonalStripEnergyCells.parameterization_source_val
        B c e z hz] at hval
      simpa only [PolygonalInteriorCharts.openSquareMap] using hval
  | middle =>
      simp only [PolygonalStripEnergyCells.domain,
        Set.mem_setOf_eq] at hz
      intro heq
      apply hPband e.1
        ⟨⟨(z.re, z.im),
            PolygonalStripEnergyCells.middleBand_mem B e.1 hz⟩,
          PolygonalStripEnergyCells.middlePoint_open B e.1 hz⟩
      have hval := (congrArg Subtype.val heq).symm
      rw [PolygonalStripEnergyCells.parameterization_middle_val
        B c e z hz] at hval
      simpa only [PolygonalInteriorCharts.openBandMap] using hval
  | target =>
      simp only [PolygonalStripEnergyCells.domain,
        Set.mem_setOf_eq] at hz
      intro heq
      apply hPsquare (G.target e.1)
        ⟨⟨(RibbonPlacement.intervalStart B (e.1, true) +
              (B.width e.1 - z.im), z.re - 1),
            PolygonalStripEnergyCells.targetSquare_mem B e.1 hz⟩,
          PolygonalStripEnergyCells.targetPoint_open B e.1 hz⟩
      have hval := (congrArg Subtype.val heq).symm
      rw [PolygonalStripEnergyCells.parameterization_target_val
        B c e z hz] at hval
      simpa only [PolygonalInteriorCharts.openSquareMap] using hval

/-- Exact finite-target commutation on every strict physical strip piece. -/
theorem strip_comm
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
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
    (i : PolygonalStripEnergyCells.StripCell B c)
    (z : ℂ)
    (hz : z ∈ PolygonalStripEnergyCells.domain B c i) :
    q.toRiemannSphere
        (PolygonalStripEnergyCells.parameterization B c i z) =
      ((stripRepresentation B c q i z : ℂ) : RiemannSphere) := by
  exact q.toRiemannSphere_of_nonneg
    (LowPole.orderAtPoint_nonneg_of_mem_onePoint P q hq
      (pole_ne_stripParameterization
        B c P hPsquare hPband i z hz))

/-- The finite representations on every physical strip piece are
holomorphic.  The source and target collar formulas are the complex-affine
maps proved in `PolygonalStripHolomorphicCoordinates`; the middle formula
is the identity. -/
theorem stripRepresentation_differentiableOn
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
        ((genus (ComponentSurface B c) : ℤ) + 1))) :
    ∀ i, DifferentiableOn ℂ (stripRepresentation B c q i)
      (PolygonalStripEnergyCells.domain B c i) := by
  intro i
  rcases i with ⟨edge, piece⟩
  cases piece with
  | source =>
      intro z hz
      let v : ComponentVertex B c :=
        ⟨G.source edge.1, edge.property⟩
      let e :=
        PolygonalComponentStrictCharts.squareChart B c v
      let A : ℂ → ℂ :=
        PolygonalStripHolomorphicCoordinates.sourceCoord B edge.1
      have hz' :
          z ∈ PolygonalStripEnergyCells.domain B
            (B.rotationSystem.componentOf (G.source edge.1))
            (⟨edge.1, rfl⟩, .source) := by
        simpa only [PolygonalStripEnergyCells.domain] using hz
      let p : PolygonalInteriorCharts.OpenUnitSquareCell :=
        ⟨⟨(RibbonPlacement.intervalStart B (edge.1, false) + z.im,
              -z.re),
            PolygonalStripEnergyCells.sourceSquare_mem B edge.1 hz⟩,
          PolygonalStripEnergyCells.sourcePoint_open B edge.1 hz⟩
      have hcoord :
          A z = PolygonalPlanarCoordinates.openUnitSquareCoord p := by
        simpa only [A, p] using
          sourceCoord_eq_openUnitSquareCoord B edge.1 hz'
      have hzt : A z ∈ e.target := by
        rw [PolygonalComponentStrictCharts.squareChart_target,
          hcoord, PolygonalStrictCharts.squareChart_target]
        exact ⟨p, rfl⟩
      have hparam :
          PolygonalStripEnergyCells.parameterization B c
              (edge, .source) z =
            e.symm (A z) := by
        simpa only [e, A, v] using
          sourceParameterization_eq_symm B c edge hz
      have horder : 0 ≤ q.orderAtPoint (e.symm (A z)) := by
        rw [← hparam]
        exact LowPole.orderAtPoint_nonneg_of_mem_onePoint P q hq
          (pole_ne_stripParameterization B c P hPsquare hPband
            (edge, .source) z hz)
      have hg :
          DifferentiableAt ℂ (q.holoRepr ∘ e.symm) (A z) :=
        _root_.SdpBounds.MeromorphicFunction.differentiableAt_holoRepr_comp_atlas_symm
            q e (hsquareChart v) hzt horder
      have hcomp :
          DifferentiableAt ℂ ((q.holoRepr ∘ e.symm) ∘ A) z :=
        hg.comp z
          (differentiable_sourceCoord B edge.1 z)
      have heq :
          stripRepresentation B c q (edge, .source) =ᶠ[nhds z]
            (q.holoRepr ∘ e.symm) ∘ A := by
        filter_upwards
          [(PolygonalStripEnergyCells.isOpen_domain
            B c (edge, .source)).mem_nhds hz] with w hw
        simp only [stripRepresentation, Function.comp_apply]
        rw [sourceParameterization_eq_symm B c edge hw]
      exact (hcomp.congr_of_eventuallyEq heq).differentiableWithinAt
  | middle =>
      intro z hz
      let e :=
        PolygonalComponentStrictCharts.bandChart B c edge
      let p : PolygonalInteriorCharts.OpenBandRectangleCell B edge.1 :=
        ⟨⟨(z.re, z.im),
            PolygonalStripEnergyCells.middleBand_mem B edge.1 hz⟩,
          PolygonalStripEnergyCells.middlePoint_open B edge.1 hz⟩
      have hz' :
          z ∈ PolygonalStripEnergyCells.domain B
            (B.rotationSystem.componentOf (G.source edge.1))
            (⟨edge.1, rfl⟩, .middle) := by
        simpa only [PolygonalStripEnergyCells.domain] using hz
      have hcoord :
          z = PolygonalPlanarCoordinates.openBandCoord B edge.1 p := by
        simpa only [p] using
          middleCoord_eq_openBandCoord B edge.1 hz'
      have hzt : z ∈ e.target := by
        rw [PolygonalComponentStrictCharts.bandChart_target,
          hcoord, PolygonalStrictCharts.bandChart_target]
        exact ⟨p, rfl⟩
      have hparam :
          PolygonalStripEnergyCells.parameterization B c
              (edge, .middle) z =
            e.symm z := by
        simpa only [e] using
          middleParameterization_eq_symm B c edge hz
      have horder : 0 ≤ q.orderAtPoint (e.symm z) := by
        rw [← hparam]
        exact LowPole.orderAtPoint_nonneg_of_mem_onePoint P q hq
          (pole_ne_stripParameterization B c P hPsquare hPband
            (edge, .middle) z hz)
      have hg :
          DifferentiableAt ℂ (q.holoRepr ∘ e.symm) z :=
        _root_.SdpBounds.MeromorphicFunction.differentiableAt_holoRepr_comp_atlas_symm
            q e (hbandChart edge) hzt horder
      have heq :
          stripRepresentation B c q (edge, .middle) =ᶠ[nhds z]
            q.holoRepr ∘ e.symm := by
        filter_upwards
          [(PolygonalStripEnergyCells.isOpen_domain
            B c (edge, .middle)).mem_nhds hz] with w hw
        simp only [stripRepresentation, Function.comp_apply]
        rw [middleParameterization_eq_symm B c edge hw]
      exact (hg.congr_of_eventuallyEq heq).differentiableWithinAt
  | target =>
      intro z hz
      let ht :
          B.rotationSystem.componentOf (G.target edge.1) = c :=
        (B.rotationSystem.component_sound edge.1).symm.trans
          edge.property
      let v : ComponentVertex B c :=
        ⟨G.target edge.1, ht⟩
      let e :=
        PolygonalComponentStrictCharts.squareChart B c v
      let A : ℂ → ℂ :=
        PolygonalStripHolomorphicCoordinates.targetCoord B edge.1
      have hz' :
          z ∈ PolygonalStripEnergyCells.domain B
            (B.rotationSystem.componentOf (G.source edge.1))
            (⟨edge.1, rfl⟩, .target) := by
        simpa only [PolygonalStripEnergyCells.domain] using hz
      let p : PolygonalInteriorCharts.OpenUnitSquareCell :=
        ⟨⟨(RibbonPlacement.intervalStart B (edge.1, true) +
              (B.width edge.1 - z.im), z.re - 1),
            PolygonalStripEnergyCells.targetSquare_mem B edge.1 hz⟩,
          PolygonalStripEnergyCells.targetPoint_open B edge.1 hz⟩
      have hcoord :
          A z = PolygonalPlanarCoordinates.openUnitSquareCoord p := by
        simpa only [A, p] using
          targetCoord_eq_openUnitSquareCoord B edge.1 hz'
      have hzt : A z ∈ e.target := by
        rw [PolygonalComponentStrictCharts.squareChart_target,
          hcoord, PolygonalStrictCharts.squareChart_target]
        exact ⟨p, rfl⟩
      have hparam :
          PolygonalStripEnergyCells.parameterization B c
              (edge, .target) z =
            e.symm (A z) := by
        simpa only [e, A, v, ht] using
          targetParameterization_eq_symm B c edge hz
      have horder : 0 ≤ q.orderAtPoint (e.symm (A z)) := by
        rw [← hparam]
        exact LowPole.orderAtPoint_nonneg_of_mem_onePoint P q hq
          (pole_ne_stripParameterization B c P hPsquare hPband
            (edge, .target) z hz)
      have hg :
          DifferentiableAt ℂ (q.holoRepr ∘ e.symm) (A z) :=
        _root_.SdpBounds.MeromorphicFunction.differentiableAt_holoRepr_comp_atlas_symm
            q e (hsquareChart v) hzt horder
      have hcomp :
          DifferentiableAt ℂ ((q.holoRepr ∘ e.symm) ∘ A) z :=
        hg.comp z
          (differentiable_targetCoord B edge.1 z)
      have heq :
          stripRepresentation B c q (edge, .target) =ᶠ[nhds z]
            (q.holoRepr ∘ e.symm) ∘ A := by
        filter_upwards
          [(PolygonalStripEnergyCells.isOpen_domain
            B c (edge, .target)).mem_nhds hz] with w hw
        simp only [stripRepresentation, Function.comp_apply]
        rw [targetParameterization_eq_symm B c edge hw]
      exact (hcomp.congr_of_eventuallyEq heq).differentiableWithinAt

/-- The literal strict squares satisfy the exact global `8πd` energy
budget for the centered meromorphic map, with the cap pole eliminated from
every affine target chart. -/
theorem square_lintegral_le_degree
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (hchart :
      ∀ v : ComponentVertex B c,
        PolygonalComponentStrictCharts.squareChart B c v ∈
          atlas ℂ (ComponentSurface B c))
    (P : ComponentSurface B c)
    (hP :
      ∀ (v : G.Vertex) (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1)))
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (a : StandardSphere.Sphere3)
    (ha : Multigraph.normSq a < 1) :
    (∑' v, ∫⁻ z in squareDomain B c v,
        ENNReal.ofReal
            (Complex.normSq
              (deriv (squareRepresentation B c q v) z)) *
          ENNReal.ofReal
            (HerschSphereEnergy.centeredChartEnergyDensity
              a (squareRepresentation B c q v z))) ≤
      d * ENNReal.ofReal (8 * Real.pi) := by
  exact
    PolygonalDegreeEnergy.square_lintegral_le_degree
      B c q hnc d hpoles a ha
      (squareRepresentation B c q)
      (squareRepresentation_differentiableOn
        B c hchart P hP q hq)
      (square_comm B c P hP q hq)

/-- The mutually disjoint source-collar, band, and target-collar pieces
satisfy their own exact global `8πd` energy budget. -/
theorem strip_lintegral_le_degree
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
    (a : StandardSphere.Sphere3)
    (ha : Multigraph.normSq a < 1) :
    (∑' i, ∫⁻ z in PolygonalStripEnergyCells.domain B c i,
        ENNReal.ofReal
            (Complex.normSq
              (deriv (stripRepresentation B c q i) z)) *
          ENNReal.ofReal
            (HerschSphereEnergy.centeredChartEnergyDensity
              a (stripRepresentation B c q i z))) ≤
      d * ENNReal.ofReal (8 * Real.pi) := by
  exact
    PolygonalDegreeEnergy.strip_lintegral_le_degree
      B c q hnc d hpoles a ha
      (stripRepresentation B c q)
      (stripRepresentation_differentiableOn
        B c hsquareChart hbandChart P hPsquare hPband q hq)
      (strip_comm B c P hPsquare hPband q hq)

end PolygonalFiniteRepresentations
end SdpBounds
