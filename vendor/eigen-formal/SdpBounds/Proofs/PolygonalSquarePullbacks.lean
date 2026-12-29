import SdpBounds.Proofs.InteriorCellAssembly
import SdpBounds.Proofs.PlanarCellMeasure
import SdpBounds.Proofs.PolygonalFiniteRepresentations
import SdpBounds.Proofs.RibbonCollarCompatibility

/-!
# Meromorphic pullbacks on the literal vertex squares

This file turns the strict finite representations into ordinary
real-coordinate data on closed vertex squares.  The sphere map itself is
evaluated on the literal closed polygonal square and extended to the plane
by clamping.  Its derivatives are taken only on the strict interior and
are set to zero on the boundary.
-/

open scoped ENNReal Manifold ContDiff Topology unitInterval
  RealInnerProductSpace

namespace SdpBounds
namespace PolygonalSquarePullbacks

open Jacobians Jacobians.Dolbeault MeasureTheory Set
open Multigraph
open PolygonalEnergyCells
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- The chart target of a strict component square is literally the open
unit square in `ℂ`. -/
theorem squareDomain_eq_openUnitSquare
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : ComponentVertex B c) :
    PolygonalDegreeEnergy.squareDomain B c v =
      PlanarCellMeasure.openUnitSquare := by
  rw [PolygonalDegreeEnergy.squareDomain,
    PolygonalEnergyCells.domain,
    PolygonalStrictCharts.squareChart_target]
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    change
      (p.1.1.1 : ℝ) ∈ Set.Ioo 0 1 ∧
        (p.1.1.2 : ℝ) ∈ Set.Ioo 0 1
    exact
      ⟨⟨p.2.1, p.2.2.1⟩,
        ⟨p.2.2.2.1, p.2.2.2.2⟩⟩
  · intro hz
    change
      z.re ∈ Set.Ioo (0 : ℝ) 1 ∧
        z.im ∈ Set.Ioo (0 : ℝ) 1 at hz
    let p : PolygonalInteriorCharts.OpenUnitSquareCell :=
      ⟨⟨(z.re, z.im),
          ⟨hz.1.1.le, hz.1.2.le,
            hz.2.1.le, hz.2.2.le⟩⟩,
        ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩⟩
    refine ⟨p, ?_⟩
    apply Complex.ext <;> rfl

/-- Centered map on one literal closed component square. -/
noncomputable def closedMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : ComponentVertex B c)
    (p : unitInterval × unitInterval) :
    StandardSphere.Sphere3 :=
  DominantRibbonFunctions.centeredMap q a
    (PolygonalComponentSquareMeasure.componentSquareMap B c v p)

/-- Continuous clamped extension of a closed component-square pullback to
the complex plane. -/
noncomputable def ambientMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : ComponentVertex B c)
    (z : ℂ) :
    StandardSphere.Sphere3 :=
  RibbonCollarCompatibility.ambientExtension
    (closedMap B c q a v) (z.re, z.im)

theorem continuous_closedMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1)
    (v : ComponentVertex B c) :
    Continuous (closedMap B c q a v) := by
  exact
    (CenteredLowPole.continuous_centeredSphereMap q a ha).comp
      (PolygonalComponentSquareMeasure.continuous_componentSquareMap
        B c v)

theorem continuous_ambientMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1)
    (v : ComponentVertex B c) :
    Continuous (ambientMap B c q a v) := by
  unfold ambientMap
  exact
    (RibbonCollarCompatibility.continuous_ambientExtension
      (closedMap B c q a v)
      (continuous_closedMap B c q a ha v)).comp
      (Complex.continuous_re.prodMk Complex.continuous_im)

/-- On the strict square, the clamped surface pullback is exactly the
centered finite complex representation. -/
theorem ambientMap_eq_centeredAffineMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (P : ComponentSurface B c)
    (hP :
      ∀ (v : G.Vertex)
        (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1)))
    (a : StandardSphere.Sphere3)
    (v : ComponentVertex B c) :
    Set.EqOn (ambientMap B c q a v)
      (PlanarCenteredEnergy.centeredAffineMap a
        (PolygonalFiniteRepresentations.squareRepresentation
          B c q v))
      (PolygonalDegreeEnergy.squareDomain B c v) := by
  intro z hz
  have hopen :
      z ∈ PlanarCellMeasure.openUnitSquare := by
    rwa [← squareDomain_eq_openUnitSquare B c v]
  change
    z.re ∈ Set.Ioo (0 : ℝ) 1 ∧
      z.im ∈ Set.Ioo (0 : ℝ) 1 at hopen
  let px : unitInterval :=
    ⟨z.re, ⟨hopen.1.1.le, hopen.1.2.le⟩⟩
  let py : unitInterval :=
    ⟨z.im, ⟨hopen.2.1.le, hopen.2.2.le⟩⟩
  have hparam :
      PolygonalComponentSquareMeasure.componentSquareMap
          B c v (px, py) =
        PolygonalDegreeEnergy.squareParameterization B c v z := by
    have hzchart :
        z ∈ (PolygonalStrictCharts.squareChart B v).target := by
      simpa only [PolygonalDegreeEnergy.squareDomain,
        PolygonalEnergyCells.domain] using hz
    apply Subtype.ext
    rw [PolygonalDegreeEnergy.squareParameterization]
    simp only [PolygonalEnergyCells.parameterization,
      hzchart, dite_true]
    rw [PolygonalStrictCharts.squareChart_target] at hzchart
    obtain ⟨p, hp⟩ := hzchart
    have hpval :
        (p.1.1.1 : ℝ) = z.re ∧
          (p.1.1.2 : ℝ) = z.im := by
      rw [← hp]
      exact ⟨rfl, rfl⟩
    rw [← hp]
    rw [PolygonalStrictCharts.squareChart_symm_openUnitSquareCoord]
    change
      PolygonalSurfaceQuotient.squareMap B v
          (PolygonalSquareMeasure.unitSquareCell (px, py)) =
        PolygonalInteriorCharts.openSquareMap B v p
    congr 2
    apply Subtype.ext
    exact Prod.ext hpval.1.symm hpval.2.symm
  have hcomm :=
    PolygonalFiniteRepresentations.square_comm
      B c P hP q hq v z hz
  unfold ambientMap
    RibbonCollarCompatibility.ambientExtension
  rw [Set.projIcc_of_mem (h := by norm_num)
      (show z.re ∈ Set.Icc (0 : ℝ) 1 from px.property),
    Set.projIcc_of_mem (h := by norm_num)
      (show z.im ∈ Set.Icc (0 : ℝ) 1 from py.property)]
  change
    Hersch.transform a
        (StandardSphere.vector
          (q.toRiemannSphere
            (PolygonalComponentSquareMeasure.componentSquareMap
              B c v (px, py)))) =
      Hersch.transform a
        (StandardSphere.vector
          (((PolygonalFiniteRepresentations.squareRepresentation
            B c q v z : ℂ) : RiemannSphere)))
  rw [hparam, hcomm]

/-- Closed square map on every graph vertex, constant off the selected
component. -/
noncomputable def globalClosedMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex) :
    unitInterval × unitInterval → StandardSphere.Sphere3 :=
  DominantRibbonFunctions.vertexFunction B c
    (DominantRibbonFunctions.centeredMap q a)
    (DominantRibbonFunctions.outsideValue a) v

/-- Clamped ambient presentation of every global vertex-square map. -/
noncomputable def globalAmbientMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex) (p : ℝ × ℝ) :
    StandardSphere.Sphere3 :=
  RibbonCollarCompatibility.ambientExtension
    (globalClosedMap B c q a v) p

/-- Horizontal derivative on strict squares, zero on all cell boundaries
and off the selected component. -/
noncomputable def globalDx
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex) (p : ℝ × ℝ) :
    StandardSphere.Sphere3 := by
  classical
  exact
    if hv : B.rotationSystem.componentOf v = c then
      if hz : (⟨p.1, p.2⟩ : ℂ) ∈
          PlanarCellMeasure.openUnitSquare then
        PlanarPullbackEnergy.Dx
          (ambientMap B c q a ⟨v, hv⟩) ⟨p.1, p.2⟩
      else 0
    else 0

/-- Vertical derivative on strict squares, with the same zero
totalization. -/
noncomputable def globalDy
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex) (p : ℝ × ℝ) :
    StandardSphere.Sphere3 := by
  classical
  exact
    if hv : B.rotationSystem.componentOf v = c then
      if hz : (⟨p.1, p.2⟩ : ℂ) ∈
          PlanarCellMeasure.openUnitSquare then
        PlanarPullbackEnergy.Dy
          (ambientMap B c q a ⟨v, hv⟩) ⟨p.1, p.2⟩
      else 0
    else 0

theorem globalClosedMap_eq_closedMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c) :
    globalClosedMap B c q a v = closedMap B c q a ⟨v, hv⟩ := by
  funext p
  simp only [globalClosedMap,
    DominantRibbonFunctions.vertexFunction, dif_pos hv,
    closedMap]

theorem globalAmbientMap_eq_ambientMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c) :
    globalAmbientMap B c q a v =
      fun p => ambientMap B c q a ⟨v, hv⟩ ⟨p.1, p.2⟩ := by
  funext p
  unfold globalAmbientMap ambientMap
  rw [globalClosedMap_eq_closedMap B c q a v hv]

theorem globalClosedMap_eq_constant
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v ≠ c) :
    globalClosedMap B c q a v =
      fun _ => DominantRibbonFunctions.outsideValue a := by
  funext p
  simp only [globalClosedMap,
    DominantRibbonFunctions.vertexFunction, dif_neg hv]

theorem globalAmbientMap_eq_constant
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v ≠ c) :
    globalAmbientMap B c q a v =
      fun _ => DominantRibbonFunctions.outsideValue a := by
  funext p
  unfold globalAmbientMap
  rw [globalClosedMap_eq_constant B c q a v hv]
  rfl

theorem globalDx_restrict_eq
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c) :
    (fun p : unitInterval × unitInterval =>
        globalDx B c q a v (p.1, p.2)) =
      PlanarCellMeasure.interiorRestriction
        (PlanarPullbackEnergy.Dx
          (ambientMap B c q a ⟨v, hv⟩)) := by
  funext p
  classical
  unfold globalDx PlanarCellMeasure.interiorRestriction
    PlanarCellMeasure.unitSquareComplex
    RibbonCollarCompatibility.unitSquareCoe
  simp only [dif_pos hv, Prod.map_apply, Complex.measurableEquivRealProd_symm_apply]
  rfl

theorem globalDy_restrict_eq
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c) :
    (fun p : unitInterval × unitInterval =>
        globalDy B c q a v (p.1, p.2)) =
      PlanarCellMeasure.interiorRestriction
        (PlanarPullbackEnergy.Dy
          (ambientMap B c q a ⟨v, hv⟩)) := by
  funext p
  classical
  unfold globalDy PlanarCellMeasure.interiorRestriction
    PlanarCellMeasure.unitSquareComplex
    RibbonCollarCompatibility.unitSquareCoe
  simp only [dif_pos hv, Prod.map_apply, Complex.measurableEquivRealProd_symm_apply]
  rfl

theorem normSq_globalDx_restrict_eq
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c) :
    (fun p : unitInterval × unitInterval =>
        normSq (globalDx B c q a v (p.1, p.2))) =
      PlanarCellMeasure.interiorRestriction
        (fun z => normSq
          (PlanarPullbackEnergy.Dx
            (ambientMap B c q a ⟨v, hv⟩) z)) := by
  calc
    (fun p : unitInterval × unitInterval =>
        normSq (globalDx B c q a v (p.1, p.2))) =
        fun p => normSq
          ((PlanarCellMeasure.interiorRestriction
            (PlanarPullbackEnergy.Dx
              (ambientMap B c q a ⟨v, hv⟩))) p) :=
      congrArg (fun f => fun p => normSq (f p))
        (globalDx_restrict_eq B c q a v hv)
    _ = PlanarCellMeasure.interiorRestriction
          (fun z => normSq
            (PlanarPullbackEnergy.Dx
              (ambientMap B c q a ⟨v, hv⟩) z)) :=
      funext (PlanarCellMeasure.normSq_interiorRestriction _)

theorem normSq_globalDy_restrict_eq
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (v : G.Vertex)
    (hv : B.rotationSystem.componentOf v = c) :
    (fun p : unitInterval × unitInterval =>
        normSq (globalDy B c q a v (p.1, p.2))) =
      PlanarCellMeasure.interiorRestriction
        (fun z => normSq
          (PlanarPullbackEnergy.Dy
            (ambientMap B c q a ⟨v, hv⟩) z)) := by
  calc
    (fun p : unitInterval × unitInterval =>
        normSq (globalDy B c q a v (p.1, p.2))) =
        fun p => normSq
          ((PlanarCellMeasure.interiorRestriction
            (PlanarPullbackEnergy.Dy
              (ambientMap B c q a ⟨v, hv⟩))) p) :=
      congrArg (fun f => fun p => normSq (f p))
        (globalDy_restrict_eq B c q a v hv)
    _ = PlanarCellMeasure.interiorRestriction
          (fun z => normSq
            (PlanarPullbackEnergy.Dy
              (ambientMap B c q a ⟨v, hv⟩) z)) :=
      funext (PlanarCellMeasure.normSq_interiorRestriction _)

private theorem integrable_of_integrable_normSq
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → StandardSphere.Sphere3)
    (hf : Measurable f)
    (hfsq : Integrable (fun x => normSq (f x)) μ) :
    Integrable f μ := by
  have hmajorant :
      Integrable (fun x => 1 + normSq (f x)) μ :=
    (integrable_const 1).add hfsq
  apply hmajorant.mono' hf.aestronglyMeasurable
  filter_upwards with x
  unfold normSq
  nlinarith [sq_nonneg (‖f x‖ - 1 / 2), norm_nonneg (f x)]

/-- The global degree--area estimate makes every individual strict-square
energy finite.  This removes the only analytic side condition of
`squareData`. -/
theorem squareEnergy_lintegral_finite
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
      ∀ (v : G.Vertex)
        (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1)))
    (hnc : ¬ IsGermConstant q)
    (d : ℕ) (hpoles : polesCount q = (d : ℤ))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1)
    (v : ComponentVertex B c) :
    (∫⁻ z in PolygonalDegreeEnergy.squareDomain B c v,
      PlanarPullbackEnergy.chartEnergy a
        (PolygonalFiniteRepresentations.squareRepresentation
          B c q v) z) < (∞ : ℝ≥0∞) := by
  have hglobal :=
    PolygonalFiniteRepresentations.square_lintegral_le_degree
      B c hchart P hP q hq hnc d hpoles a ha
  have hterm :
      (∫⁻ z in PolygonalDegreeEnergy.squareDomain B c v,
        PlanarPullbackEnergy.chartEnergy a
          (PolygonalFiniteRepresentations.squareRepresentation
            B c q v) z) ≤
        d * ENNReal.ofReal (8 * Real.pi) := by
    refine
      (ENNReal.le_tsum
        (f := fun w : ComponentVertex B c =>
          ∫⁻ z in PolygonalDegreeEnergy.squareDomain B c w,
            PlanarPullbackEnergy.chartEnergy a
              (PolygonalFiniteRepresentations.squareRepresentation
                B c q w) z) v).trans ?_
    simpa only [PlanarPullbackEnergy.chartEnergy] using hglobal
  exact hterm.trans_lt (by finiteness)

/-- Complete interior-Sobolev square package obtained from the literal
meromorphic pullback.  Its only quantitative input is finiteness of each
strict square's degree-energy lintegral; the global numerical bound is
proved separately from the family area theorem. -/
noncomputable def squareData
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
      ∀ (v : G.Vertex)
        (p : PolygonalInteriorCharts.OpenUnitSquareCell),
        P.1 ≠ PolygonalInteriorCharts.openSquareMap B v p)
    (q : MeromorphicFunction (ComponentSurface B c))
    (hq : q ∈ linearSystem
      (Finsupp.single P
        ((genus (ComponentSurface B c) : ℤ) + 1)))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1)
    (hfinite :
      ∀ v : ComponentVertex B c,
        (∫⁻ z in PolygonalDegreeEnergy.squareDomain B c v,
          PlanarPullbackEnergy.chartEnergy a
            (PolygonalFiniteRepresentations.squareRepresentation
              B c q v) z) < (∞ : ℝ≥0∞)) :
    InteriorCellAssembly.SquareData G StandardSphere.Sphere3 := by
  let T : ComponentVertex B c → ℂ → ℂ :=
    PolygonalFiniteRepresentations.squareRepresentation B c q
  have hT :
      ∀ v, DifferentiableOn ℂ (T v)
        (PolygonalDegreeEnergy.squareDomain B c v) :=
    PolygonalFiniteRepresentations.squareRepresentation_differentiableOn
      B c hchart P hP q hq
  have hEq (v : ComponentVertex B c) :
      Set.EqOn (ambientMap B c q a v)
        (PlanarCenteredEnergy.centeredAffineMap a (T v))
        (PolygonalDegreeEnergy.squareDomain B c v) :=
    ambientMap_eq_centeredAffineMap B c P hP q hq a v
  have hDxsq (v : G.Vertex) :
      Integrable
        (fun p : unitInterval × unitInterval =>
          normSq (globalDx B c q a v (p.1, p.2)))
        SquareEstimate.squareMeasure := by
    classical
    by_cases hv : B.rotationSystem.componentOf v = c
    · let w : ComponentVertex B c := ⟨v, hv⟩
      have hopen :
          IntegrableOn
            (fun z => normSq
              (PlanarPullbackEnergy.Dx
                (ambientMap B c q a w) z))
            PlanarCellMeasure.openUnitSquare := by
        rw [← squareDomain_eq_openUnitSquare B c w]
        exact PlanarPullbackEnergy.integrableOn_normSq_Dx
          (PolygonalDegreeEnergy.isOpen_squareDomain B c w)
          (hT w) ha (hEq w) (hfinite w)
      have hclosed :=
        PlanarCellMeasure.integrable_interiorRestriction
          (fun z => normSq
            (PlanarPullbackEnergy.Dx
              (ambientMap B c q a w) z))
          hopen
      rw [normSq_globalDx_restrict_eq B c q a v hv]
      exact hclosed
    · simp only [globalDx, dif_neg hv, normSq]
      simpa using
        (integrable_zero (unitInterval × unitInterval) ℝ
          SquareEstimate.squareMeasure)
  have hDysq (v : G.Vertex) :
      Integrable
        (fun p : unitInterval × unitInterval =>
          normSq (globalDy B c q a v (p.1, p.2)))
        SquareEstimate.squareMeasure := by
    classical
    by_cases hv : B.rotationSystem.componentOf v = c
    · let w : ComponentVertex B c := ⟨v, hv⟩
      have hopen :
          IntegrableOn
            (fun z => normSq
              (PlanarPullbackEnergy.Dy
                (ambientMap B c q a w) z))
            PlanarCellMeasure.openUnitSquare := by
        rw [← squareDomain_eq_openUnitSquare B c w]
        exact PlanarPullbackEnergy.integrableOn_normSq_Dy
          (PolygonalDegreeEnergy.isOpen_squareDomain B c w)
          (hT w) ha (hEq w) (hfinite w)
      have hclosed :=
        PlanarCellMeasure.integrable_interiorRestriction
          (fun z => normSq
            (PlanarPullbackEnergy.Dy
              (ambientMap B c q a w) z))
          hopen
      rw [normSq_globalDy_restrict_eq B c q a v hv]
      exact hclosed
    · simp only [globalDy, dif_neg hv, normSq]
      simpa using
        (integrable_zero (unitInterval × unitInterval) ℝ
          SquareEstimate.squareMeasure)
  have hDx (v : G.Vertex) :
      Integrable
        (fun p : unitInterval × unitInterval =>
          globalDx B c q a v (p.1, p.2))
        SquareEstimate.squareMeasure := by
    classical
    by_cases hv : B.rotationSystem.componentOf v = c
    · rw [globalDx_restrict_eq B c q a v hv]
      apply integrable_of_integrable_normSq
        SquareEstimate.squareMeasure
      · exact PlanarCellMeasure.measurable_interiorRestriction _
          (PlanarPullbackEnergy.measurable_Dx _)
      · have hs := hDxsq v
        rw [normSq_globalDx_restrict_eq B c q a v hv] at hs
        simpa only [PlanarCellMeasure.normSq_interiorRestriction]
          using hs
    · simp only [globalDx, dif_neg hv]
      exact
        integrable_zero (unitInterval × unitInterval)
          StandardSphere.Sphere3 SquareEstimate.squareMeasure
  have hDy (v : G.Vertex) :
      Integrable
        (fun p : unitInterval × unitInterval =>
          globalDy B c q a v (p.1, p.2))
        SquareEstimate.squareMeasure := by
    classical
    by_cases hv : B.rotationSystem.componentOf v = c
    · rw [globalDy_restrict_eq B c q a v hv]
      apply integrable_of_integrable_normSq
        SquareEstimate.squareMeasure
      · exact PlanarCellMeasure.measurable_interiorRestriction _
          (PlanarPullbackEnergy.measurable_Dy _)
      · have hs := hDysq v
        rw [normSq_globalDy_restrict_eq B c q a v hv] at hs
        simpa only [PlanarCellMeasure.normSq_interiorRestriction]
          using hs
    · simp only [globalDy, dif_neg hv]
      exact
        integrable_zero (unitInterval × unitInterval)
          StandardSphere.Sphere3 SquareEstimate.squareMeasure
  refine
    { F := globalAmbientMap B c q a
      Dx := globalDx B c q a
      Dy := globalDy B c q a
      F_continuousOn := ?_
      unit := ?_
      Dx_integrable := hDx
      DxSq_integrable := hDxsq
      Dy_integrable := hDy
      DySq_integrable := hDysq
      Dx_row_integrable := fun v => (hDx v).prod_left_ae
      DxSq_row_integrable := fun v => (hDxsq v).prod_left_ae
      Dy_col_integrable := fun v => (hDy v).prod_right_ae
      DySq_col_integrable := fun v => (hDysq v).prod_right_ae
      hasDeriv₁ := ?_
      hasDeriv₂ := ?_ }
  · intro v
    have hcentered :
        Continuous (DominantRibbonFunctions.centeredMap q a) :=
      CenteredLowPole.continuous_centeredSphereMap q a ha
    have hclosed :
        Continuous (globalClosedMap B c q a v) :=
      DominantRibbonFunctions.continuous_vertexFunction
        B c _ hcentered _ v
    exact
      (RibbonCollarCompatibility.continuous_ambientExtension
        _ hclosed).continuousOn
  · intro v x y hx hy
    let px : unitInterval := ⟨x, hx⟩
    let py : unitInterval := ⟨y, hy⟩
    change
      normSq
        (RibbonCollarCompatibility.ambientExtension
          (globalClosedMap B c q a v) (x, y)) = 1
    rw [show (x, y) =
        RibbonCollarCompatibility.unitSquareCoe (px, py) by rfl,
      RibbonCollarCompatibility.ambientExtension_unitSquareCoe]
    exact DominantRibbonFunctions.normSq_vertexFunction
      B c (DominantRibbonFunctions.centeredMap q a)
      (DominantRibbonFunctions.outsideValue a)
      (fun t =>
        Hersch.normSq_transform ha
          (CenteredLowPole.normSq_sphereMap q t))
      (Hersch.normSq_transform ha (by
        unfold normSq
        rw [StandardSphere.norm_north, one_pow]))
      v (px, py)
  · intro v x y hx hy
    classical
    by_cases hv : B.rotationSystem.componentOf v = c
    · let w : ComponentVertex B c := ⟨v, hv⟩
      let z : ℂ := ⟨x, y⟩
      have hz :
          z ∈ PolygonalDegreeEnergy.squareDomain B c w := by
        rw [squareDomain_eq_openUnitSquare]
        exact ⟨hx, hy⟩
      have hfull :=
        PlanarPullbackEnergy.hasFDerivAt_of_eqOn
          (PolygonalDegreeEnergy.isOpen_squareDomain B c w)
          (hT w) ha (hEq w) hz
      have hline := PlanarPullbackEnergy.hasDerivAt_re hfull
      rw [← PlanarPullbackEnergy.Dx_eq_centeredDerivative
        (PolygonalDegreeEnergy.isOpen_squareDomain B c w)
        (hT w) ha (hEq w) hz] at hline
      rw [globalAmbientMap_eq_ambientMap B c q a v hv]
      have hopen :
          (⟨x, y⟩ : ℂ) ∈ PlanarCellMeasure.openUnitSquare := by
        rwa [← squareDomain_eq_openUnitSquare B c w]
      simpa only [globalDx, dif_pos hv, dif_pos hopen, z, w]
        using hline
    · rw [globalAmbientMap_eq_constant B c q a v hv]
      simpa only [globalDx, dif_neg hv] using
        (hasDerivAt_const x
          (DominantRibbonFunctions.outsideValue a))
  · intro v x y hx hy
    classical
    by_cases hv : B.rotationSystem.componentOf v = c
    · let w : ComponentVertex B c := ⟨v, hv⟩
      let z : ℂ := ⟨x, y⟩
      have hz :
          z ∈ PolygonalDegreeEnergy.squareDomain B c w := by
        rw [squareDomain_eq_openUnitSquare]
        exact ⟨hx, hy⟩
      have hfull :=
        PlanarPullbackEnergy.hasFDerivAt_of_eqOn
          (PolygonalDegreeEnergy.isOpen_squareDomain B c w)
          (hT w) ha (hEq w) hz
      have hline := PlanarPullbackEnergy.hasDerivAt_im hfull
      rw [← PlanarPullbackEnergy.Dy_eq_centeredDerivative
        (PolygonalDegreeEnergy.isOpen_squareDomain B c w)
        (hT w) ha (hEq w) hz] at hline
      rw [globalAmbientMap_eq_ambientMap B c q a v hv]
      have hopen :
          (⟨x, y⟩ : ℂ) ∈ PlanarCellMeasure.openUnitSquare := by
        rwa [← squareDomain_eq_openUnitSquare B c w]
      simpa only [globalDy, dif_pos hv, dif_pos hopen, z, w]
        using hline
    · rw [globalAmbientMap_eq_constant B c q a v hv]
      simpa only [globalDy, dif_neg hv] using
        (hasDerivAt_const y
          (DominantRibbonFunctions.outsideValue a))

end PolygonalSquarePullbacks
end SdpBounds
