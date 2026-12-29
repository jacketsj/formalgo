import SdpBounds.Proofs.PolygonalStripPullbacks

/-!
# Exact energy of the literal strip pullbacks

The normalized rectangle has longitudinal derivative `(3/2) ∂ₓ` in the
physical coordinates and Jacobian `(3/2) * width`.  Consequently its
rectangle-band energy

`(2/3) * width * ∫ ‖V‖²`

is exactly the sum of the physical horizontal energies of the source
collar, middle band, and target collar.  This file proves that identity,
then charges the resulting disjoint physical cells to the meromorphic
degree--area budget.
-/

open scoped ENNReal Manifold ContDiff Topology unitInterval
  RealInnerProductSpace BigOperators

namespace SdpBounds
namespace PolygonalStripEnergyBound

open Jacobians Jacobians.Dolbeault MeasureTheory Set
open Multigraph
open PolygonalEnergyCells
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- Horizontal physical energy density on one tagged strict strip cell. -/
noncomputable def pieceDxDensity
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (i : PolygonalStripEnergyCells.StripCell B c)
    (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (normSq
      (PlanarPullbackEnergy.Dx
        (PolygonalStripPullbacks.physicalPieceMap B c q a i) z))

/-- The three physical densities of one component edge, totalized by zero
outside their strict open cells. -/
noncomputable def edgePhysicalDensity
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : ComponentEdge B c)
    (z : ℂ) : ℝ≥0∞ :=
  (PolygonalStripEnergyCells.domain B c (e, .source)).indicator
      (pieceDxDensity B c q a (e, .source)) z +
    (PolygonalStripEnergyCells.domain B c (e, .middle)).indicator
      (pieceDxDensity B c q a (e, .middle)) z +
    (PolygonalStripEnergyCells.domain B c (e, .target)).indicator
      (pieceDxDensity B c q a (e, .target)) z

theorem measurable_pieceDxDensity
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (i : PolygonalStripEnergyCells.StripCell B c) :
    Measurable (pieceDxDensity B c q a i) := by
  exact
    (PlanarPullbackEnergy.measurable_normSq_Dx
      (PolygonalStripPullbacks.physicalPieceMap B c q a i)).ennreal_ofReal

theorem measurable_edgePhysicalDensity
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : ComponentEdge B c) :
    Measurable (edgePhysicalDensity B c q a e) := by
  unfold edgePhysicalDensity
  exact
    (((measurable_pieceDxDensity B c q a (e, .source)).indicator
      (PolygonalStripEnergyCells.isOpen_domain B c
        (e, .source)).measurableSet).add
      ((measurable_pieceDxDensity B c q a (e, .middle)).indicator
        (PolygonalStripEnergyCells.isOpen_domain B c
          (e, .middle)).measurableSet)).add
      ((measurable_pieceDxDensity B c q a (e, .target)).indicator
        (PolygonalStripEnergyCells.isOpen_domain B c
          (e, .target)).measurableSet)

/-- Integrating the totalized edge density over the full open physical
rectangle is exactly the sum over its three strict pieces. -/
theorem lintegral_edgePhysicalDensity
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : ComponentEdge B c) :
    (∫⁻ z in
        PhysicalRectangleMeasure.openRectangle
          (-1 / 4) (3 / 2) (B.width e.1),
        edgePhysicalDensity B c q a e z) =
      ((∫⁻ z in PolygonalStripEnergyCells.domain B c (e, .source),
          pieceDxDensity B c q a (e, .source) z) +
        ∫⁻ z in PolygonalStripEnergyCells.domain B c (e, .middle),
          pieceDxDensity B c q a (e, .middle) z) +
        ∫⁻ z in PolygonalStripEnergyCells.domain B c (e, .target),
          pieceDxDensity B c q a (e, .target) z := by
  have hpiece (k : PolygonalStripEnergyCells.Piece) :
      (∫⁻ z in
          PhysicalRectangleMeasure.openRectangle
            (-1 / 4) (3 / 2) (B.width e.1),
          (PolygonalStripEnergyCells.domain B c (e, k)).indicator
            (pieceDxDensity B c q a (e, k)) z) =
        ∫⁻ z in PolygonalStripEnergyCells.domain B c (e, k),
          pieceDxDensity B c q a (e, k) z := by
    rw [← MeasureTheory.lintegral_indicator
      (PolygonalStripEnergyCells.isOpen_domain B c (e, k)).measurableSet]
    change
      (∫⁻ z,
        (PolygonalStripEnergyCells.domain B c (e, k)).indicator
          (pieceDxDensity B c q a (e, k)) z
        ∂volume.restrict
          (PhysicalRectangleMeasure.openRectangle
            (-1 / 4) (3 / 2) (B.width e.1))) =
        ∫⁻ z,
          (PolygonalStripEnergyCells.domain B c (e, k)).indicator
            (pieceDxDensity B c q a (e, k)) z
          ∂volume
    rw [← lintegral_indicator
      (PhysicalRectangleMeasure.isOpen_openRectangle
        (-1 / 4) (3 / 2) (B.width e.1)).measurableSet]
    apply lintegral_congr
    intro z
    rw [Set.indicator_indicator]
    congr 1
    ext
    constructor
    · exact And.right
    · intro hz
      rcases k with (_ | _ | _)
      · simp only [PolygonalStripEnergyCells.domain,
          PhysicalRectangleMeasure.openRectangle,
          Set.mem_setOf_eq] at hz ⊢
        norm_num at hz ⊢
        refine ⟨?_, hz⟩
        exact
          ⟨⟨by linarith, by linarith⟩,
            ⟨hz.2.2.1, hz.2.2.2⟩⟩
      · simp only [PolygonalStripEnergyCells.domain,
          PhysicalRectangleMeasure.openRectangle,
          Set.mem_setOf_eq] at hz ⊢
        norm_num at hz ⊢
        refine ⟨?_, hz⟩
        exact
          ⟨⟨by linarith, by linarith⟩,
            ⟨hz.2.2.1, hz.2.2.2⟩⟩
      · simp only [PolygonalStripEnergyCells.domain,
          PhysicalRectangleMeasure.openRectangle,
          Set.mem_setOf_eq] at hz ⊢
        norm_num at hz ⊢
        refine ⟨?_, hz⟩
        exact
          ⟨⟨by linarith, by linarith⟩,
            ⟨hz.2.2.1, hz.2.2.2⟩⟩
  have hsource :
      Measurable
        ((PolygonalStripEnergyCells.domain B c
          (e, .source)).indicator
            (pieceDxDensity B c q a (e, .source))) :=
    (measurable_pieceDxDensity B c q a (e, .source)).indicator
      (PolygonalStripEnergyCells.isOpen_domain B c
        (e, .source)).measurableSet
  have hmiddle :
      Measurable
        ((PolygonalStripEnergyCells.domain B c
          (e, .middle)).indicator
            (pieceDxDensity B c q a (e, .middle))) :=
    (measurable_pieceDxDensity B c q a (e, .middle)).indicator
      (PolygonalStripEnergyCells.isOpen_domain B c
        (e, .middle)).measurableSet
  unfold edgePhysicalDensity
  rw [lintegral_add_left (hsource.add hmiddle)
      (fun z =>
        (PolygonalStripEnergyCells.domain B c (e, .target)).indicator
          (pieceDxDensity B c q a (e, .target)) z),
    lintegral_add_left hsource
      (fun z =>
        (PolygonalStripEnergyCells.domain B c (e, .middle)).indicator
          (pieceDxDensity B c q a (e, .middle)) z),
    hpiece .source, hpiece .middle, hpiece .target]

private theorem physical_mem_source_iff
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : ComponentEdge B c)
    {z : ℂ} (hzim : z.im ∈ Set.Ioo (0 : ℝ) 1) :
    PolygonalStripPullbacks.physicalPoint B e.1 z ∈
        PolygonalStripEnergyCells.domain B c (e, .source) ↔
      z.re ∈ Set.Ioo (0 : ℝ) (1 / 6) := by
  simp only [PolygonalStripEnergyCells.domain, Set.mem_setOf_eq,
    PolygonalStripPullbacks.physicalPoint_re,
    PolygonalStripPullbacks.physicalPoint_im]
  have hw := B.width_pos e.1
  have hy₀ : 0 < B.width e.1 * z.im := mul_pos hw hzim.1
  have hy₁ : B.width e.1 * z.im < B.width e.1 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hzim.2 hw
  constructor
  · intro hz
    norm_num at hz ⊢
    constructor <;> linarith
  · intro hz
    norm_num at hz ⊢
    exact ⟨by linarith, by linarith, hy₀, hy₁⟩

private theorem physical_mem_middle_iff
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : ComponentEdge B c)
    {z : ℂ} (hzim : z.im ∈ Set.Ioo (0 : ℝ) 1) :
    PolygonalStripPullbacks.physicalPoint B e.1 z ∈
        PolygonalStripEnergyCells.domain B c (e, .middle) ↔
      z.re ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6) := by
  simp only [PolygonalStripEnergyCells.domain, Set.mem_setOf_eq,
    PolygonalStripPullbacks.physicalPoint_re,
    PolygonalStripPullbacks.physicalPoint_im]
  have hw := B.width_pos e.1
  have hy₀ : 0 < B.width e.1 * z.im := mul_pos hw hzim.1
  have hy₁ : B.width e.1 * z.im < B.width e.1 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hzim.2 hw
  constructor
  · intro hz
    norm_num at hz ⊢
    constructor <;> linarith
  · intro hz
    norm_num at hz ⊢
    exact ⟨by linarith, by linarith, hy₀, hy₁⟩

private theorem physical_mem_target_iff
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : ComponentEdge B c)
    {z : ℂ} (hzim : z.im ∈ Set.Ioo (0 : ℝ) 1) :
    PolygonalStripPullbacks.physicalPoint B e.1 z ∈
        PolygonalStripEnergyCells.domain B c (e, .target) ↔
      z.re ∈ Set.Ioo (5 / 6 : ℝ) 1 := by
  simp only [PolygonalStripEnergyCells.domain, Set.mem_setOf_eq,
    PolygonalStripPullbacks.physicalPoint_re,
    PolygonalStripPullbacks.physicalPoint_im]
  have hw := B.width_pos e.1
  have hy₀ : 0 < B.width e.1 * z.im := mul_pos hw hzim.1
  have hy₁ : B.width e.1 * z.im < B.width e.1 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hzim.2 hw
  constructor
  · intro hz
    norm_num at hz ⊢
    constructor <;> linarith
  · intro hz
    norm_num at hz ⊢
    exact ⟨by linarith, by linarith, hy₀, hy₁⟩

private theorem ofReal_normSq_threeHalves_smul
    (x : StandardSphere.Sphere3) :
    ENNReal.ofReal (normSq ((3 / 2 : ℝ) • x)) =
      ENNReal.ofReal (9 / 4 : ℝ) *
        ENNReal.ofReal (normSq x) := by
  have hreal :
      normSq ((3 / 2 : ℝ) • x) =
        (9 / 4 : ℝ) * normSq x := by
    unfold normSq
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    ring
  rw [hreal, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9 / 4)]

/-- Pointwise normalized-to-physical density identity, including all four
outer boundary edges and both seam lines. -/
theorem ofReal_normSq_globalV_eq
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    (fun p : unitInterval × unitInterval =>
      ENNReal.ofReal
        (normSq
          (PolygonalStripPullbacks.globalV B c q a e
            (p.1, p.2)))) =
      PlanarCellMeasure.interiorRestriction
        (fun z =>
          ENNReal.ofReal (9 / 4 : ℝ) *
            edgePhysicalDensity B c q a ⟨e, he⟩
              (PolygonalStripPullbacks.physicalPoint B e z)) := by
  funext p
  classical
  let z : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩
  have hzunit : PlanarCellMeasure.unitSquareComplex p = z := by
    unfold PlanarCellMeasure.unitSquareComplex
      RibbonCollarCompatibility.unitSquareCoe
    apply Complex.ext <;> rfl
  by_cases hopen : z ∈ PlanarCellMeasure.openUnitSquare
  · have hr : (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := hopen.1
    have hu : (p.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := hopen.2
    have hsIff :=
      physical_mem_source_iff B c ⟨e, he⟩ (z := z) hu
    have hmIff :=
      physical_mem_middle_iff B c ⟨e, he⟩ (z := z) hu
    have htIff :=
      physical_mem_target_iff B c ⟨e, he⟩ (z := z) hu
    by_cases hs : (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 6)
    · have hm :
          ¬(p.1 : ℝ) ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6) := by
        intro h
        linarith [hs.2, h.1]
      have ht :
          ¬(p.1 : ℝ) ∈ Set.Ioo (5 / 6 : ℝ) 1 := by
        intro h
        linarith [hs.2, h.1]
      unfold PlanarCellMeasure.interiorRestriction
      rw [hzunit, if_pos hopen]
      simp only [PolygonalStripPullbacks.globalV, Prod.fst, Prod.snd,
        dif_pos he, dif_pos hu, dif_pos hs,
        edgePhysicalDensity,
        Set.indicator_of_mem (hsIff.mpr hs),
        Set.indicator_of_notMem (not_congr hmIff |>.mpr hm),
        Set.indicator_of_notMem (not_congr htIff |>.mpr ht)]
      rw [ofReal_normSq_threeHalves_smul]
      simp only [pieceDxDensity, add_zero]
      rfl
    · by_cases hm :
          (p.1 : ℝ) ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6)
      · have ht :
            ¬(p.1 : ℝ) ∈ Set.Ioo (5 / 6 : ℝ) 1 := by
          intro h
          linarith [hm.2, h.1]
        unfold PlanarCellMeasure.interiorRestriction
        rw [hzunit, if_pos hopen]
        simp only [PolygonalStripPullbacks.globalV, Prod.fst, Prod.snd,
          dif_pos he, dif_pos hu, dif_neg hs, dif_pos hm,
          edgePhysicalDensity,
          Set.indicator_of_notMem (not_congr hsIff |>.mpr hs),
          Set.indicator_of_mem (hmIff.mpr hm),
          Set.indicator_of_notMem (not_congr htIff |>.mpr ht)]
        rw [ofReal_normSq_threeHalves_smul]
        simp only [pieceDxDensity, zero_add, add_zero]
        rfl
      · by_cases ht :
          (p.1 : ℝ) ∈ Set.Ioo (5 / 6 : ℝ) 1
        · unfold PlanarCellMeasure.interiorRestriction
          rw [hzunit, if_pos hopen]
          simp only [PolygonalStripPullbacks.globalV, Prod.fst, Prod.snd,
            dif_pos he, dif_pos hu, dif_neg hs, dif_neg hm,
            dif_pos ht, edgePhysicalDensity,
            Set.indicator_of_notMem (not_congr hsIff |>.mpr hs),
            Set.indicator_of_notMem (not_congr hmIff |>.mpr hm),
            Set.indicator_of_mem (htIff.mpr ht)]
          rw [ofReal_normSq_threeHalves_smul]
          simp only [pieceDxDensity, zero_add]
          rfl
        · unfold PlanarCellMeasure.interiorRestriction
          rw [hzunit, if_pos hopen]
          have hVzero :
              PolygonalStripPullbacks.globalV B c q a e
                ((p.1 : ℝ), (p.2 : ℝ)) = 0 := by
            simp only [PolygonalStripPullbacks.globalV,
              Prod.fst, Prod.snd, dif_pos he, dif_pos hu,
              dif_neg hs, dif_neg hm, dif_neg ht]
          rw [hVzero]
          simp only [edgePhysicalDensity,
            Set.indicator_of_notMem (not_congr hsIff |>.mpr hs),
            Set.indicator_of_notMem (not_congr hmIff |>.mpr hm),
            Set.indicator_of_notMem (not_congr htIff |>.mpr ht),
            add_zero, zero_add, mul_zero]
          simp [normSq]
  · unfold PlanarCellMeasure.interiorRestriction
    rw [hzunit, if_neg hopen]
    have hzero :
        PolygonalStripPullbacks.globalV B c q a e
          ((p.1 : ℝ), (p.2 : ℝ)) = 0 := by
      unfold PolygonalStripPullbacks.globalV
      rw [dif_pos he]
      by_cases hu : (p.2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
      · rw [dif_pos hu]
        by_cases hs : (p.1 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 6)
        · exfalso
          exact hopen ⟨⟨hs.1, hs.2.trans (by norm_num)⟩, hu⟩
        · rw [dif_neg hs]
          by_cases hm :
              (p.1 : ℝ) ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6)
          · exfalso
            exact hopen
              ⟨⟨(by linarith [hm.1]), hm.2.trans (by norm_num)⟩, hu⟩
          · rw [dif_neg hm]
            by_cases ht :
                (p.1 : ℝ) ∈ Set.Ioo (5 / 6 : ℝ) 1
            · exfalso
              exact hopen ⟨⟨(by linarith [ht.1]), ht.2⟩, hu⟩
            · rw [dif_neg ht]
      · rw [dif_neg hu]
    rw [hzero]
    simp [normSq]

/-- Exact Jacobian cancellation for one component edge.  This is the
normalization used by `RectangleBandAssembly.Data.bandEnergy`. -/
theorem scaled_lintegral_globalV_eq
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    ENNReal.ofReal ((2 / 3 : ℝ) * B.width e) *
        (∫⁻ p : unitInterval × unitInterval,
          ENNReal.ofReal
            (normSq
              (PolygonalStripPullbacks.globalV B c q a e
                (p.1, p.2)))
          ∂SquareEstimate.squareMeasure) =
      ((∫⁻ z in PolygonalStripEnergyCells.domain B c
            (⟨e, he⟩, .source),
          pieceDxDensity B c q a (⟨e, he⟩, .source) z) +
        ∫⁻ z in PolygonalStripEnergyCells.domain B c
            (⟨e, he⟩, .middle),
          pieceDxDensity B c q a (⟨e, he⟩, .middle) z) +
        ∫⁻ z in PolygonalStripEnergyCells.domain B c
            (⟨e, he⟩, .target),
          pieceDxDensity B c q a (⟨e, he⟩, .target) z := by
  let A : ℝ≥0∞ :=
    ∫⁻ z in PlanarCellMeasure.openUnitSquare,
      edgePhysicalDensity B c q a ⟨e, he⟩
        (PolygonalStripPullbacks.physicalPoint B e z)
  have haffMeas :
      Measurable
        (PolygonalStripPullbacks.physicalPoint B e) := by
    exact
      (PhysicalRectangleMeasure.measurePreserving_affine
        (-1 / 4) (3 / 2) (B.width e)
        (by norm_num) (B.width_pos e)).measurable
  have hcompMeas :
      Measurable
        (fun z =>
          edgePhysicalDensity B c q a ⟨e, he⟩
            (PolygonalStripPullbacks.physicalPoint B e z)) :=
    (measurable_edgePhysicalDensity B c q a ⟨e, he⟩).comp
      haffMeas
  have hV :
      (∫⁻ p : unitInterval × unitInterval,
        ENNReal.ofReal
          (normSq
            (PolygonalStripPullbacks.globalV B c q a e
              (p.1, p.2)))
        ∂SquareEstimate.squareMeasure) =
        ENNReal.ofReal (9 / 4 : ℝ) * A := by
    rw [ofReal_normSq_globalV_eq B c q a e he]
    rw [PlanarCellMeasure.lintegral_interiorRestriction]
    rw [lintegral_const_mul (ENNReal.ofReal (9 / 4 : ℝ))
      hcompMeas]
  have hjac :
      ENNReal.ofReal ((3 / 2 : ℝ) * B.width e) * A =
        ∫⁻ z in
          PhysicalRectangleMeasure.openRectangle
            (-1 / 4) (3 / 2) (B.width e),
          edgePhysicalDensity B c q a ⟨e, he⟩ z := by
    simpa only [A, PolygonalStripPullbacks.physicalPoint,
      PlanarCellMeasure.lintegral_interiorRestriction] using
      (PhysicalRectangleMeasure.jacobian_mul_lintegral
        (-1 / 4) (3 / 2) (B.width e)
        (by norm_num) (B.width_pos e)
        (edgePhysicalDensity B c q a ⟨e, he⟩))
  have hconst :
      ENNReal.ofReal ((2 / 3 : ℝ) * B.width e) *
          ENNReal.ofReal (9 / 4 : ℝ) =
        ENNReal.ofReal ((3 / 2 : ℝ) * B.width e) := by
    rw [← ENNReal.ofReal_mul
      (mul_nonneg (by norm_num) (B.width_pos e).le)]
    congr 1
    ring
  rw [hV, ← mul_assoc, hconst, hjac]
  exact lintegral_edgePhysicalDensity B c q a ⟨e, he⟩

/-- The global strip degree estimate makes every individual strip-cell
chart energy finite. -/
theorem stripChartEnergy_lintegral_finite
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
    (ha : normSq a < 1)
    (i : PolygonalStripEnergyCells.StripCell B c) :
    (∫⁻ z in PolygonalStripEnergyCells.domain B c i,
      PlanarPullbackEnergy.chartEnergy a
        (PolygonalFiniteRepresentations.stripRepresentation
          B c q i) z) < (∞ : ℝ≥0∞) := by
  have hglobal :=
    PolygonalFiniteRepresentations.strip_lintegral_le_degree
      B c hsquareChart hbandChart P hPsquare hPband
      q hq hnc d hpoles a ha
  have hterm :
      (∫⁻ z in PolygonalStripEnergyCells.domain B c i,
        PlanarPullbackEnergy.chartEnergy a
          (PolygonalFiniteRepresentations.stripRepresentation
            B c q i) z) ≤
        d * ENNReal.ofReal (8 * Real.pi) := by
    refine
      (ENNReal.le_tsum
        (f := fun j : PolygonalStripEnergyCells.StripCell B c =>
          ∫⁻ z in PolygonalStripEnergyCells.domain B c j,
            PlanarPullbackEnergy.chartEnergy a
              (PolygonalFiniteRepresentations.stripRepresentation
                B c q j) z) i).trans ?_
    simpa only [PlanarPullbackEnergy.chartEnergy] using hglobal
  exact hterm.trans_lt (by finiteness)

/-- Each physical horizontal strip energy is finite. -/
theorem pieceDx_lintegral_finite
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
    (ha : normSq a < 1)
    (i : PolygonalStripEnergyCells.StripCell B c) :
    (∫⁻ z in PolygonalStripEnergyCells.domain B c i,
      pieceDxDensity B c q a i z) < (∞ : ℝ≥0∞) := by
  let T :=
    PolygonalFiniteRepresentations.stripRepresentation B c q i
  have hT :
      DifferentiableOn ℂ T
        (PolygonalStripEnergyCells.domain B c i) :=
    PolygonalFiniteRepresentations.stripRepresentation_differentiableOn
      B c hsquareChart hbandChart P hPsquare hPband q hq i
  have hEq :=
    PolygonalStripPullbacks.physicalPieceMap_eq_centeredAffineMap
      B c P hPsquare hPband q hq a i
  have hfinite :=
    stripChartEnergy_lintegral_finite
      B c hsquareChart hbandChart P hPsquare hPband
      q hq hnc d hpoles a ha i
  have hint :
      IntegrableOn
        (fun z =>
          normSq
            (PlanarPullbackEnergy.Dx
              (PolygonalStripPullbacks.physicalPieceMap
                B c q a i) z))
        (PolygonalStripEnergyCells.domain B c i) :=
    PlanarPullbackEnergy.integrableOn_normSq_Dx
      (PolygonalStripEnergyCells.isOpen_domain B c i)
      hT ha hEq hfinite
  have hne :
      (∫⁻ z in PolygonalStripEnergyCells.domain B c i,
        pieceDxDensity B c q a i z) ≠ (∞ : ℝ≥0∞) := by
    unfold pieceDxDensity
    exact
      (lintegral_ofReal_ne_top_iff_integrable
        (PlanarPullbackEnergy.measurable_normSq_Dx
          (PolygonalStripPullbacks.physicalPieceMap
            B c q a i)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => sq_nonneg _)).mpr hint
  exact lt_top_iff_ne_top.mpr hne

/-- The normalized squared long derivative is integrable on every graph
edge, including edges outside the selected component. -/
theorem globalVSq_integrable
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
    (ha : normSq a < 1)
    (e : G.Edge) :
    Integrable
      (fun p : unitInterval × unitInterval =>
        normSq
          (PolygonalStripPullbacks.globalV B c q a e
            (p.1, p.2)))
      SquareEstimate.squareMeasure := by
  classical
  by_cases he : B.rotationSystem.componentOf (G.source e) = c
  · let Vint : ℝ≥0∞ :=
      ∫⁻ p : unitInterval × unitInterval,
        ENNReal.ofReal
          (normSq
            (PolygonalStripPullbacks.globalV B c q a e
              (p.1, p.2)))
        ∂SquareEstimate.squareMeasure
    have hscaled :=
      scaled_lintegral_globalV_eq B c q a e he
    have hright :
        (((∫⁻ z in PolygonalStripEnergyCells.domain B c
              (⟨e, he⟩, .source),
            pieceDxDensity B c q a (⟨e, he⟩, .source) z) +
          ∫⁻ z in PolygonalStripEnergyCells.domain B c
              (⟨e, he⟩, .middle),
            pieceDxDensity B c q a (⟨e, he⟩, .middle) z) +
          ∫⁻ z in PolygonalStripEnergyCells.domain B c
              (⟨e, he⟩, .target),
            pieceDxDensity B c q a (⟨e, he⟩, .target) z) <
          (∞ : ℝ≥0∞) := by
      exact
        ENNReal.add_lt_top.mpr
          ⟨ENNReal.add_lt_top.mpr
            ⟨pieceDx_lintegral_finite
              B c hsquareChart hbandChart P hPsquare hPband
              q hq hnc d hpoles a ha (⟨e, he⟩, .source),
            pieceDx_lintegral_finite
              B c hsquareChart hbandChart P hPsquare hPband
              q hq hnc d hpoles a ha (⟨e, he⟩, .middle)⟩,
          pieceDx_lintegral_finite
            B c hsquareChart hbandChart P hPsquare hPband
            q hq hnc d hpoles a ha (⟨e, he⟩, .target)⟩
    have hVint : Vint < (∞ : ℝ≥0∞) := by
      by_contra htop
      have hVtop : Vint = (∞ : ℝ≥0∞) :=
        top_unique (not_lt.mp htop)
      have hk :
          ENNReal.ofReal ((2 / 3 : ℝ) * B.width e) ≠ 0 := by
        exact ne_of_gt
          (ENNReal.ofReal_pos.mpr
            (mul_pos (by norm_num) (B.width_pos e)))
      rw [show
          (∫⁻ p : unitInterval × unitInterval,
            ENNReal.ofReal
              (normSq
                (PolygonalStripPullbacks.globalV B c q a e
                  (p.1, p.2)))
            ∂SquareEstimate.squareMeasure) = Vint by rfl,
        hVtop, ENNReal.mul_top hk] at hscaled
      exact (ne_of_lt hright) hscaled.symm
    have hVmeas :
        Measurable
          (fun p : unitInterval × unitInterval =>
            PolygonalStripPullbacks.globalV B c q a e
              (p.1, p.2)) := by
      exact
        (PolygonalStripPullbacks.measurable_globalV
          B c q a e).comp
            RibbonCollarCompatibility.measurableEmbedding_unitSquareCoe.measurable
    apply
      (lintegral_ofReal_ne_top_iff_integrable
        ((hVmeas.norm.pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p => sq_nonneg _)).mp
    exact ne_of_lt hVint
  · have hzero :
        (fun p : unitInterval × unitInterval =>
          normSq
            (PolygonalStripPullbacks.globalV B c q a e
              (p.1, p.2))) = 0 := by
      funext p
      simp [PolygonalStripPullbacks.globalV, he, normSq]
    rw [hzero]
    exact integrable_zero _ _ _

theorem globalV_integrable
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
    (ha : normSq a < 1)
    (e : G.Edge) :
    Integrable
      (fun p : unitInterval × unitInterval =>
        PolygonalStripPullbacks.globalV B c q a e
          (p.1, p.2))
      SquareEstimate.squareMeasure := by
  have hsq :=
    globalVSq_integrable
      B c hsquareChart hbandChart P hPsquare hPband
      q hq hnc d hpoles a ha e
  have hmeas :
      Measurable
        (fun p : unitInterval × unitInterval =>
          PolygonalStripPullbacks.globalV B c q a e
            (p.1, p.2)) := by
    exact
      (PolygonalStripPullbacks.measurable_globalV B c q a e).comp
        RibbonCollarCompatibility.measurableEmbedding_unitSquareCoe.measurable
  have hmajorant :
      Integrable
        (fun p : unitInterval × unitInterval =>
          1 + normSq
            (PolygonalStripPullbacks.globalV B c q a e
              (p.1, p.2)))
        SquareEstimate.squareMeasure :=
    (integrable_const 1).add hsq
  apply hmajorant.mono' hmeas.aestronglyMeasurable
  filter_upwards with p
  unfold normSq
  nlinarith
    [sq_nonneg
      (‖PolygonalStripPullbacks.globalV B c q a e
        (p.1, p.2)‖ - 1 / 2),
      norm_nonneg
        (PolygonalStripPullbacks.globalV B c q a e
          (p.1, p.2))]

/-- Complete interior-Sobolev rectangle package supplied by the literal
meromorphic strip pullbacks. -/
noncomputable def rectangleDataOfDegree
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
    (ha : normSq a < 1) :
    InteriorCellAssembly.RectangleData
      G StandardSphere.Sphere3 B := by
  have hV (e : G.Edge) :=
    globalV_integrable
      B c hsquareChart hbandChart P hPsquare hPband
      q hq hnc d hpoles a ha e
  have hVsq (e : G.Edge) :=
    globalVSq_integrable
      B c hsquareChart hbandChart P hPsquare hPband
      q hq hnc d hpoles a ha e
  exact
    { F := PolygonalStripPullbacks.globalF B c q a
      V := PolygonalStripPullbacks.globalV B c q a
      F_continuousOn :=
        PolygonalStripPullbacks.globalF_continuousOn B c q a ha
      V_integrable := hV
      VSq_integrable := hVsq
      V_crossSection_integrable := fun e => by
        simpa only [Prod.fst, Prod.snd] using (hV e).prod_right_ae
      VSq_crossSection_integrable :=
        fun e => by
          simpa only [Prod.fst, Prod.snd] using
            (hVsq e).prod_right_ae
      V_line_integrable := fun e => by
        simpa only [Prod.fst, Prod.snd] using (hV e).prod_left_ae
      VSq_line_integrable := fun e => by
        simpa only [Prod.fst, Prod.snd] using
          (hVsq e).prod_left_ae
      hasDeriv₁ :=
        PolygonalStripPullbacks.hasDerivAt_globalF
          B c hsquareChart hbandChart P hPsquare hPband
          q hq a ha }

/-- Physical horizontal energy on one component edge. -/
noncomputable def componentEdgeDxEnergy
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : ComponentEdge B c) : ℝ≥0∞ :=
  ((∫⁻ z in PolygonalStripEnergyCells.domain B c (e, .source),
      pieceDxDensity B c q a (e, .source) z) +
    ∫⁻ z in PolygonalStripEnergyCells.domain B c (e, .middle),
      pieceDxDensity B c q a (e, .middle) z) +
    ∫⁻ z in PolygonalStripEnergyCells.domain B c (e, .target),
      pieceDxDensity B c q a (e, .target) z

private theorem sum_piece_eq
    {M : Type*} [AddCommMonoid M]
    (f : PolygonalStripEnergyCells.Piece → M) :
    (∑ k, f k) = f .source + f .middle + f .target := by
  classical
  have huniv :
      (Finset.univ : Finset PolygonalStripEnergyCells.Piece) =
        {.source, .middle, .target} := by
    ext k
    fin_cases k <;> simp
  rw [huniv]
  simp [add_comm, add_left_comm, add_assoc]

/-- Horizontal energy on one strict physical piece is bounded by its full
conformal chart energy. -/
theorem pieceDx_lintegral_le_chartEnergy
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
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1)
    (i : PolygonalStripEnergyCells.StripCell B c) :
    (∫⁻ z in PolygonalStripEnergyCells.domain B c i,
      pieceDxDensity B c q a i z) ≤
      ∫⁻ z in PolygonalStripEnergyCells.domain B c i,
        PlanarPullbackEnergy.chartEnergy a
          (PolygonalFiniteRepresentations.stripRepresentation
            B c q i) z := by
  let T :=
    PolygonalFiniteRepresentations.stripRepresentation B c q i
  have hT :
      DifferentiableOn ℂ T
        (PolygonalStripEnergyCells.domain B c i) :=
    PolygonalFiniteRepresentations.stripRepresentation_differentiableOn
      B c hsquareChart hbandChart P hPsquare hPband q hq i
  have hEq :=
    PolygonalStripPullbacks.physicalPieceMap_eq_centeredAffineMap
      B c P hPsquare hPband q hq a i
  apply setLIntegral_mono'
    (PolygonalStripEnergyCells.isOpen_domain B c i).measurableSet
  intro z hz
  unfold pieceDxDensity
  calc
    ENNReal.ofReal
        (normSq
          (PlanarPullbackEnergy.Dx
            (PolygonalStripPullbacks.physicalPieceMap
              B c q a i) z)) ≤
      ENNReal.ofReal
        (normSq
            (PlanarPullbackEnergy.Dx
              (PolygonalStripPullbacks.physicalPieceMap
                B c q a i) z) +
          normSq
            (PlanarPullbackEnergy.Dy
              (PolygonalStripPullbacks.physicalPieceMap
                B c q a i) z)) := by
      exact ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (sq_nonneg _))
    _ = PlanarPullbackEnergy.chartEnergy a T z := by
      rw [PlanarPullbackEnergy.coordinateEnergy_eq
        (PolygonalStripEnergyCells.isOpen_domain B c i)
        hT ha hEq hz]
      exact ENNReal.ofReal_mul
        (Complex.normSq_nonneg (deriv T z))

/-- All physical strip horizontal energies together consume at most the
single component degree budget. -/
theorem sum_componentEdgeDxEnergy_le_degree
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
    (ha : normSq a < 1) :
    (∑ e : ComponentEdge B c,
      componentEdgeDxEnergy B c q a e) ≤
      d * ENNReal.ofReal (8 * Real.pi) := by
  let C :
      PolygonalStripEnergyCells.StripCell B c → ℝ≥0∞ :=
    fun i =>
      ∫⁻ z in PolygonalStripEnergyCells.domain B c i,
        PlanarPullbackEnergy.chartEnergy a
          (PolygonalFiniteRepresentations.stripRepresentation
            B c q i) z
  calc
    (∑ e : ComponentEdge B c,
        componentEdgeDxEnergy B c q a e) ≤
        ∑ e : ComponentEdge B c,
          (C (e, .source) + C (e, .middle) + C (e, .target)) := by
      apply Finset.sum_le_sum
      intro e he
      unfold componentEdgeDxEnergy
      exact
        add_le_add
          (add_le_add
            (pieceDx_lintegral_le_chartEnergy
              B c hsquareChart hbandChart P hPsquare hPband
              q hq a ha (e, .source))
            (pieceDx_lintegral_le_chartEnergy
              B c hsquareChart hbandChart P hPsquare hPband
              q hq a ha (e, .middle)))
          (pieceDx_lintegral_le_chartEnergy
            B c hsquareChart hbandChart P hPsquare hPband
            q hq a ha (e, .target))
    _ = ∑ e : ComponentEdge B c,
          ∑ k : PolygonalStripEnergyCells.Piece, C (e, k) := by
      apply Fintype.sum_congr
      intro e
      rw [sum_piece_eq]
    _ = ∑ i : PolygonalStripEnergyCells.StripCell B c, C i := by
      rw [Fintype.sum_prod_type]
    _ = ∑' i : PolygonalStripEnergyCells.StripCell B c, C i := by
      rw [tsum_fintype]
    _ ≤ d * ENNReal.ofReal (8 * Real.pi) := by
      have h :=
        PolygonalFiniteRepresentations.strip_lintegral_le_degree
          B c hsquareChart hbandChart P hPsquare hPband
          q hq hnc d hpoles a ha
      simpa only [C, PlanarPullbackEnergy.chartEnergy] using h

/-- Ordinary normalized rectangle energy before packaging it as
`RectangleBandAssembly.Data.bandEnergy`. -/
noncomputable def globalBandEnergy
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge) : ℝ :=
  (2 / 3 : ℝ) * B.width e *
    (∫ p : unitInterval × unitInterval,
      normSq
        (PolygonalStripPullbacks.globalV B c q a e
          (p.1, p.2))
      ∂SquareEstimate.squareMeasure)

theorem globalBandEnergy_nonneg
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge) :
    0 ≤ globalBandEnergy B c q a e := by
  unfold globalBandEnergy
  exact
    mul_nonneg
      (mul_nonneg (by norm_num) (B.width_pos e).le)
      (integral_nonneg fun _ => sq_nonneg _)

theorem globalBandEnergy_eq_zero
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) ≠ c) :
    globalBandEnergy B c q a e = 0 := by
  unfold globalBandEnergy
  have hzero :
      (fun p : unitInterval × unitInterval =>
        normSq
          (PolygonalStripPullbacks.globalV B c q a e
            (p.1, p.2))) = 0 := by
    funext p
    simp [PolygonalStripPullbacks.globalV, he, normSq]
  rw [hzero]
  simp

theorem ofReal_globalBandEnergy_eq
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
    (ha : normSq a < 1)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c) :
    ENNReal.ofReal (globalBandEnergy B c q a e) =
      componentEdgeDxEnergy B c q a ⟨e, he⟩ := by
  have hint :=
    globalVSq_integrable
      B c hsquareChart hbandChart P hPsquare hPband
      q hq hnc d hpoles a ha e
  unfold globalBandEnergy
  rw [ENNReal.ofReal_mul
    (mul_nonneg (by norm_num) (B.width_pos e).le)]
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun p => sq_nonneg _)]
  exact scaled_lintegral_globalV_eq B c q a e he

/-- Summing the ordinary normalized rectangle energies over all graph
edges costs at most `8πd`. -/
theorem sum_globalBandEnergy_le_degree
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
    (ha : normSq a < 1) :
    (∑ e : G.Edge, globalBandEnergy B c q a e) ≤
      8 * Real.pi * d := by
  let L : ComponentEdge B c → ℝ≥0∞ :=
    componentEdgeDxEnergy B c q a
  have hpoint (e : G.Edge) :
      ENNReal.ofReal (globalBandEnergy B c q a e) =
        if he : B.rotationSystem.componentOf (G.source e) = c then
          L ⟨e, he⟩
        else 0 := by
    classical
    split
    next he =>
      exact ofReal_globalBandEnergy_eq
        B c hsquareChart hbandChart P hPsquare hPband
        q hq hnc d hpoles a ha e he
    next he =>
      rw [globalBandEnergy_eq_zero B c q a e he]
      simp
  have hsum :
      (∑ e : G.Edge,
        ENNReal.ofReal (globalBandEnergy B c q a e)) =
        ∑ e : ComponentEdge B c, L e := by
    classical
    calc
      _ = ∑ e : G.Edge,
          if he : B.rotationSystem.componentOf (G.source e) = c then
            L ⟨e, he⟩
          else 0 :=
        Fintype.sum_congr _ _ hpoint
      _ = ∑ e : ComponentEdge B c, L e := by
        let f : G.Edge → ℝ≥0∞ :=
          fun e =>
            if he :
                B.rotationSystem.componentOf (G.source e) = c then
              L ⟨e, he⟩
            else 0
        calc
          (∑ e : G.Edge, f e) =
              ∑ e ∈ (Finset.univ.filter
                (fun e : G.Edge =>
                  B.rotationSystem.componentOf (G.source e) = c)),
                f e := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro e _
            simp only [f]
            split <;> simp_all
          _ = ∑ e : ComponentEdge B c, f e.1 := by
            exact Finset.sum_subtype
              (Finset.univ.filter
                (fun e : G.Edge =>
                  B.rotationSystem.componentOf (G.source e) = c))
              (fun e => by simp) f
          _ = ∑ e : ComponentEdge B c, L e := by
            apply Fintype.sum_congr
            intro e
            simp only [f, dif_pos e.2]
  have hdegree :=
    sum_componentEdgeDxEnergy_le_degree
      B c hsquareChart hbandChart P hPsquare hPband
      q hq hnc d hpoles a ha
  have hENN :
      ENNReal.ofReal
          (∑ e : G.Edge, globalBandEnergy B c q a e) ≤
        ENNReal.ofReal (8 * Real.pi * d) := by
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun e _ => globalBandEnergy_nonneg B c q a e)]
    rw [hsum]
    calc
      _ ≤ d * ENNReal.ofReal (8 * Real.pi) := hdegree
      _ = ENNReal.ofReal (8 * Real.pi * d) := by
        rw [mul_comm (d : ℝ≥0∞)]
        rw [← ENNReal.ofReal_natCast d]
        rw [← ENNReal.ofReal_mul
          (by positivity : 0 ≤ 8 * Real.pi)]
  exact
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_nonneg)
        (Nat.cast_nonneg d))).mp hENN

/-- Rectangle-band data used by the final ribbon assembly. -/
noncomputable def rectangleBandDataOfDegree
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
    (ha : normSq a < 1) :
    RectangleBandAssembly.Data G StandardSphere.Sphere3 B :=
  (rectangleDataOfDegree
    B c hsquareChart hbandChart P hPsquare hPband
    q hq hnc d hpoles a ha).toRectangleBandData

theorem rectangleBandData_bandEnergy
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
    (ha : normSq a < 1)
    (e : G.Edge) :
    (rectangleBandDataOfDegree
      B c hsquareChart hbandChart P hPsquare hPband
      q hq hnc d hpoles a ha).bandEnergy e =
        globalBandEnergy B c q a e := by
  rfl

theorem sum_rectangleBandData_bandEnergy_le_degree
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
    (ha : normSq a < 1) :
    (∑ e : G.Edge,
      (rectangleBandDataOfDegree
        B c hsquareChart hbandChart P hPsquare hPband
        q hq hnc d hpoles a ha).bandEnergy e) ≤
      8 * Real.pi * d := by
  simpa only [rectangleBandData_bandEnergy] using
    (sum_globalBandEnergy_le_degree
      B c hsquareChart hbandChart P hPsquare hPband
      q hq hnc d hpoles a ha)

end PolygonalStripEnergyBound
end SdpBounds
