import SdpBounds.Proofs.InteriorCellAssembly
import SdpBounds.Proofs.PhysicalRectangleMeasure
import SdpBounds.Proofs.PolygonalFiniteRepresentations
import SdpBounds.Proofs.RibbonCollarCompatibility

/-!
# Meromorphic pullbacks on the literal collar--band--collar strips

The function used by the rectangle estimate is the continuous normalized
strip map.  Its derivative is read in the three disjoint physical
coordinates

`x = -1/4 + (3/2) r`, `y = width * u`.

This file proves the exact pointwise identification between those two
presentations.  Thus the two seam values are supplied by continuity of the
quotient strip, while all differentiability and energy calculations take
place strictly inside the three holomorphic physical cells.
-/

open scoped ENNReal Manifold ContDiff Topology unitInterval
  RealInnerProductSpace

namespace SdpBounds
namespace PolygonalStripPullbacks

open Jacobians Jacobians.Dolbeault MeasureTheory Set
open Multigraph
open PolygonalEnergyCells
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- Physical coordinate of a normalized strip point. -/
noncomputable def physicalPoint
    (B : RibbonBlueprint G) (e : G.Edge) (z : ℂ) : ℂ :=
  PhysicalRectangleMeasure.affine (-1 / 4) (3 / 2)
    (B.width e) z

/-- The centered surface map evaluated through one strict physical strip
cell.  Its harmless totalization outside the cell is never differentiated
there. -/
noncomputable def physicalPieceMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (i : PolygonalStripEnergyCells.StripCell B c)
    (z : ℂ) : StandardSphere.Sphere3 :=
  DominantRibbonFunctions.centeredMap q a
    (PolygonalStripEnergyCells.parameterization B c i z)

/-- The literal continuous normalized strip pullback, extended from the
closed square to the plane by coordinatewise clamping. -/
noncomputable def normalizedAmbientMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge) (z : ℂ) : StandardSphere.Sphere3 :=
  RibbonCollarCompatibility.ambientExtension
    (DominantRibbonFunctions.stripFunction B c
      (DominantRibbonFunctions.centeredMap q a)
      (DominantRibbonFunctions.outsideValue a) e)
    (z.re, z.im)

theorem continuous_normalizedAmbientMap
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1)
    (e : G.Edge) :
    Continuous (normalizedAmbientMap B c q a e) := by
  unfold normalizedAmbientMap
  exact
    (RibbonCollarCompatibility.continuous_ambientExtension _
      (DominantRibbonFunctions.continuous_stripFunction B c
        (DominantRibbonFunctions.centeredMap q a)
        (CenteredLowPole.continuous_centeredSphereMap q a ha)
        (DominantRibbonFunctions.outsideValue a) e)).comp
      (Complex.continuous_re.prodMk Complex.continuous_im)

private theorem sourceDepth_eq
    (r : unitInterval) (hr : (r : ℝ) < 1 / 6) :
    PolygonalRibbonStrip.sourceDepth r =
      1 / 4 - (3 / 2) * (r : ℝ) := by
  unfold PolygonalRibbonStrip.sourceDepth
  rw [max_eq_right]
  linarith

private theorem bandLong_eq
    (r : unitInterval)
    (hr₀ : 1 / 6 < (r : ℝ)) (hr₁ : (r : ℝ) < 5 / 6) :
    PolygonalRibbonStrip.bandLong r =
      (3 / 2) * (r : ℝ) - 1 / 4 := by
  unfold PolygonalRibbonStrip.bandLong
  rw [min_eq_right, max_eq_right] <;> linarith

private theorem targetDepth_eq
    (r : unitInterval) (hr : 5 / 6 < (r : ℝ)) :
    PolygonalRibbonStrip.targetDepth r =
      (3 / 2) * (r : ℝ) - 5 / 4 := by
  unfold PolygonalRibbonStrip.targetDepth
  rw [max_eq_right, min_eq_right]
  · linarith [r.property.2]
  · linarith

theorem physicalPoint_re
    (B : RibbonBlueprint G) (e : G.Edge) (z : ℂ) :
    (physicalPoint B e z).re =
      -1 / 4 + (3 / 2) * z.re := by
  rfl

theorem physicalPoint_im
    (B : RibbonBlueprint G) (e : G.Edge) (z : ℂ) :
    (physicalPoint B e z).im = B.width e * z.im := by
  rfl

theorem physicalPoint_mem_source
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    {z : ℂ}
    (hzre : z.re ∈ Set.Ioo (0 : ℝ) (1 / 6))
    (hzim : z.im ∈ Set.Ioo (0 : ℝ) 1) :
    physicalPoint B e z ∈
      PolygonalStripEnergyCells.domain B c
        (⟨e, he⟩, .source) := by
  simp only [PolygonalStripEnergyCells.domain, Set.mem_setOf_eq,
    physicalPoint_re, physicalPoint_im]
  have hw := B.width_pos e
  constructor
  · norm_num at hzre ⊢
    linarith
  constructor
  · norm_num at hzre ⊢
    linarith
  constructor
  · exact mul_pos hw hzim.1
  · simpa only [mul_one] using
      (mul_lt_mul_of_pos_left hzim.2 hw)

theorem physicalPoint_mem_middle
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    {z : ℂ}
    (hzre : z.re ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6))
    (hzim : z.im ∈ Set.Ioo (0 : ℝ) 1) :
    physicalPoint B e z ∈
      PolygonalStripEnergyCells.domain B c
        (⟨e, he⟩, .middle) := by
  simp only [PolygonalStripEnergyCells.domain, Set.mem_setOf_eq,
    physicalPoint_re, physicalPoint_im]
  have hw := B.width_pos e
  constructor
  · norm_num at hzre ⊢
    linarith
  constructor
  · norm_num at hzre ⊢
    linarith
  constructor
  · exact mul_pos hw hzim.1
  · simpa only [mul_one] using
      (mul_lt_mul_of_pos_left hzim.2 hw)

theorem physicalPoint_mem_target
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    {z : ℂ}
    (hzre : z.re ∈ Set.Ioo (5 / 6 : ℝ) 1)
    (hzim : z.im ∈ Set.Ioo (0 : ℝ) 1) :
    physicalPoint B e z ∈
      PolygonalStripEnergyCells.domain B c
        (⟨e, he⟩, .target) := by
  simp only [PolygonalStripEnergyCells.domain, Set.mem_setOf_eq,
    physicalPoint_re, physicalPoint_im]
  have hw := B.width_pos e
  constructor
  · norm_num at hzre ⊢
    linarith
  constructor
  · norm_num at hzre ⊢
    linarith
  constructor
  · exact mul_pos hw hzim.1
  · simpa only [mul_one] using
      (mul_lt_mul_of_pos_left hzim.2 hw)

/-- On the first open sixth, the normalized quotient strip is exactly the
source physical-cell parameterization. -/
theorem normalizedAmbientMap_eq_source
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (z : ℂ)
    (hzre : z.re ∈ Set.Ioo (0 : ℝ) (1 / 6))
    (hzim : z.im ∈ Set.Ioo (0 : ℝ) 1) :
    normalizedAmbientMap B c q a e z =
      physicalPieceMap B c q a
        (⟨e, he⟩, .source) (physicalPoint B e z) := by
  let r : unitInterval :=
    ⟨z.re, ⟨hzre.1.le, (hzre.2.trans (by norm_num)).le⟩⟩
  let u : unitInterval :=
    ⟨z.im, ⟨hzim.1.le, hzim.2.le⟩⟩
  have hp :
      physicalPoint B e z ∈
        PolygonalStripEnergyCells.domain B c
          (⟨e, he⟩, .source) := by
    simp only [PolygonalStripEnergyCells.domain, Set.mem_setOf_eq,
      physicalPoint_re, physicalPoint_im]
    have hw := B.width_pos e
    constructor
    · norm_num at hzre ⊢
      linarith
    constructor
    · norm_num at hzre ⊢
      linarith
    constructor
    · exact mul_pos hw hzim.1
    · simpa only [mul_one] using
        (mul_lt_mul_of_pos_left hzim.2 hw)
  have hsurface :
      PolygonalRibbonStrip.componentStripMap B c e he (r, u) =
        PolygonalStripEnergyCells.parameterization B c
          (⟨e, he⟩, .source) (physicalPoint B e z) := by
    apply Subtype.ext
    change
      PolygonalRibbonStrip.stripMap B e (r, u) =
        (PolygonalStripEnergyCells.parameterization B c
          (⟨e, he⟩, .source) (physicalPoint B e z)).1
    unfold PolygonalRibbonStrip.stripMap
    rw [if_pos hzre.2.le]
    rw [PolygonalStripEnergyCells.parameterization_source_val
      B c ⟨e, he⟩ (physicalPoint B e z) hp]
    unfold PolygonalRibbonStrip.sourceMap
    congr 2
    apply Subtype.ext
    apply Prod.ext
    · change
        RibbonPlacement.intervalStart B (e, false) +
            B.width e * z.im =
          RibbonPlacement.intervalStart B (e, false) +
            (physicalPoint B e z).im
      rw [physicalPoint_im]
    · change
        PolygonalRibbonStrip.sourceDepth r =
          -(physicalPoint B e z).re
      rw [sourceDepth_eq r hzre.2, physicalPoint_re]
      dsimp [r]
      ring
  unfold normalizedAmbientMap
    RibbonCollarCompatibility.ambientExtension
  rw [Set.projIcc_of_mem (h := by norm_num)
      (show z.re ∈ Set.Icc (0 : ℝ) 1 from r.property),
    Set.projIcc_of_mem (h := by norm_num)
      (show z.im ∈ Set.Icc (0 : ℝ) 1 from u.property)]
  simp only [DominantRibbonFunctions.stripFunction, dif_pos he,
    physicalPieceMap]
  rw [hsurface]

/-- On the middle open two thirds, the normalized quotient strip is the
physical band parameterization. -/
theorem normalizedAmbientMap_eq_middle
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (z : ℂ)
    (hzre : z.re ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6))
    (hzim : z.im ∈ Set.Ioo (0 : ℝ) 1) :
    normalizedAmbientMap B c q a e z =
      physicalPieceMap B c q a
        (⟨e, he⟩, .middle) (physicalPoint B e z) := by
  let r : unitInterval :=
    ⟨z.re, ⟨(by
        norm_num at hzre ⊢
        linarith : 0 ≤ z.re),
      (hzre.2.trans (by norm_num)).le⟩⟩
  let u : unitInterval :=
    ⟨z.im, ⟨hzim.1.le, hzim.2.le⟩⟩
  have hp :
      physicalPoint B e z ∈
        PolygonalStripEnergyCells.domain B c
          (⟨e, he⟩, .middle) := by
    simp only [PolygonalStripEnergyCells.domain, Set.mem_setOf_eq,
      physicalPoint_re, physicalPoint_im]
    have hw := B.width_pos e
    constructor
    · norm_num at hzre ⊢
      linarith
    constructor
    · norm_num at hzre ⊢
      linarith
    constructor
    · exact mul_pos hw hzim.1
    · simpa only [mul_one] using
        (mul_lt_mul_of_pos_left hzim.2 hw)
  have hsurface :
      PolygonalRibbonStrip.componentStripMap B c e he (r, u) =
        PolygonalStripEnergyCells.parameterization B c
          (⟨e, he⟩, .middle) (physicalPoint B e z) := by
    apply Subtype.ext
    change
      PolygonalRibbonStrip.stripMap B e (r, u) =
        (PolygonalStripEnergyCells.parameterization B c
          (⟨e, he⟩, .middle) (physicalPoint B e z)).1
    unfold PolygonalRibbonStrip.stripMap
    rw [if_neg (not_le.mpr hzre.1),
      if_pos hzre.2.le]
    rw [PolygonalStripEnergyCells.parameterization_middle_val
      B c ⟨e, he⟩ (physicalPoint B e z) hp]
    unfold PolygonalRibbonStrip.middleMap
    congr 2
    apply Subtype.ext
    apply Prod.ext
    · change
        PolygonalRibbonStrip.bandLong r =
          (physicalPoint B e z).re
      rw [bandLong_eq r hzre.1 hzre.2, physicalPoint_re]
      dsimp [r]
      ring
    · change B.width e * z.im = (physicalPoint B e z).im
      rw [physicalPoint_im]
  unfold normalizedAmbientMap
    RibbonCollarCompatibility.ambientExtension
  rw [Set.projIcc_of_mem (h := by norm_num)
      (show z.re ∈ Set.Icc (0 : ℝ) 1 from r.property),
    Set.projIcc_of_mem (h := by norm_num)
      (show z.im ∈ Set.Icc (0 : ℝ) 1 from u.property)]
  simp only [DominantRibbonFunctions.stripFunction, dif_pos he,
    physicalPieceMap]
  rw [hsurface]

/-- On the final open sixth, the normalized quotient strip is exactly the
target physical-cell parameterization. -/
theorem normalizedAmbientMap_eq_target
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge)
    (he : B.rotationSystem.componentOf (G.source e) = c)
    (z : ℂ)
    (hzre : z.re ∈ Set.Ioo (5 / 6 : ℝ) 1)
    (hzim : z.im ∈ Set.Ioo (0 : ℝ) 1) :
    normalizedAmbientMap B c q a e z =
      physicalPieceMap B c q a
        (⟨e, he⟩, .target) (physicalPoint B e z) := by
  let r : unitInterval :=
    ⟨z.re, ⟨(by
        norm_num at hzre ⊢
        linarith : 0 ≤ z.re), hzre.2.le⟩⟩
  let u : unitInterval :=
    ⟨z.im, ⟨hzim.1.le, hzim.2.le⟩⟩
  have hp :
      physicalPoint B e z ∈
        PolygonalStripEnergyCells.domain B c
          (⟨e, he⟩, .target) := by
    simp only [PolygonalStripEnergyCells.domain, Set.mem_setOf_eq,
      physicalPoint_re, physicalPoint_im]
    have hw := B.width_pos e
    constructor
    · norm_num at hzre ⊢
      linarith
    constructor
    · norm_num at hzre ⊢
      linarith
    constructor
    · exact mul_pos hw hzim.1
    · simpa only [mul_one] using
        (mul_lt_mul_of_pos_left hzim.2 hw)
  have hsurface :
      PolygonalRibbonStrip.componentStripMap B c e he (r, u) =
        PolygonalStripEnergyCells.parameterization B c
          (⟨e, he⟩, .target) (physicalPoint B e z) := by
    apply Subtype.ext
    change
      PolygonalRibbonStrip.stripMap B e (r, u) =
        (PolygonalStripEnergyCells.parameterization B c
          (⟨e, he⟩, .target) (physicalPoint B e z)).1
    unfold PolygonalRibbonStrip.stripMap
    rw [if_neg (by
          norm_num at hzre ⊢
          linarith : ¬z.re ≤ 1 / 6),
      if_neg (not_le.mpr hzre.1)]
    rw [PolygonalStripEnergyCells.parameterization_target_val
      B c ⟨e, he⟩ (physicalPoint B e z) hp]
    unfold PolygonalRibbonStrip.targetMap
    congr 2
    apply Subtype.ext
    apply Prod.ext
    · change
        RibbonPlacement.intervalStart B (e, true) +
            B.width e * (1 - z.im) =
          RibbonPlacement.intervalStart B (e, true) +
            (B.width e - (physicalPoint B e z).im)
      rw [physicalPoint_im]
      ring
    · change
        PolygonalRibbonStrip.targetDepth r =
          (physicalPoint B e z).re - 1
      rw [targetDepth_eq r hzre.1, physicalPoint_re]
      dsimp [r]
      ring
  unfold normalizedAmbientMap
    RibbonCollarCompatibility.ambientExtension
  rw [Set.projIcc_of_mem (h := by norm_num)
      (show z.re ∈ Set.Icc (0 : ℝ) 1 from r.property),
    Set.projIcc_of_mem (h := by norm_num)
      (show z.im ∈ Set.Icc (0 : ℝ) 1 from u.property)]
  simp only [DominantRibbonFunctions.stripFunction, dif_pos he,
    physicalPieceMap]
  rw [hsurface]

/-- On every strict physical piece, the surface-valued presentation is
exactly the centered finite complex representation. -/
theorem physicalPieceMap_eq_centeredAffineMap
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
    (a : StandardSphere.Sphere3)
    (i : PolygonalStripEnergyCells.StripCell B c) :
    Set.EqOn (physicalPieceMap B c q a i)
      (PlanarCenteredEnergy.centeredAffineMap a
        (PolygonalFiniteRepresentations.stripRepresentation B c q i))
      (PolygonalStripEnergyCells.domain B c i) := by
  intro z hz
  have hcomm :=
    PolygonalFiniteRepresentations.strip_comm
      B c P hPsquare hPband q hq i z hz
  unfold physicalPieceMap
    DominantRibbonFunctions.centeredMap
    CenteredLowPole.sphereMap
    CenteredLowPole.sphereVector
    PlanarCenteredEnergy.centeredAffineMap
  rw [hcomm]

private theorem hasDerivAt_normalized_of_piece
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ConnectedSpace (ComponentSurface B c)]
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1)
    (e : G.Edge)
    (i : PolygonalStripEnergyCells.StripCell B c)
    (U : Set ℂ) (hU : IsOpen U)
    (hmap :
      Set.MapsTo (physicalPoint B e) U
        (PolygonalStripEnergyCells.domain B c i))
    (hEq :
      Set.EqOn (normalizedAmbientMap B c q a e)
        (fun z => physicalPieceMap B c q a i
          (physicalPoint B e z)) U)
    (T : ℂ → ℂ)
    (hT : DifferentiableOn ℂ T
      (PolygonalStripEnergyCells.domain B c i))
    (hphysical :
      Set.EqOn (physicalPieceMap B c q a i)
        (PlanarCenteredEnergy.centeredAffineMap a T)
        (PolygonalStripEnergyCells.domain B c i))
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt
      (fun x : ℝ =>
        normalizedAmbientMap B c q a e ⟨x, z.im⟩)
      ((3 / 2 : ℝ) •
        PlanarPullbackEnergy.Dx
          (physicalPieceMap B c q a i)
          (physicalPoint B e z))
      z.re := by
  let w := physicalPoint B e z
  have hw : w ∈ PolygonalStripEnergyCells.domain B c i :=
    hmap hz
  have hfd :=
    PlanarPullbackEnergy.hasFDerivAt_of_eqOn
      (PolygonalStripEnergyCells.isOpen_domain B c i)
      hT ha hphysical hw
  have hline :
      HasDerivAt
        (fun x : ℝ =>
          physicalPieceMap B c q a i ⟨x, w.im⟩)
        (PlanarPullbackEnergy.Dx
          (physicalPieceMap B c q a i) w)
        w.re := by
    have h := PlanarPullbackEnergy.hasDerivAt_re hfd
    unfold PlanarPullbackEnergy.Dx
    rw [hfd.fderiv]
    exact h
  have haff :
      HasDerivAt
        (fun x : ℝ => (-1 / 4 : ℝ) + (3 / 2) * x)
        (3 / 2) z.re := by
    simpa using
      ((hasDerivAt_id z.re).const_mul (3 / 2 : ℝ)
        |>.const_add (-1 / 4 : ℝ))
  have hcomp := hline.scomp_of_eq z.re haff (by rfl)
  have hpiece :
      HasDerivAt
        (fun x : ℝ =>
          physicalPieceMap B c q a i
            (physicalPoint B e ⟨x, z.im⟩))
        ((3 / 2 : ℝ) •
          PlanarPullbackEnergy.Dx
            (physicalPieceMap B c q a i) w)
        z.re := by
    exact hcomp
  have hopenLine :
      IsOpen {x : ℝ | (⟨x, z.im⟩ : ℂ) ∈ U} :=
    hU.preimage (by
      have hc :
          Continuous
            (fun x : ℝ =>
              (x : ℂ) + (z.im : ℂ) * Complex.I) := by
        fun_prop
      convert hc using 1
      funext x
      apply Complex.ext <;> simp)
  have hzLine :
      z.re ∈ {x : ℝ | (⟨x, z.im⟩ : ℂ) ∈ U} := by
    simpa only [Set.mem_setOf_eq] using hz
  have hevent :
      (fun x : ℝ =>
        normalizedAmbientMap B c q a e ⟨x, z.im⟩) =ᶠ[𝓝 z.re]
      (fun x : ℝ =>
        physicalPieceMap B c q a i
          (physicalPoint B e ⟨x, z.im⟩)) := by
    filter_upwards [hopenLine.mem_nhds hzLine] with x hx
    exact hEq hx
  simpa only [w] using hpiece.congr_of_eventuallyEq hevent

/-- The continuous function field supplied to every normalized rectangle. -/
noncomputable def globalF
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge) (p : ℝ × ℝ) : StandardSphere.Sphere3 :=
  normalizedAmbientMap B c q a e ⟨p.1, p.2⟩

/-- Long-coordinate derivative on the three strict normalized pieces,
totalized by zero on the outer boundary, the two seams, and all other
rotation-system components. -/
noncomputable def globalV
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge) (p : ℝ × ℝ) : StandardSphere.Sphere3 := by
  classical
  exact
    if he : B.rotationSystem.componentOf (G.source e) = c then
      if hu : p.2 ∈ Set.Ioo (0 : ℝ) 1 then
        if hs : p.1 ∈ Set.Ioo (0 : ℝ) (1 / 6) then
          (3 / 2 : ℝ) •
            PlanarPullbackEnergy.Dx
              (physicalPieceMap B c q a
                (⟨e, he⟩, .source))
              (physicalPoint B e ⟨p.1, p.2⟩)
        else if hm :
            p.1 ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6) then
          (3 / 2 : ℝ) •
            PlanarPullbackEnergy.Dx
              (physicalPieceMap B c q a
                (⟨e, he⟩, .middle))
              (physicalPoint B e ⟨p.1, p.2⟩)
        else if ht : p.1 ∈ Set.Ioo (5 / 6 : ℝ) 1 then
          (3 / 2 : ℝ) •
            PlanarPullbackEnergy.Dx
              (physicalPieceMap B c q a
                (⟨e, he⟩, .target))
              (physicalPoint B e ⟨p.1, p.2⟩)
        else 0
      else 0
    else 0

theorem measurable_globalV
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (e : G.Edge) :
    Measurable (globalV B c q a e) := by
  classical
  have hmk :
      Measurable (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
    exact
      Complex.measurableEquivRealProd.symm.measurable.comp
        (measurable_fst.prodMk measurable_snd)
  have haff :
      Measurable
        (fun p : ℝ × ℝ =>
          physicalPoint B e ⟨p.1, p.2⟩) := by
    exact
      (PhysicalRectangleMeasure.measurePreserving_affine
        (-1 / 4) (3 / 2) (B.width e)
        (by norm_num) (B.width_pos e)).measurable.comp hmk
  by_cases he : B.rotationSystem.componentOf (G.source e) = c
  · have hsource :
        Measurable
          (fun p : ℝ × ℝ =>
            (3 / 2 : ℝ) •
              PlanarPullbackEnergy.Dx
                (physicalPieceMap B c q a
                  (⟨e, he⟩, .source))
                (physicalPoint B e ⟨p.1, p.2⟩)) := by
      exact
        (continuous_const_smul (3 / 2 : ℝ)).measurable.comp
          ((PlanarPullbackEnergy.measurable_Dx
            (physicalPieceMap B c q a
              (⟨e, he⟩, .source))).comp haff)
    have hmiddle :
        Measurable
          (fun p : ℝ × ℝ =>
            (3 / 2 : ℝ) •
              PlanarPullbackEnergy.Dx
                (physicalPieceMap B c q a
                  (⟨e, he⟩, .middle))
                (physicalPoint B e ⟨p.1, p.2⟩)) := by
      exact
        (continuous_const_smul (3 / 2 : ℝ)).measurable.comp
          ((PlanarPullbackEnergy.measurable_Dx
            (physicalPieceMap B c q a
              (⟨e, he⟩, .middle))).comp haff)
    have htarget :
        Measurable
          (fun p : ℝ × ℝ =>
            (3 / 2 : ℝ) •
              PlanarPullbackEnergy.Dx
                (physicalPieceMap B c q a
                  (⟨e, he⟩, .target))
                (physicalPoint B e ⟨p.1, p.2⟩)) := by
      exact
        (continuous_const_smul (3 / 2 : ℝ)).measurable.comp
          ((PlanarPullbackEnergy.measurable_Dx
            (physicalPieceMap B c q a
              (⟨e, he⟩, .target))).comp haff)
    have huSet :
        MeasurableSet
          {p : ℝ × ℝ | p.2 ∈ Set.Ioo (0 : ℝ) 1} :=
      measurableSet_Ioo.preimage measurable_snd
    have hsSet :
        MeasurableSet
          {p : ℝ × ℝ | p.1 ∈ Set.Ioo (0 : ℝ) (1 / 6)} :=
      measurableSet_Ioo.preimage measurable_fst
    have hmSet :
        MeasurableSet
          {p : ℝ × ℝ |
            p.1 ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6)} :=
      measurableSet_Ioo.preimage measurable_fst
    have htSet :
        MeasurableSet
          {p : ℝ × ℝ | p.1 ∈ Set.Ioo (5 / 6 : ℝ) 1} :=
      measurableSet_Ioo.preimage measurable_fst
    unfold globalV
    simp only [dif_pos he]
    exact
      Measurable.ite huSet
        (Measurable.ite hsSet hsource
          (Measurable.ite hmSet hmiddle
            (Measurable.ite htSet htarget measurable_const)))
        measurable_const
  · unfold globalV
    simp only [dif_neg he]
    exact measurable_const

theorem globalF_continuousOn
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    [ChartedSpace ℂ (ComponentSurface B c)]
    [IsManifold 𝓘(ℂ) ω (ComponentSurface B c)]
    (q : MeromorphicFunction (ComponentSurface B c))
    (a : StandardSphere.Sphere3)
    (ha : normSq a < 1)
    (e : G.Edge) :
    ContinuousOn (globalF B c q a e)
      InteriorCellAssembly.closedSquare := by
  exact
    ((continuous_normalizedAmbientMap B c q a ha e).comp
      (by
        have hc :
            Continuous
              (fun p : ℝ × ℝ =>
                (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
          fun_prop
        convert hc using 1
        funext p
        apply Complex.ext <;> simp)).continuousOn

/-- Away from the two seam parameters, `globalV` is the actual
long-coordinate derivative of the continuous normalized strip. -/
theorem hasDerivAt_globalF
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
    (e : G.Edge) (r u : ℝ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hr₁ : r ≠ 1 / 6) (hr₅ : r ≠ 5 / 6) :
    HasDerivAt (fun x => globalF B c q a e (x, u))
      (globalV B c q a e (r, u)) r := by
  classical
  by_cases he : B.rotationSystem.componentOf (G.source e) = c
  · have hT :=
      PolygonalFiniteRepresentations.stripRepresentation_differentiableOn
        B c hsquareChart hbandChart P hPsquare hPband q hq
    have hphysical :=
      physicalPieceMap_eq_centeredAffineMap
        B c P hPsquare hPband q hq a
    by_cases hs : r < 1 / 6
    · let U : Set ℂ :=
        {z | z.re ∈ Set.Ioo (0 : ℝ) (1 / 6) ∧
          z.im ∈ Set.Ioo (0 : ℝ) 1}
      have hU : IsOpen U := by
        exact
          ((isOpen_lt continuous_const Complex.continuous_re).inter
            (isOpen_lt Complex.continuous_re continuous_const)).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const))
      have hz : (⟨r, u⟩ : ℂ) ∈ U :=
        ⟨⟨hr.1, hs⟩, hu⟩
      have hsMem : r ∈ Set.Ioo (0 : ℝ) (1 / 6) :=
        ⟨hr.1, hs⟩
      have hderiv :=
        hasDerivAt_normalized_of_piece B c q a ha e
          (⟨e, he⟩, .source) U hU
          (fun z hz =>
            physicalPoint_mem_source B c e he hz.1 hz.2)
          (fun z hz =>
            normalizedAmbientMap_eq_source
              B c q a e he z hz.1 hz.2)
          (PolygonalFiniteRepresentations.stripRepresentation
            B c q (⟨e, he⟩, .source))
          (hT (⟨e, he⟩, .source))
          (hphysical (⟨e, he⟩, .source)) hz
      simpa only [globalF, globalV, Prod.fst, Prod.snd,
        dif_pos he, dif_pos hu, dif_pos hsMem] using hderiv
    · have hrs : 1 / 6 < r := lt_of_le_of_ne
        (not_lt.mp hs) (Ne.symm hr₁)
      by_cases hm : r < 5 / 6
      · let U : Set ℂ :=
          {z | z.re ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6) ∧
            z.im ∈ Set.Ioo (0 : ℝ) 1}
        have hU : IsOpen U := by
          exact
            ((isOpen_lt continuous_const Complex.continuous_re).inter
              (isOpen_lt Complex.continuous_re continuous_const)).inter
            ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const))
        have hz : (⟨r, u⟩ : ℂ) ∈ U :=
          ⟨⟨hrs, hm⟩, hu⟩
        have hsNot :
            ¬r ∈ Set.Ioo (0 : ℝ) (1 / 6) := by
          intro h
          exact hs h.2
        have hmMem :
            r ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6) :=
          ⟨hrs, hm⟩
        have hderiv :=
          hasDerivAt_normalized_of_piece B c q a ha e
            (⟨e, he⟩, .middle) U hU
            (fun z hz =>
              physicalPoint_mem_middle B c e he hz.1 hz.2)
            (fun z hz =>
              normalizedAmbientMap_eq_middle
                B c q a e he z hz.1 hz.2)
            (PolygonalFiniteRepresentations.stripRepresentation
              B c q (⟨e, he⟩, .middle))
            (hT (⟨e, he⟩, .middle))
            (hphysical (⟨e, he⟩, .middle)) hz
        simpa only [globalF, globalV, Prod.fst, Prod.snd,
          dif_pos he, dif_pos hu, dif_neg hsNot,
          dif_pos hmMem] using hderiv
      · have hrm : 5 / 6 < r := lt_of_le_of_ne
          (not_lt.mp hm) (Ne.symm hr₅)
        let U : Set ℂ :=
          {z | z.re ∈ Set.Ioo (5 / 6 : ℝ) 1 ∧
            z.im ∈ Set.Ioo (0 : ℝ) 1}
        have hU : IsOpen U := by
          exact
            ((isOpen_lt continuous_const Complex.continuous_re).inter
              (isOpen_lt Complex.continuous_re continuous_const)).inter
            ((isOpen_lt continuous_const Complex.continuous_im).inter
              (isOpen_lt Complex.continuous_im continuous_const))
        have hz : (⟨r, u⟩ : ℂ) ∈ U :=
          ⟨⟨hrm, hr.2⟩, hu⟩
        have hsNot :
            ¬r ∈ Set.Ioo (0 : ℝ) (1 / 6) := by
          intro h
          exact hs h.2
        have hmNot :
            ¬r ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6) := by
          intro h
          exact hm h.2
        have htMem : r ∈ Set.Ioo (5 / 6 : ℝ) 1 :=
          ⟨hrm, hr.2⟩
        have hderiv :=
          hasDerivAt_normalized_of_piece B c q a ha e
            (⟨e, he⟩, .target) U hU
            (fun z hz =>
              physicalPoint_mem_target B c e he hz.1 hz.2)
            (fun z hz =>
              normalizedAmbientMap_eq_target
                B c q a e he z hz.1 hz.2)
            (PolygonalFiniteRepresentations.stripRepresentation
              B c q (⟨e, he⟩, .target))
            (hT (⟨e, he⟩, .target))
            (hphysical (⟨e, he⟩, .target)) hz
        simpa only [globalF, globalV, Prod.fst, Prod.snd,
          dif_pos he, dif_pos hu, dif_neg hsNot,
          dif_neg hmNot, dif_pos htMem] using hderiv
  · have hconst :
        (fun x => globalF B c q a e (x, u)) =
          fun _ => DominantRibbonFunctions.outsideValue a := by
      funext x
      unfold globalF normalizedAmbientMap
        RibbonCollarCompatibility.ambientExtension
      simp only [DominantRibbonFunctions.stripFunction, dif_neg he]
    rw [hconst]
    simpa only [globalV, dif_neg he] using
      (hasDerivAt_const r (DominantRibbonFunctions.outsideValue a))

end PolygonalStripPullbacks
end SdpBounds
