import SdpBounds.Proofs.PolygonalEndpointChartInjectivity
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Separation.Regular

/-!
# Genuine complex charts at polygonal endpoints

The endpoint coordinate is restricted to an open neighborhood whose closure
lies in the coordinate domain.  A uniform sector radius puts a full complex
disk in the image of that smaller neighborhood.  On the compact closure the
continuous injective coordinate is an embedding, so its restriction over
the disk is an open embedding and hence an `OpenPartialHomeomorph`.
-/

namespace SdpBounds
namespace PolygonalEndpointChart

open scoped Topology

open PolygonalEndpointAngularSelection
open PolygonalEndpointChartInjectivity
open PolygonalEndpointChartSurjectivity
open PolygonalEndpointCombinatorics
open PolygonalEndpointConeTransition
open PolygonalEndpointDevelopment
open PolygonalEndpointGeometry
open PolygonalEndpointLink
open PolygonalEndpointOrientedCycle
open PolygonalEndpointPolar
open PolygonalEndpointQuotientCoordinate
open PolygonalEndpointRawCoordinate
open PolygonalEndpointSectorSupport
open PolygonalEndpointSectorTriangles
open PolygonalEndpointSideNeighborhood
open PolygonalRawCellEmbedding
open PolygonalSurfaceQuotient
open Set
open Topology

variable {G : Multigraph}

/-- A smaller open endpoint neighborhood with closure contained in the
domain on which the descended coordinate is continuous. -/
noncomputable def endpointCore
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Set (PolygonalSurface B) :=
  Classical.choose
    (isCompact_singleton.exists_isOpen_closure_subset
      (show endpointChartDomain B u ∈
          𝓝ˢ ({vertexPoint B u} : Set (PolygonalSurface B)) by
        simpa only [nhdsSet_singleton] using
          (isOpen_endpointChartDomain B u).mem_nhds
            (vertex_mem_endpointChartDomain B u)))

theorem isOpen_endpointCore
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    IsOpen (endpointCore B u) :=
  (Classical.choose_spec
    (isCompact_singleton.exists_isOpen_closure_subset
      (show endpointChartDomain B u ∈
          𝓝ˢ ({vertexPoint B u} : Set (PolygonalSurface B)) by
        simpa only [nhdsSet_singleton] using
          (isOpen_endpointChartDomain B u).mem_nhds
            (vertex_mem_endpointChartDomain B u)))).1

theorem vertex_mem_endpointCore
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    vertexPoint B u ∈ endpointCore B u :=
  (Classical.choose_spec
    (isCompact_singleton.exists_isOpen_closure_subset
      (show endpointChartDomain B u ∈
          𝓝ˢ ({vertexPoint B u} : Set (PolygonalSurface B)) by
        simpa only [nhdsSet_singleton] using
          (isOpen_endpointChartDomain B u).mem_nhds
            (vertex_mem_endpointChartDomain B u)))).2.1
    (mem_singleton _)

theorem closure_endpointCore_subset_domain
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    closure (endpointCore B u) ⊆ endpointChartDomain B u :=
  (Classical.choose_spec
    (isCompact_singleton.exists_isOpen_closure_subset
      (show endpointChartDomain B u ∈
          𝓝ˢ ({vertexPoint B u} : Set (PolygonalSurface B)) by
        simpa only [nhdsSet_singleton] using
          (isOpen_endpointChartDomain B u).mem_nhds
            (vertex_mem_endpointChartDomain B u)))).2.2

theorem endpointCore_subset_domain
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    endpointCore B u ⊆ endpointChartDomain B u :=
  fun _ hx =>
    closure_endpointCore_subset_domain B u
      (subset_closure hx)

noncomputable def coreSectorDomainRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  Classical.choose
    (exists_coordBall_subset B
      (developedSector B u i).1
      (quotientMap B ⁻¹' endpointCore B u)
      ((isOpen_endpointCore B u).preimage
        continuous_quotient_mk')
      (by
        change quotientMap B (developedSector B u i).1 ∈
          endpointCore B u
        rw [(developedSector B u i).property.2]
        exact vertex_mem_endpointCore B u))

theorem coreSectorDomainRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < coreSectorDomainRadius B u i :=
  (Classical.choose_spec
    (exists_coordBall_subset B
      (developedSector B u i).1
      (quotientMap B ⁻¹' endpointCore B u)
      ((isOpen_endpointCore B u).preimage
        continuous_quotient_mk')
      (by
        change quotientMap B (developedSector B u i).1 ∈
          endpointCore B u
        rw [(developedSector B u i).property.2]
        exact vertex_mem_endpointCore B u))).1

theorem quotient_mem_core_of_coord_dist
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u)))
    (x : RawCell B)
    (hcell :
      rawCellIndex B x =
        rawCellIndex B (developedSector B u i).1)
    (hdist :
      dist (rawCoord B x)
          (rawCoord B (developedSector B u i).1) <
        coreSectorDomainRadius B u i) :
    quotientMap B x ∈ endpointCore B u :=
  (Classical.choose_spec
    (exists_coordBall_subset B
      (developedSector B u i).1
      (quotientMap B ⁻¹' endpointCore B u)
      ((isOpen_endpointCore B u).preimage
        continuous_quotient_mk')
      (by
        change quotientMap B (developedSector B u i).1 ∈
          endpointCore B u
        rw [(developedSector B u i).property.2]
        exact vertex_mem_endpointCore B u))).2
    x hcell hdist

noncomputable def coreSectorRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) : ℝ :=
  min (sectorSafeRadius B u i)
    (coreSectorDomainRadius B u i)

theorem coreSectorRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    0 < coreSectorRadius B u i :=
  lt_min (sectorSafeRadius_pos B u i)
    (coreSectorDomainRadius_pos B u i)

noncomputable def coreRawRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (coreSectorRadius B u)

theorem coreRawRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    0 < coreRawRadius B u := by
  unfold coreRawRadius
  exact Finset.inf'_mem
    (Set.Ioi (0 : ℝ))
    (by
      intro x hx y hy
      change 0 < x at hx
      change 0 < y at hy
      change 0 < min x y
      exact lt_min hx hy)
    Finset.univ Finset.univ_nonempty
    (coreSectorRadius B u)
    (fun i _ => coreSectorRadius_pos B u i)

theorem coreRawRadius_le_sector
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : Fin (Fintype.card (Sector B u))) :
    coreRawRadius B u ≤ coreSectorRadius B u i :=
  Finset.inf'_le _ (Finset.mem_univ i)

noncomputable def corePoweredRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B) : ℝ :=
  coreRawRadius B u ^ directedConeExponent B u

theorem corePoweredRadius_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    0 < corePoweredRadius B u :=
  Real.rpow_pos_of_pos (coreRawRadius_pos B u) _

theorem unpoweredRadius_lt_coreRawRadius
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (w : ℂ) (hw : ‖w‖ < corePoweredRadius B u) :
    unpoweredRadius (directedConeExponent B u) w <
      coreRawRadius B u := by
  let κ := directedConeExponent B u
  let r := unpoweredRadius κ w
  let ρ := coreRawRadius B u
  have hκ : 0 < κ := directedConeExponent_pos B u
  have hρ : 0 < ρ := coreRawRadius_pos B u
  have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg w) _
  have hrpow : r ^ κ = ‖w‖ :=
    unpoweredRadius_rpow (ne_of_gt hκ) w
  by_contra hnot
  have hρr : ρ ≤ r := le_of_not_gt hnot
  have hpowers : ρ ^ κ ≤ r ^ κ :=
    Real.rpow_le_rpow hρ.le hρr hκ.le
  dsimp only [corePoweredRadius] at hw
  dsimp only [ρ, r, κ] at hpowers hrpow
  rw [hrpow] at hpowers
  exact (not_le_of_gt hw) hpowers

set_option maxHeartbeats 1000000 in
/-- Every point of the core powered disk is attained inside the smaller
open endpoint neighborhood. -/
theorem endpointCoord_surjective_on_core_ball
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (w : ℂ)
    (hw : w ∈ Metric.ball (0 : ℂ)
      (corePoweredRadius B u)) :
    ∃ z : endpointCore B u,
      endpointCoord B u z.1 = w := by
  by_cases hw0 : w = 0
  · subst w
    exact
      ⟨⟨vertexPoint B u, vertex_mem_endpointCore B u⟩,
        endpointCoord_vertexPoint B u⟩
  · have hwNorm :
        ‖w‖ < corePoweredRadius B u := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    let κ := directedConeExponent B u
    let α := directedConeAngle B u
    let A : Set.Ico (0 : ℝ) α :=
      unpoweredAngle κ α w
        (directedConeExponent_pos B u)
        (directedConeExponent_mul_angle B u)
    let i := angularSector B u A
    let φ :
        Set.Ico (0 : ℝ)
          (developedDirectedAngle B u i) :=
      localAngle B u A
    let r := unpoweredRadius κ w
    have hr : 0 < r :=
      unpoweredRadius_pos w hw0
    have hrUniform :
        r < coreRawRadius B u :=
      unpoweredRadius_lt_coreRawRadius B u w hwNorm
    have hrChart :
        r < coreSectorRadius B u i :=
      hrUniform.trans_le (coreRawRadius_le_sector B u i)
    have hrSafe :
        r < sectorSafeRadius B u i :=
      hrChart.trans_le (min_le_left _ _)
    obtain ⟨x, hxPiece, hxAngular⟩ :=
      exists_raw_of_polar B u i r hr φ hrSafe
    have hxCell :
        rawCellIndex B x =
          rawCellIndex B (developedSector B u i).1 :=
      hxPiece.1.1.2
    have hxDist :
        dist (rawCoord B x)
            (rawCoord B (developedSector B u i).1) = r := by
      rw [developedSector_rawPoint B u i]
      rw [← norm_rayAngularCoord B
        (developedOrientedRay B
          (actualRegularity B) u i).1.2.1 x,
        hxAngular]
      rw [mul_comm (φ : ℂ) Complex.I]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have hxCore :
        quotientMap B x ∈ endpointCore B u := by
      apply quotient_mem_core_of_coord_dist B u i x hxCell
      rw [hxDist]
      exact hrChart.trans_le (min_le_right _ _)
    have hxDomain :
        quotientMap B x ∈ endpointChartDomain B u :=
      endpointCore_subset_domain B u hxCore
    refine ⟨⟨quotientMap B x, hxCore⟩, ?_⟩
    rw [endpointCoord_quotientMap_of_mem B u x hxDomain]
    have hraw :
        rawEndpointCoord B u
            ⟨x,
              endpointChartDomain_preimage_subset B u hxDomain⟩ =
          developedConeCoord B u i x := by
      rw [rawEndpointCoord_eq_on_piece B
        (developedSector B u i)
        ⟨x,
          endpointChartDomain_preimage_subset B u hxDomain⟩
        hxPiece]
      congr 2
      unfold sectorIndex developedSector
      exact
        (developedSectorEquiv B
          (actualRegularity B) u).symm_apply_apply i
    rw [hraw]
    rw [developedConeCoord_eq_selectedPolar
      B u A r hr.le x hxAngular]
    exact conePolarValue_unpowered w hw0
      (directedConeExponent_pos B u)
      (directedConeExponent_mul_angle B u)

/-- Open source of the final endpoint chart. -/
noncomputable def endpointChartSource
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Set (PolygonalSurface B) :=
  endpointCore B u ∩
    endpointCoord B u ⁻¹'
      Metric.ball (0 : ℂ) (corePoweredRadius B u)

theorem isOpen_endpointChartSource
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    IsOpen (endpointChartSource B u) := by
  let f : endpointCore B u → ℂ :=
    fun z => endpointCoord B u z.1
  have hf : Continuous f := by
    let incl : endpointCore B u →
        endpointChartDomain B u :=
      fun z => ⟨z.1, endpointCore_subset_domain B u z.2⟩
    exact (continuous_endpointCoord_restrict B u).comp
      (by
        show Continuous incl
        apply Continuous.subtype_mk
        exact continuous_subtype_val)
  have hopen :
      IsOpen
        (f ⁻¹' Metric.ball (0 : ℂ)
          (corePoweredRadius B u)) :=
    Metric.isOpen_ball.preimage hf
  have himage :
      IsOpen
        (Subtype.val ''
          (f ⁻¹' Metric.ball (0 : ℂ)
            (corePoweredRadius B u))) :=
    (isOpen_endpointCore B u).isOpenMap_subtype_val _ hopen
  have heq :
      Subtype.val ''
          (f ⁻¹' Metric.ball (0 : ℂ)
            (corePoweredRadius B u)) =
        endpointChartSource B u := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.property, hw⟩
    · rintro ⟨hzcore, hzball⟩
      exact ⟨⟨z, hzcore⟩, hzball, rfl⟩
  rw [← heq]
  exact himage

theorem vertex_mem_endpointChartSource
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    vertexPoint B u ∈ endpointChartSource B u := by
  refine ⟨vertex_mem_endpointCore B u, ?_⟩
  change endpointCoord B u (vertexPoint B u) ∈
    Metric.ball (0 : ℂ) (corePoweredRadius B u)
  rw [endpointCoord_vertexPoint]
  simpa [Metric.mem_ball] using corePoweredRadius_pos B u

noncomputable instance endpointChartSourceNonempty
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Nonempty (endpointChartSource B u) :=
  ⟨⟨vertexPoint B u, vertex_mem_endpointChartSource B u⟩⟩

/-- Compact closure on which the coordinate becomes a closed embedding. -/
abbrev EndpointCoreClosure
    (B : RibbonBlueprint G) (u : EndpointVertex B) :=
  closure (endpointCore B u)

noncomputable instance endpointCoreClosureCompactSpace
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    CompactSpace (EndpointCoreClosure B u) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

noncomputable def closureCoord
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    EndpointCoreClosure B u → ℂ :=
  fun z => endpointCoord B u z.1

theorem continuous_closureCoord
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Continuous (closureCoord B u) := by
  let incl : EndpointCoreClosure B u →
      endpointChartDomain B u :=
    fun z =>
      ⟨z.1, closure_endpointCore_subset_domain B u z.2⟩
  exact (continuous_endpointCoord_restrict B u).comp
    (by
      show Continuous incl
      apply Continuous.subtype_mk
      exact continuous_subtype_val)

theorem closureCoord_injective
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Function.Injective (closureCoord B u) := by
  intro x y hxy
  let X : endpointChartDomain B u :=
    ⟨x.1, closure_endpointCore_subset_domain B u x.2⟩
  let Y : endpointChartDomain B u :=
    ⟨y.1, closure_endpointCore_subset_domain B u y.2⟩
  have hXY : X = Y :=
    endpointCoord_injective B u hxy
  have hval : x.1 = y.1 :=
    congrArg (fun z : endpointChartDomain B u => z.1) hXY
  exact Subtype.ext hval

theorem closureCoord_isEmbedding
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    IsEmbedding (closureCoord B u) :=
  (continuous_closureCoord B u).isClosedEmbedding
    (closureCoord_injective B u) |>.toIsEmbedding

noncomputable def sourceToClosure
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    endpointChartSource B u → EndpointCoreClosure B u :=
  fun z => ⟨z.1, subset_closure z.2.1⟩

theorem sourceToClosure_isEmbedding
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    IsEmbedding (sourceToClosure B u) := by
  apply (IsEmbedding.subtypeVal.of_comp_iff).mp
  exact (IsEmbedding.subtypeVal :
    IsEmbedding (fun z : endpointChartSource B u => z.1))

noncomputable def sourceCoord
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    endpointChartSource B u → ℂ :=
  fun z => endpointCoord B u z.1

theorem sourceCoord_isEmbedding
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    IsEmbedding (sourceCoord B u) := by
  change IsEmbedding
    (closureCoord B u ∘ sourceToClosure B u)
  exact (closureCoord_isEmbedding B u).comp
    (sourceToClosure_isEmbedding B u)

theorem range_sourceCoord
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Set.range (sourceCoord B u) =
      Metric.ball (0 : ℂ) (corePoweredRadius B u) := by
  apply Set.Subset.antisymm
  · rintro w ⟨z, rfl⟩
    exact z.2.2
  · intro w hw
    obtain ⟨z, hz⟩ :=
      endpointCoord_surjective_on_core_ball B u w hw
    refine ⟨⟨z.1, z.2, ?_⟩, hz⟩
    change endpointCoord B u z.1 ∈
      Metric.ball (0 : ℂ) (corePoweredRadius B u)
    rw [hz]
    exact hw

theorem sourceCoord_isOpenEmbedding
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    IsOpenEmbedding (sourceCoord B u) :=
  ⟨sourceCoord_isEmbedding B u,
    by
      rw [range_sourceCoord B u]
      exact Metric.isOpen_ball⟩

/-- The genuine open partial homeomorphism at a quotient endpoint. -/
noncomputable def endpointChart
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    OpenPartialHomeomorph (PolygonalSurface B) ℂ :=
  ((isOpen_endpointChartSource B u).isOpenEmbedding_subtypeVal
      |>.toOpenPartialHomeomorph
        (fun z : endpointChartSource B u => z.1)).symm.trans
    ((sourceCoord_isOpenEmbedding B u).toOpenPartialHomeomorph
      (sourceCoord B u))

@[simp] theorem endpointChart_source
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    (endpointChart B u).source = endpointChartSource B u := by
  ext z
  simp [endpointChart]

@[simp] theorem endpointChart_target
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    (endpointChart B u).target =
      Metric.ball (0 : ℂ) (corePoweredRadius B u) := by
  rw [endpointChart]
  simp [OpenPartialHomeomorph.trans_target,
    range_sourceCoord]

theorem endpointChart_apply_of_mem
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    {z : PolygonalSurface B}
    (hz : z ∈ endpointChartSource B u) :
    endpointChart B u z = endpointCoord B u z := by
  let e :=
    (isOpen_endpointChartSource B u).isOpenEmbedding_subtypeVal
      |>.toOpenPartialHomeomorph
        (fun z : endpointChartSource B u => z.1)
  let Z : endpointChartSource B u := ⟨z, hz⟩
  have hinv : e.symm z = Z := by
    have hleft := e.left_inv (x := Z) (by
      dsimp only [e]
      simp)
    exact hleft
  change sourceCoord B u (e.symm z) =
    endpointCoord B u z
  rw [hinv]
  rfl

theorem vertex_mem_endpointChart
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    vertexPoint B u ∈ (endpointChart B u).source := by
  rw [endpointChart_source]
  exact vertex_mem_endpointChartSource B u

end PolygonalEndpointChart
end SdpBounds
