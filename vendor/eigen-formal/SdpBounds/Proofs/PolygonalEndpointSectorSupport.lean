import SdpBounds.Proofs.PolygonalEndpointConeTransition
import SdpBounds.Proofs.PolygonalPlanarCoordinates

/-!
# Supporting half-planes of endpoint sectors

Each raw polygonal cell is convex.  Consequently the whole cell lies on
the inward side of either boundary ray at one of its endpoint sectors.
This file records that fact in the normalized complex coordinates used by
the cone construction.
-/

namespace SdpBounds
namespace PolygonalEndpointSectorSupport

open PolygonalEndpointCombinatorics
open PolygonalEndpointConeTransition
open PolygonalEndpointGeometry
open PolygonalEndpointOrientation
open PolygonalGlueClosed
open PolygonalPlanarCoordinates
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- The label of a raw polygonal cell, forgetting only the point inside
that cell. -/
abbrev RawCellIndex (B : RibbonBlueprint G) :=
  G.Vertex ⊕
    (G.Edge ⊕
      ((Σ f : B.rotationSystem.Face,
          RibbonCellComplex.FaceDart B.rotationSystem f) ⊕
        RibbonCellComplex.IsolatedVertex G))

/-- Cell label of a point in the finite raw disjoint union. -/
def rawCellIndex
    (B : RibbonBlueprint G) : PolygonalSurfaceQuotient.RawCell B →
      RawCellIndex B
  | Sum.inl ⟨v, _⟩ => Sum.inl v
  | Sum.inr (Sum.inl ⟨e, _⟩) => Sum.inr (Sum.inl e)
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, _⟩)) =>
      Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))
  | Sum.inr (Sum.inr (Sum.inr ⟨v, _⟩)) =>
      Sum.inr (Sum.inr (Sum.inr v))

/-- The clopen component of the raw disjoint union containing a point. -/
def sameRawCell
    (B : RibbonBlueprint G)
    (x : PolygonalSurfaceQuotient.RawCell B) :
    Set (PolygonalSurfaceQuotient.RawCell B) :=
  {y | rawCellIndex B y = rawCellIndex B x}

theorem isOpen_sameRawCell
    (B : RibbonBlueprint G)
    (x : PolygonalSurfaceQuotient.RawCell B) :
    IsOpen (sameRawCell B x) := by
  rcases x with ⟨v, p⟩ | ⟨e, p⟩ | ⟨f, d, p⟩ | ⟨v, p⟩
  · have he :
        Topology.IsOpenEmbedding (rawSquare B v) := by
      exact Topology.IsOpenEmbedding.inl.comp
        Topology.IsOpenEmbedding.sigmaMk
    have hopen := he.isOpenMap Set.univ isOpen_univ
    have hset :
        sameRawCell B (rawSquare B v p) =
          Set.range (rawSquare B v) := by
      ext y
      constructor
      · intro hy
        rcases y with ⟨w, q⟩ | ⟨e, q⟩ |
            ⟨f, d, q⟩ | ⟨w, q⟩
        all_goals
          simp only [sameRawCell, Set.mem_setOf_eq,
            rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
            rawCellIndex, Sum.inl.injEq, Sum.inr.injEq,
            Sigma.mk.injEq] at hy
        · change w = v at hy
          subst w
          exact ⟨q, rfl⟩
        all_goals contradiction
      · rintro ⟨q, rfl⟩
        rfl
    change IsOpen (sameRawCell B (rawSquare B v p))
    rw [hset]
    simpa only [Set.image_univ] using hopen
  · have he :
        Topology.IsOpenEmbedding (rawBand B e) := by
      exact Topology.IsOpenEmbedding.inr.comp
        (Topology.IsOpenEmbedding.inl.comp
          Topology.IsOpenEmbedding.sigmaMk)
    have hopen := he.isOpenMap Set.univ isOpen_univ
    have hset :
        sameRawCell B (rawBand B e p) =
          Set.range (rawBand B e) := by
      ext y
      constructor
      · intro hy
        rcases y with ⟨w, q⟩ | ⟨e', q⟩ |
            ⟨f, d, q⟩ | ⟨w, q⟩
        all_goals
          simp only [sameRawCell, Set.mem_setOf_eq,
            rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
            rawCellIndex, Sum.inl.injEq, Sum.inr.injEq,
            Sigma.mk.injEq] at hy
        · contradiction
        · change e' = e at hy
          subst e'
          exact ⟨q, rfl⟩
        all_goals contradiction
      · rintro ⟨q, rfl⟩
        rfl
    change IsOpen (sameRawCell B (rawBand B e p))
    rw [hset]
    simpa only [Set.image_univ] using hopen
  · have he :
        Topology.IsOpenEmbedding
          (rawCapTriangle B f d) := by
      exact Topology.IsOpenEmbedding.inr.comp
        (Topology.IsOpenEmbedding.inr.comp
          (Topology.IsOpenEmbedding.inl.comp
            (Topology.IsOpenEmbedding.sigmaMk.comp
              Topology.IsOpenEmbedding.sigmaMk)))
    have hopen := he.isOpenMap Set.univ isOpen_univ
    have hset :
        sameRawCell B (rawCapTriangle B f d p) =
          Set.range (rawCapTriangle B f d) := by
      ext y
      constructor
      · intro hy
        rcases y with ⟨w, q⟩ | ⟨e, q⟩ |
            ⟨f', d', q⟩ | ⟨w, q⟩
        all_goals
          simp only [sameRawCell, Set.mem_setOf_eq,
            rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
            rawCellIndex, Sum.inl.injEq, Sum.inr.injEq,
            Sigma.mk.injEq] at hy
        · contradiction
        · contradiction
        · change f' = f ∧ d' ≍ d at hy
          obtain ⟨rfl, hdd⟩ := hy
          cases hdd
          exact ⟨q, rfl⟩
        · contradiction
      · rintro ⟨q, rfl⟩
        rfl
    change IsOpen
      (sameRawCell B (rawCapTriangle B f d p))
    rw [hset]
    simpa only [Set.image_univ] using hopen
  · have he :
        Topology.IsOpenEmbedding
          (rawIsolatedCap B v) := by
      exact Topology.IsOpenEmbedding.inr.comp
        (Topology.IsOpenEmbedding.inr.comp
          (Topology.IsOpenEmbedding.inr.comp
            Topology.IsOpenEmbedding.sigmaMk))
    have hopen := he.isOpenMap Set.univ isOpen_univ
    have hset :
        sameRawCell B (rawIsolatedCap B v p) =
          Set.range (rawIsolatedCap B v) := by
      ext y
      constructor
      · intro hy
        rcases y with ⟨w, q⟩ | ⟨e, q⟩ |
            ⟨f, d, q⟩ | ⟨w, q⟩
        all_goals
          simp only [sameRawCell, Set.mem_setOf_eq,
            rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
            rawCellIndex, Sum.inl.injEq, Sum.inr.injEq,
            Sigma.mk.injEq] at hy
        · contradiction
        · contradiction
        · contradiction
        · change w = v at hy
          subst w
          exact ⟨q, rfl⟩
      · rintro ⟨q, rfl⟩
        rfl
    change IsOpen
      (sameRawCell B (rawIsolatedCap B v p))
    rw [hset]
    simpa only [Set.image_univ] using hopen

theorem mem_sameRawCell
    (B : RibbonBlueprint G)
    (x : PolygonalSurfaceQuotient.RawCell B) :
    x ∈ sameRawCell B x :=
  rfl

theorem isClosed_sameRawCell
    (B : RibbonBlueprint G)
    (x : PolygonalSurfaceQuotient.RawCell B) :
    IsClosed (sameRawCell B x) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  refine ⟨sameRawCell B y, ?_,
    isOpen_sameRawCell B y,
    mem_sameRawCell B y⟩
  intro z hz hzx
  exact hy (hz.symm.trans hzx)

/-- Moving along a side occurrence does not change its raw polygon label,
so it has the same label as either selected endpoint of that side. -/
theorem rawCellIndex_glueSide_eq_rawPoint
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (t : GlueParam B p.1) :
    rawCellIndex B (glueSide B p.1 p.2.1 t) =
      rawCellIndex B (rawPoint B p) := by
  rcases p with ⟨j, right, terminal⟩
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ |
      ⟨f, d⟩ | ⟨v, i⟩ <;>
    cases right <;> cases terminal <;>
    rfl

theorem rawCellIndex_raySample_eq_rawPoint
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rawCellIndex B (raySample B p) =
      rawCellIndex B (rawPoint B p) :=
  rawCellIndex_glueSide_eq_rawPoint B p (glueMidpoint B p.1)

set_option maxHeartbeats 1000000 in
/-- Within a fixed labelled raw polygon, the ordinary complex coordinate
is injective. -/
theorem rawCoord_injective_of_rawCellIndex_eq
    (B : RibbonBlueprint G)
    {x y : PolygonalSurfaceQuotient.RawCell B}
    (hcell : rawCellIndex B x = rawCellIndex B y)
    (hcoord : rawCoord B x = rawCoord B y) :
    x = y := by
  rcases x with ⟨v, p⟩ | ⟨e, p⟩ | ⟨f, d, p⟩ | ⟨v, p⟩ <;>
    rcases y with ⟨w, q⟩ | ⟨e', q⟩ | ⟨f', d', q⟩ | ⟨w, q⟩
  all_goals
    simp only [rawCellIndex, Sum.inl.injEq, Sum.inr.injEq,
      Sigma.mk.injEq] at hcell
  all_goals try contradiction
  all_goals try
    (obtain ⟨rfl, hdd⟩ := hcell
     cases hdd)
  all_goals try subst w
  all_goals try subst e'
  all_goals try subst f'
  all_goals try subst d'
  all_goals simp only [rawCoord] at hcoord
  all_goals
    have hpq : p = q := by
      apply Subtype.ext
      first
      | exact Complex.equivRealProdCLM.symm.injective hcoord
      | exact Complex.orthonormalBasisOneI.repr.symm.injective hcoord
    subst q
    rfl

/-- Signed area from an endpoint ray to a raw point. -/
noncomputable def rayCrossAt
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (x : PolygonalSurfaceQuotient.RawCell B) : ℝ :=
  ((starRingEnd ℂ (rayDerivative B p)) *
    (rawCoord B x - rawCoord B (rawPoint B p))).im

/-- The inward-side assertion, with its sign selected by the intrinsic
orientation color of the endpoint ray. -/
def InwardOfRay
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (x : PolygonalSurfaceQuotient.RawCell B) : Prop :=
  if rayOrientation B p then
    0 ≤ rayCrossAt B p x
  else
    rayCrossAt B p x ≤ 0

/-- The signed supporting-area coordinate differs from the imaginary part
of the normalized ray coordinate by the positive length of the ray
derivative. -/
theorem rayCrossAt_eq_norm_mul_im_rayAngularCoord
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (x : PolygonalSurfaceQuotient.RawCell B) :
    rayCrossAt B p x =
      ‖rayDerivative B p‖ * (rayAngularCoord B p x).im := by
  have hd : rayDerivative B p ≠ 0 :=
    rayDerivative_ne_zero B p
  have hn : ‖rayDerivative B p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hd
  have hcoord :
      rayAngularCoord B p x =
        ((‖rayDerivative B p‖⁻¹ : ℝ) : ℂ) *
          ((starRingEnd ℂ) (rayDerivative B p) *
            (rawCoord B x - rawCoord B (rawPoint B p))) := by
    unfold PolygonalEndpointConeTransition.rayAngularCoord
      rayAlignedCoord
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp [hn]
  rw [hcoord]
  unfold rayCrossAt
  simp only [Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  field_simp [hn]

/-- On a positively oriented endpoint ray, cellwise support is precisely
nonnegativity of the angular coordinate's imaginary part. -/
theorem rayAngularCoord_im_nonneg_of_inward
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (x : PolygonalSurfaceQuotient.RawCell B)
    (hp : rayOrientation B p = true)
    (hx : InwardOfRay B p x) :
    0 ≤ (rayAngularCoord B p x).im := by
  rw [InwardOfRay, if_pos hp] at hx
  rw [rayCrossAt_eq_norm_mul_im_rayAngularCoord] at hx
  nlinarith [norm_pos_iff.mpr (rayDerivative_ne_zero B p)]

/-- On the other boundary ray of an oriented sector, inward support gives
the opposite imaginary sign in that ray's own angular coordinate. -/
theorem rayAngularCoord_im_nonpos_of_inward
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (x : PolygonalSurfaceQuotient.RawCell B)
    (hp : rayOrientation B p = false)
    (hx : InwardOfRay B p x) :
    (rayAngularCoord B p x).im ≤ 0 := by
  rw [InwardOfRay, if_neg (by simpa using hp)] at hx
  rw [rayCrossAt_eq_norm_mul_im_rayAngularCoord] at hx
  nlinarith [norm_pos_iff.mpr (rayDerivative_ne_zero B p)]

set_option maxHeartbeats 4000000 in
/-- Every point of the same closed raw polygon lies in the inward
supporting half-plane of an endpoint boundary ray. -/
theorem inwardOfRay_of_sameCell
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (x : PolygonalSurfaceQuotient.RawCell B)
    (hx : rawCellIndex B x = rawCellIndex B (rawPoint B p)) :
    InwardOfRay B p x := by
  rcases p with ⟨j, right, terminal⟩
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ |
      ⟨f, d⟩ | ⟨v, i⟩ <;>
    cases right <;> cases terminal <;>
    rcases x with ⟨w, z⟩ | ⟨e, z⟩ | ⟨f', d', z⟩ | ⟨w, z⟩
  all_goals
    simp only [rawCellIndex, rawPoint, glueSide, glueLeft, glueRight,
      rawSquare, rawBand, rawCapTriangle, rawIsolatedCap,
      Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq] at hx
  all_goals try contradiction
  all_goals try subst w
  all_goals try subst e
  all_goals try subst f'
  all_goals try subst d'
  all_goals try
    (obtain ⟨rfl, hdd⟩ := hx
     cases hdd)
  all_goals
    simp [InwardOfRay, rayOrientation, boundaryForward,
      leftBoundaryForward, rayCrossAt, rayDerivative, sideMultiplier,
      sideStart, rawPoint, glueSide, glueLeft, glueRight,
      RibbonBlueprint.dartWidth, glueEndpointParam,
      RibbonBandGluing.squareAttach, RibbonBandGluing.bandAttach,
      RibbonBandGluing.squarePoint, RibbonBandGluing.bandPoint,
      RibbonBoundarySegments.bandLongBoundary,
      RibbonBoundarySegments.bandLongBoundaryPoint,
      RibbonBoundarySegments.capBaseSegment,
      RibbonBoundarySegments.squareBoundary,
      RibbonBoundarySegments.squareBoundaryPoint,
      CapMetricGluing.faceRightLeg, CapMetricGluing.faceLeftLeg,
      CapMetricGluing.rightLeg, CapMetricGluing.leftLeg,
      IsoscelesCapTriangle.apex, IsoscelesCapTriangle.leftBase,
      IsoscelesCapTriangle.rightBase, IsoscelesCapTriangle.toEuclidean,
      AffineMap.lineMap_apply_module',
      squareSide, squareSidePoint, oppositeSquareSide,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
      at *
  all_goals simp only [rawCoord] at *
  all_goals try fin_cases i
  all_goals first | split_ifs at * | skip
  all_goals norm_num at *
  all_goals have hz := z.property
  all_goals try
    simp only [RibbonBandGluing.InUnitSquare,
      RibbonBandGluing.InBandRectangle] at hz
  all_goals try
    have hface :=
      faceTriangle_inClosedFacePlane B _ _ z
  all_goals try
    simp only [InClosedFacePlane] at hface
  all_goals try
    field_simp [ne_of_gt (B.width_pos _)] at *
  all_goals try
    field_simp [ne_of_gt (glueLength_pos B _)] at *
  all_goals try
    field_simp [ne_of_gt
      (RibbonBoundaryGeometry.faceStepLength_pos B _)] at *
  all_goals try
    field_simp [ne_of_gt
      (RibbonBoundaryGeometry.capRadius_pos B _)] at *
  all_goals ring_nf at *
  all_goals try omega
  all_goals try
    have hH : 0 <
        IsoscelesCapTriangle.height
          (RibbonBoundaryGeometry.capRadius B _)
          (RibbonBoundaryGeometry.faceStepLength B _) := by
      exact IsoscelesCapTriangle.height_pos
        (RibbonBoundaryGeometry.capRadius_pos B _)
        (RibbonBoundaryGeometry.faceStepLength_pos B _).le
        (RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B _ _)
  all_goals try
    field_simp [ne_of_gt (B.width_pos _)] at *
  all_goals try
    field_simp [ne_of_gt (glueLength_pos B _)] at *
  all_goals try
    field_simp [ne_of_gt
      (RibbonBoundaryGeometry.faceStepLength_pos B _)] at *
  all_goals try
    field_simp [ne_of_gt
      (RibbonBoundaryGeometry.capRadius_pos B _)] at *
  all_goals ring_nf at *
  all_goals first
    | nlinarith
    | (have hRpos :=
          RibbonBoundaryGeometry.capRadius_pos B f'
       have hRinv :
           0 < (RibbonBoundaryGeometry.capRadius B f')⁻¹ :=
         inv_pos.mpr hRpos
       have hfaceLeft :=
         mul_nonneg hface.2.1 hRinv.le
       have hfaceRight :=
         mul_nonneg hface.2.2 hRinv.le
       try simp only [glueLength] at *
       field_simp [ne_of_gt hRpos] at *
       try ring_nf at *
       nlinarith)

end PolygonalEndpointSectorSupport
end SdpBounds
