import SdpBounds.Proofs.PolygonalEndpointCycle
import SdpBounds.Proofs.PolygonalPlanarCoordinates

/-!
# Uniform Euclidean geometry of endpoint rays

Every endpoint flag parametrizes one positive-length polygon side.  Its
physical ray is represented by the chord from the selected endpoint to the
midpoint of that side.  This works uniformly at genuine polygon corners and
at subdivision points lying in the interior of a longer polygon edge.
-/

namespace SdpBounds
namespace PolygonalEndpointGeometry

open PolygonalEndpointCombinatorics
open PolygonalGlueBounded
open PolygonalGlueClosed
open PolygonalSurfaceQuotient
open RibbonBoundarySegments

variable {G : Multigraph}

/-- The ordinary complex coordinate of a point in any raw polygonal cell.
Cell labels are deliberately retained by `RawCell`; this function records
only the physical Euclidean coordinate inside the labelled cell. -/
noncomputable def rawCoord (B : RibbonBlueprint G) :
    RawCell B → ℂ
  | Sum.inl ⟨_v, p⟩ =>
      Complex.equivRealProdCLM.symm p.1
  | Sum.inr (Sum.inl ⟨_e, p⟩) =>
      Complex.equivRealProdCLM.symm p.1
  | Sum.inr (Sum.inr (Sum.inl ⟨_f, _d, p⟩)) =>
      Complex.orthonormalBasisOneI.repr.symm p.1
  | Sum.inr (Sum.inr (Sum.inr ⟨_v, p⟩)) =>
      Complex.equivRealProdCLM.symm p.1

@[simp] theorem rawCoord_rawSquare
    (B : RibbonBlueprint G) (v : G.Vertex)
    (p : RibbonBandGluing.UnitSquareCell) :
    rawCoord B (rawSquare B v p) =
      Complex.equivRealProdCLM.symm p.1 :=
  rfl

@[simp] theorem rawCoord_rawBand
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : RibbonBandGluing.BandRectangleCell B e) :
    rawCoord B (rawBand B e p) =
      Complex.equivRealProdCLM.symm p.1 :=
  rfl

@[simp] theorem rawCoord_rawCapTriangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (p : CapMetricGluing.FaceTriangle B f d) :
    rawCoord B (rawCapTriangle B f d p) =
      Complex.orthonormalBasisOneI.repr.symm p.1 :=
  rfl

@[simp] theorem rawCoord_rawIsolatedCap
    (B : RibbonBlueprint G)
    (v : RibbonCellComplex.IsolatedVertex G)
    (p : RibbonBandGluing.UnitSquareCell) :
    rawCoord B (rawIsolatedCap B v p) =
      Complex.equivRealProdCLM.symm p.1 :=
  rfl

theorem continuous_rawCoord
    (B : RibbonBlueprint G) :
    Continuous (rawCoord B) := by
  apply continuous_sum_dom.mpr
  constructor
  · apply continuous_sigma
    intro v
    change Continuous
      (fun p : RibbonBandGluing.UnitSquareCell =>
        Complex.equivRealProdCLM.symm p.1)
    fun_prop
  · apply continuous_sum_dom.mpr
    constructor
    · apply continuous_sigma
      intro e
      change Continuous
        (fun p : RibbonBandGluing.BandRectangleCell B e =>
          Complex.equivRealProdCLM.symm p.1)
      fun_prop
    · apply continuous_sum_dom.mpr
      constructor
      · apply continuous_sigma
        intro f
        apply continuous_sigma
        intro d
        change Continuous
          (fun p : CapMetricGluing.FaceTriangle B f d =>
            Complex.orthonormalBasisOneI.repr.symm p.1)
        fun_prop
      · apply continuous_sigma
        intro v
        change Continuous
          (fun p : RibbonBandGluing.UnitSquareCell =>
            Complex.equivRealProdCLM.symm p.1)
        fun_prop

/-- The midpoint of a positive-length paired side. -/
noncomputable def glueMidpoint
    (B : RibbonBlueprint G) (j : GlueIndex B) :
    GlueParam B j :=
  ⟨glueLength B j / 2,
    by linarith [glueLength_pos B j],
    by linarith [glueLength_pos B j]⟩

theorem glueMidpoint_interior
    (B : RibbonBlueprint G) (j : GlueIndex B) :
    IsInteriorParam (glueMidpoint B j) := by
  constructor <;>
    dsimp only [glueMidpoint] <;>
    linarith [glueLength_pos B j]

theorem glueMidpoint_ne_endpoint
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (terminal : Bool) :
    glueMidpoint B j ≠ glueEndpointParam B j terminal := by
  intro h
  have hval := congrArg Subtype.val h
  cases terminal <;>
    simp [glueMidpoint, glueEndpointParam] at hval <;>
    linarith [glueLength_pos B j]

private theorem squareCoord_injective :
    Function.Injective
      (fun p : RibbonBandGluing.UnitSquareCell =>
        Complex.equivRealProdCLM.symm p.1) := by
  intro p q h
  apply Subtype.ext
  exact Complex.equivRealProdCLM.symm.injective h

private theorem bandCoord_injective
    (B : RibbonBlueprint G) (e : G.Edge) :
    Function.Injective
      (fun p : RibbonBandGluing.BandRectangleCell B e =>
        Complex.equivRealProdCLM.symm p.1) := by
  intro p q h
  apply Subtype.ext
  exact Complex.equivRealProdCLM.symm.injective h

private theorem capCoord_injective
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    Function.Injective
      (fun p : CapMetricGluing.FaceTriangle B f d =>
        Complex.orthonormalBasisOneI.repr.symm p.1) := by
  intro p q h
  apply Subtype.ext
  exact Complex.orthonormalBasisOneI.repr.symm.injective h

/-- Along each fixed side occurrence, the raw Euclidean coordinate retains
the side parameter. -/
theorem rawCoord_glueSide_injective
    (B : RibbonBlueprint G) (j : GlueIndex B) (right : Bool) :
    Function.Injective
      (fun t => rawCoord B (glueSide B j right t)) := by
  intro t u h
  apply glueSide_injective B j right
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ |
      ⟨f, d⟩ | ⟨v, i⟩ <;>
    cases right <;>
    simp only [glueSide, glueLeft, glueRight] at h ⊢
  · exact congrArg (rawSquare B (G.dartVertex d))
      (squareCoord_injective h)
  · exact congrArg (rawBand B (d : G.Dart).1)
      (bandCoord_injective B (d : G.Dart).1 h)
  · exact congrArg (rawBand B (d : G.Dart).1)
      (bandCoord_injective B (d : G.Dart).1 h)
  · exact congrArg (rawCapTriangle B f d)
      (capCoord_injective B f d h)
  · exact congrArg
      (rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d)))
      (squareCoord_injective h)
  · exact congrArg (rawCapTriangle B f d)
      (capCoord_injective B f d h)
  · exact congrArg (rawCapTriangle B f d)
      (capCoord_injective B f d h)
  · exact congrArg
      (rawCapTriangle B f
        (CapCombinatorics.successor B.rotationSystem f d))
      (capCoord_injective B f
        (CapCombinatorics.successor B.rotationSystem f d) h)
  · exact congrArg (rawSquare B v) (squareCoord_injective h)
  · exact congrArg (rawIsolatedCap B v) (squareCoord_injective h)

/-- A canonical point strictly inside the side represented by an endpoint
flag. -/
noncomputable def raySample
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    RawCell B :=
  glueSide B p.1 p.2.1 (glueMidpoint B p.1)

/-- The nonzero physical chord pointing from the endpoint along its
boundary ray. -/
noncomputable def rayChord
    (B : RibbonBlueprint G) (p : EndpointFlag B) : ℂ :=
  rawCoord B (raySample B p) - rawCoord B (rawPoint B p)

theorem raySample_ne_rawPoint
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    raySample B p ≠ rawPoint B p := by
  intro h
  have hcoord := congrArg (rawCoord B) h
  have hparam :=
    rawCoord_glueSide_injective B p.1 p.2.1 hcoord
  exact glueMidpoint_ne_endpoint B p.1 p.2.2 hparam

theorem rayChord_ne_zero
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayChord B p ≠ 0 := by
  intro h
  have hcoord :
      rawCoord B (raySample B p) =
        rawCoord B (rawPoint B p) := sub_eq_zero.mp h
  have hparam :=
    rawCoord_glueSide_injective B p.1 p.2.1 hcoord
  exact glueMidpoint_ne_endpoint B p.1 p.2.2 hparam

theorem norm_rayChord_pos
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    0 < ‖rayChord B p‖ :=
  norm_pos_iff.mpr (rayChord_ne_zero B p)

/-- Unit physical direction of an endpoint ray. -/
noncomputable def rayDirection
    (B : RibbonBlueprint G) (p : EndpointFlag B) : ℂ :=
  (‖rayChord B p‖ : ℂ)⁻¹ * rayChord B p

theorem norm_rayDirection
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    ‖rayDirection B p‖ = 1 := by
  rw [rayDirection, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (norm_rayChord_pos B p),
    inv_mul_cancel₀ (ne_of_gt (norm_rayChord_pos B p))]

theorem rayDirection_ne_zero
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayDirection B p ≠ 0 := by
  intro h
  have := congrArg norm h
  simpa [norm_rayDirection B p] using this

/-! ## Affine coordinates along paired sides -/

/-- Complex coordinate of the zero-parameter endpoint of one side
occurrence. -/
noncomputable def sideStart
    (B : RibbonBlueprint G) (j : GlueIndex B) (right : Bool) : ℂ :=
  rawCoord B
    (glueSide B j right (glueEndpointParam B j false))

/-- Physical complex displacement per unit arclength along one side
occurrence. -/
noncomputable def sideMultiplier
    (B : RibbonBlueprint G) (j : GlueIndex B) (right : Bool) : ℂ :=
  (rawCoord B
      (glueSide B j right (glueEndpointParam B j true)) -
    sideStart B j right) / glueLength B j

theorem sideMultiplier_ne_zero
    (B : RibbonBlueprint G) (j : GlueIndex B) (right : Bool) :
    sideMultiplier B j right ≠ 0 := by
  rw [sideMultiplier, div_ne_zero_iff]
  constructor
  · rw [sub_ne_zero]
    intro h
    have hp :=
      rawCoord_glueSide_injective B j right h
    have hval := congrArg Subtype.val hp
    simp [glueEndpointParam] at hval
    exact (ne_of_gt (glueLength_pos B j)) hval
  · exact Complex.ofReal_ne_zero.mpr
      (ne_of_gt (glueLength_pos B j))

set_option maxHeartbeats 2000000 in
/-- Every one of the ten raw side occurrences is affine in its common
arclength parameter. -/
theorem rawCoord_glueSide_eq
    (B : RibbonBlueprint G) (j : GlueIndex B) (right : Bool)
    (t : GlueParam B j) :
    rawCoord B (glueSide B j right t) =
      sideStart B j right + (t : ℂ) * sideMultiplier B j right := by
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ |
      ⟨f, d⟩ | ⟨v, i⟩ <;>
    cases right
  all_goals
    apply Complex.ext <;>
      simp [rawCoord, rawSquare, rawBand, rawCapTriangle,
        rawIsolatedCap, sideStart, sideMultiplier, glueSide,
        glueLeft, glueRight, glueEndpointParam,
        RibbonBandGluing.squareAttach,
        RibbonBandGluing.bandAttach,
        RibbonBandGluing.squarePoint,
        RibbonBandGluing.bandPoint,
        bandLongBoundary, bandLongBoundaryPoint,
        capBaseSegment, squareBoundary, squareBoundaryPoint,
        CapMetricGluing.faceRightLeg,
        CapMetricGluing.faceLeftLeg,
        CapMetricGluing.rightLeg, CapMetricGluing.leftLeg,
        IsoscelesCapTriangle.apex,
        IsoscelesCapTriangle.leftBase,
        IsoscelesCapTriangle.rightBase,
        IsoscelesCapTriangle.toEuclidean,
        AffineMap.lineMap_apply_module',
        squareSide, squareSidePoint, oppositeSquareSide,
        Complex.mul_re, Complex.mul_im,
        Complex.div_re, Complex.div_im]
      <;> try field_simp [ne_of_gt (glueLength_pos B _)]
      <;> split_ifs
      <;> ring_nf
  all_goals first
    | (field_simp [
          ne_of_gt
            (RibbonBoundaryGeometry.faceStepLength_pos
              B (d : G.Dart)),
          ne_of_gt (glueLength_pos B _)] <;> ring)
    | (field_simp [
          ne_of_gt (RibbonBoundaryGeometry.capRadius_pos B f),
          ne_of_gt (glueLength_pos B _)] <;> ring)
    | (subst i; rfl)

/-! ## Metric consequences for endpoint chords -/

/-- The canonical endpoint chord is exactly half of its side derivative,
with the sign determined by which endpoint was selected.  This identity is
the bridge between the finite endpoint-link combinatorics and the physical
Euclidean direction of each ray. -/
theorem rayChord_eq
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayChord B p =
      ((if p.2.2 then
          -(glueLength B p.1 / 2)
        else
          glueLength B p.1 / 2 : ℝ) : ℂ) *
        sideMultiplier B p.1 p.2.1 := by
  rw [rayChord, raySample, rawPoint,
    rawCoord_glueSide_eq, rawCoord_glueSide_eq]
  cases hterminal : p.2.2
  · simp [glueMidpoint, glueEndpointParam]
  · simp [glueMidpoint, glueEndpointParam]
    ring

/-- The scalar relating a ray chord to its side derivative never
vanishes. -/
theorem rayChordScalar_ne_zero
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    (if p.2.2 then
        -(glueLength B p.1 / 2)
      else
        glueLength B p.1 / 2 : ℝ) ≠ 0 := by
  cases p.2.2 <;> dsimp <;>
    nlinarith [glueLength_pos B p.1]

/-- Normalizing an endpoint chord discards only its positive half-length
and terminal sign. -/
theorem rayDirection_eq
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayDirection B p =
      (((if p.2.2 then (-1 : ℝ) else 1 : ℝ) : ℂ) *
        (‖sideMultiplier B p.1 p.2.1‖ : ℂ)⁻¹) *
        sideMultiplier B p.1 p.2.1 := by
  rw [rayDirection, rayChord_eq, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hL : 0 < glueLength B p.1 / 2 := by
    linarith [glueLength_pos B p.1]
  have hn :
      ‖sideMultiplier B p.1 p.2.1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sideMultiplier_ne_zero B p.1 p.2.1)
  cases hterminal : p.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [abs_of_pos hL]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr
      (ne_of_gt (glueLength_pos B p.1))]
  · simp only [↓reduceIte]
    rw [abs_neg, abs_of_pos hL]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr
      (ne_of_gt (glueLength_pos B p.1))]

/-! ## Canonical ray-aligned affine coordinates -/

/-- Complex derivative pointing from the selected endpoint into its side.
The terminal endpoint reverses the side parameter, hence the sign. -/
noncomputable def rayDerivative
    (B : RibbonBlueprint G) (p : EndpointFlag B) : ℂ :=
  ((if p.2.2 then (-1 : ℝ) else 1 : ℝ) : ℂ) *
    sideMultiplier B p.1 p.2.1

theorem rayDerivative_ne_zero
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayDerivative B p ≠ 0 := by
  rw [rayDerivative, mul_ne_zero_iff]
  constructor
  · cases p.2.2 <;> norm_num
  · exact sideMultiplier_ne_zero B p.1 p.2.1

set_option maxHeartbeats 2000000 in
/-- The two raw occurrences of a paired side use the same arclength
scale.  Their complex derivatives can rotate, but their norms agree
exactly. -/
theorem norm_rayDerivative_across
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    ‖rayDerivative B (across B p)‖ = ‖rayDerivative B p‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  rcases p with ⟨j, right, terminal⟩
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ |
      ⟨f, d⟩ | ⟨v, i⟩ <;>
    cases right <;> cases terminal
  all_goals try fin_cases i
  all_goals
    simp [Complex.normSq_apply, rayDerivative, sideMultiplier,
      sideStart, rawCoord, rawSquare, rawBand, rawCapTriangle,
      rawIsolatedCap, across, glueSide, glueLeft, glueRight,
      glueLength, RibbonBlueprint.dartWidth,
      glueEndpointParam, RibbonBandGluing.squareAttach,
      RibbonBandGluing.bandAttach, RibbonBandGluing.squarePoint,
      RibbonBandGluing.bandPoint, bandLongBoundary,
      bandLongBoundaryPoint, capBaseSegment, squareBoundary,
      squareBoundaryPoint, CapMetricGluing.faceRightLeg,
      CapMetricGluing.faceLeftLeg, CapMetricGluing.rightLeg,
      CapMetricGluing.leftLeg, IsoscelesCapTriangle.apex,
      IsoscelesCapTriangle.leftBase, IsoscelesCapTriangle.rightBase,
      IsoscelesCapTriangle.toEuclidean, AffineMap.lineMap_apply_module',
      squareSide, squareSidePoint, oppositeSquareSide,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  all_goals first | split_ifs at * | skip
  all_goals norm_num at *
  all_goals try
    have hseg0 :
        segmentLength B (d : G.Dart) 0 = 1 := by
      simp [segmentLength]
    simp [hseg0]
  all_goals try simp [ne_of_gt i.property.2]
  all_goals
    field_simp [ne_of_gt (glueLength_pos B _),
      ne_of_gt (RibbonBoundaryGeometry.faceStepLength_pos B _),
      ne_of_gt (RibbonBoundaryGeometry.capRadius_pos B _)]
  all_goals try field_simp [ne_of_gt i.property.2]
  all_goals ring_nf
  all_goals
    have hR := RibbonBoundaryGeometry.capRadius_pos B f
    have hs :=
      RibbonBoundaryGeometry.faceStepLength_pos B (d : G.Dart)
    have ht :=
      RibbonBoundaryGeometry.faceStepLength_pos B
        ((CapCombinatorics.successor B.rotationSystem f d : _) :
          G.Dart)
    have hstri :=
      RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f d
    have httri :=
      RibbonBoundaryGeometry.faceStepLength_lt_two_capRadius B f
        (CapCombinatorics.successor B.rotationSystem f d)
    rw [IsoscelesCapTriangle.height_sq hR hs.le hstri,
      IsoscelesCapTriangle.height_sq hR ht.le httri]
    ring

/-- A side point is the selected endpoint plus its nonnegative inward
arclength times the inward complex derivative. -/
theorem rawCoord_glueSide_from_endpoint
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (t : GlueParam B p.1) :
    rawCoord B (glueSide B p.1 p.2.1 t) =
      rawCoord B (rawPoint B p) +
        ((if p.2.2 then
            glueLength B p.1 - (t : ℝ)
          else
            (t : ℝ)) : ℂ) * rayDerivative B p := by
  rw [rawPoint, rawCoord_glueSide_eq,
    rawCoord_glueSide_eq]
  unfold rayDerivative
  cases p.2.2
  · simp [glueEndpointParam]
  · simp [glueEndpointParam]
    ring

/-- The canonical midpoint chord is the positive half-length times the
inward derivative. -/
theorem rayChord_eq_half_mul_rayDerivative
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayChord B p =
      (glueLength B p.1 / 2 : ℝ) * rayDerivative B p := by
  rw [rayChord_eq, rayDerivative]
  cases p.2.2 <;> simp <;> ring

/-- Affine coordinate centered at an endpoint and normalized so that its
chosen boundary ray is the positive real axis with arclength parameter. -/
noncomputable def rayAlignedCoord
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (x : RawCell B) : ℂ :=
  (rayDerivative B p)⁻¹ *
    (rawCoord B x - rawCoord B (rawPoint B p))

theorem continuous_rayAlignedCoord
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    Continuous (rayAlignedCoord B p) := by
  unfold rayAlignedCoord
  exact
    (continuous_const.mul
      ((continuous_rawCoord B).sub continuous_const))

@[simp]
theorem rayAlignedCoord_rawPoint
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayAlignedCoord B p (rawPoint B p) = 0 := by
  simp [rayAlignedCoord]

/-- Exact arclength formula along the selected raw side.  At the initial
endpoint it is `t`; at the terminal endpoint it is the remaining length. -/
theorem rayAlignedCoord_glueSide
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (t : GlueParam B p.1) :
    rayAlignedCoord B p (glueSide B p.1 p.2.1 t) =
      ((if p.2.2 then
          glueLength B p.1 - (t : ℝ)
        else
          (t : ℝ)) : ℂ) := by
  rw [rayAlignedCoord, rawPoint,
    rawCoord_glueSide_eq, rawCoord_glueSide_eq]
  unfold rayDerivative
  cases hterminal : p.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp [glueEndpointParam]
    field_simp [sideMultiplier_ne_zero B p.1 p.2.1]
  · simp only [↓reduceIte]
    simp [glueEndpointParam]
    field_simp [sideMultiplier_ne_zero B p.1 p.2.1]
    ring

/-- Comparing two boundary rays based at the same raw polygon point gives
their exact complex derivative ratio. -/
theorem rayAlignedCoord_glueSide_of_same_endpoint
    (B : RibbonBlueprint G) (p q : EndpointFlag B)
    (hpq : rawPoint B q = rawPoint B p)
    (t : GlueParam B q.1) :
    rayAlignedCoord B p (glueSide B q.1 q.2.1 t) =
      ((if q.2.2 then
          glueLength B q.1 - (t : ℝ)
        else
          (t : ℝ)) : ℂ) *
        ((rayDerivative B p)⁻¹ * rayDerivative B q) := by
  rw [rayAlignedCoord, rawCoord_glueSide_from_endpoint,
    hpq]
  ring

theorem rayAlignedCoord_raySample
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    rayAlignedCoord B p (raySample B p) =
      (glueLength B p.1 / 2 : ℝ) := by
  rw [raySample, rayAlignedCoord_glueSide]
  cases p.2.2 <;> simp [glueMidpoint] <;> ring

/-- The two raw occurrences of a glued side have exactly the same
ray-aligned coordinate when each is viewed from its corresponding
endpoint. -/
theorem rayAlignedCoord_across_glueSide
    (B : RibbonBlueprint G) (p : EndpointFlag B)
    (t : GlueParam B p.1) :
    rayAlignedCoord B p
        (glueSide B p.1 p.2.1 t) =
      rayAlignedCoord B (across B p)
        (glueSide B p.1 (!p.2.1) t) := by
  change
    rayAlignedCoord B p
        (glueSide B p.1 p.2.1 t) =
      rayAlignedCoord B (across B p)
        (glueSide B (across B p).1
          (across B p).2.1 t)
  rw [rayAlignedCoord_glueSide, rayAlignedCoord_glueSide]
  rfl

end PolygonalEndpointGeometry
end SdpBounds
