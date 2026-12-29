import SdpBounds.Proofs.ClosedRelationQuotient
import SdpBounds.Proofs.PolygonalSurfaceQuotient

/-!
# Closedness of the literal polygonal gluing generators

Each family of boundary identifications is the continuous image of a
compact interval, and only finitely many cells and segments occur.  Hence
the graph of the elementary gluing relation is compact and closed.
-/

namespace SdpBounds
namespace PolygonalGlueClosed

open PolygonalSurfaceQuotient
open RibbonCellComplex
open RibbonBoundarySegments

variable {G : Multigraph}

private def squareBandGraph (B : RibbonBlueprint G) :
    Set (RawCell B × RawCell B) :=
  ⋃ d : G.Dart, Set.range fun t : RibbonBandGluing.AttachmentParam B d =>
    (rawSquare B (G.dartVertex d)
        (RibbonBandGluing.squareAttach B d t),
      rawBand B d.1 (RibbonBandGluing.bandAttach B d t))

private def bandCapGraph (B : RibbonBlueprint G) :
    Set (RawCell B × RawCell B) :=
  ⋃ f : B.rotationSystem.Face,
    ⋃ d : FaceDart B.rotationSystem f,
      Set.range fun t : SegmentParam B d 0 =>
        (rawBand B (d : G.Dart).1 (bandLongBoundary B d t),
          rawCapTriangle B f d (capBaseSegment B f d 0 t))

abbrev PositiveSquareSegment
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :=
  {i : Fin 6 // i ≠ 0 ∧ 0 < segmentLength B d i}

/-- The finite type of closed intervals which are paired in the polygonal
surface construction. -/
abbrev GlueIndex (B : RibbonBlueprint G) :=
  G.Dart ⊕
    ((Σ f : B.rotationSystem.Face,
        FaceDart B.rotationSystem f) ⊕
      ((Σ f : B.rotationSystem.Face,
          Σ d : FaceDart B.rotationSystem f,
            PositiveSquareSegment B f d) ⊕
        ((Σ f : B.rotationSystem.Face,
            FaceDart B.rotationSystem f) ⊕
          (IsolatedVertex G × Fin 4))))

/-- Length of a paired boundary interval. -/
noncomputable def glueLength (B : RibbonBlueprint G) :
    GlueIndex B → ℝ
  | Sum.inl d => B.dartWidth d
  | Sum.inr (Sum.inl ⟨_f, d⟩) => segmentLength B d 0
  | Sum.inr (Sum.inr (Sum.inl ⟨_f, d, i⟩)) =>
      segmentLength B d i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, _d⟩))) =>
      RibbonBoundaryGeometry.capRadius B f
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 1

theorem glueLength_pos (B : RibbonBlueprint G) (j : GlueIndex B) :
    0 < glueLength B j := by
  rcases j with d | j
  · exact B.width_pos d.1
  rcases j with j | j
  · rcases j with ⟨f, d⟩
    simp only [glueLength, segmentLength]
    norm_num
  rcases j with j | j
  · rcases j with ⟨f, d, i⟩
    exact i.property.2
  rcases j with j | j
  · rcases j with ⟨f, d⟩
    exact RibbonBoundaryGeometry.capRadius_pos B f
  · norm_num [glueLength]

/-- Common closed parameter interval of one paired pair of sides. -/
abbrev GlueParam (B : RibbonBlueprint G) (j : GlueIndex B) :=
  Set.Icc (0 : ℝ) (glueLength B j)

/-- The first raw-cell occurrence of a paired boundary interval. -/
noncomputable def glueLeft (B : RibbonBlueprint G) :
    (j : GlueIndex B) → GlueParam B j → RawCell B
  | Sum.inl d, t =>
      rawSquare B (G.dartVertex d)
        (RibbonBandGluing.squareAttach B d t)
  | Sum.inr (Sum.inl ⟨f, d⟩), t =>
      rawBand B (d : G.Dart).1 (bandLongBoundary B d t)
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)), t =>
      rawSquare B
        (G.dartVertex (FaceCycles.facePerm B.rotationSystem d))
        (squareBoundary B d i t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))), t =>
      rawCapTriangle B f d
        (CapMetricGluing.faceRightLeg B f d t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩))), t =>
      rawSquare B v (squareSide i t)

/-- The second raw-cell occurrence of a paired boundary interval. -/
noncomputable def glueRight (B : RibbonBlueprint G) :
    (j : GlueIndex B) → GlueParam B j → RawCell B
  | Sum.inl d, t =>
      rawBand B d.1 (RibbonBandGluing.bandAttach B d t)
  | Sum.inr (Sum.inl ⟨f, d⟩), t =>
      rawCapTriangle B f d (capBaseSegment B f d 0 t)
  | Sum.inr (Sum.inr (Sum.inl ⟨f, d, i⟩)), t =>
      rawCapTriangle B f d (capBaseSegment B f d i t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨f, d⟩))), t =>
      rawCapTriangle B f
        (CapCombinatorics.successor B.rotationSystem f d)
        (CapMetricGluing.faceLeftLeg B f
          (CapCombinatorics.successor B.rotationSystem f d) t)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩))), t =>
      rawIsolatedCap B v (oppositeSquareSide i t)

/-- Choice of the left (`false`) or right (`true`) occurrence. -/
noncomputable def glueSide (B : RibbonBlueprint G)
    (j : GlueIndex B) (right : Bool) :
    GlueParam B j → RawCell B :=
  match right with
  | false => glueLeft B j
  | true => glueRight B j

/-- The zero or terminal parameter of a paired side. -/
noncomputable def glueEndpointParam (B : RibbonBlueprint G)
    (j : GlueIndex B) (terminal : Bool) :
    GlueParam B j :=
  if terminal then
    ⟨glueLength B j, (glueLength_pos B j).le, le_rfl⟩
  else
    ⟨0, le_rfl, (glueLength_pos B j).le⟩

/-- Finite set containing every raw polygon vertex (including every
subdivision point introduced on a square side or cap base). -/
noncomputable def glueEndpointSet (B : RibbonBlueprint G) :
    Set (RawCell B) :=
  Set.range fun p : GlueIndex B × Bool × Bool =>
    glueSide B p.1 p.2.1
      (glueEndpointParam B p.1 p.2.2)

theorem glueEndpointSet_finite (B : RibbonBlueprint G) :
    (glueEndpointSet B).Finite :=
  Set.finite_range _

/-- A parameter is in the strict interior of its paired side exactly when
it is neither endpoint. -/
def IsInteriorParam {B : RibbonBlueprint G} {j : GlueIndex B}
    (t : GlueParam B j) : Prop :=
  0 < (t : ℝ) ∧ (t : ℝ) < glueLength B j

theorem elementaryGlue_iff_exists_index
    (B : RibbonBlueprint G) {x y : RawCell B} :
    ElementaryGlue B x y ↔
      ∃ (j : GlueIndex B) (t : GlueParam B j),
        x = glueLeft B j t ∧ y = glueRight B j t := by
  constructor
  · intro h
    cases h with
    | square_band d t =>
        exact ⟨Sum.inl d, t, rfl, rfl⟩
    | band_cap f d t =>
        exact ⟨Sum.inr (Sum.inl ⟨f, d⟩), t, rfl, rfl⟩
    | square_cap f d i hi hpos t =>
        exact ⟨Sum.inr (Sum.inr (Sum.inl
          ⟨f, d, ⟨i, hi, hpos⟩⟩)), t, rfl, rfl⟩
    | cap_seam f d t =>
        exact ⟨Sum.inr (Sum.inr (Sum.inr
          (Sum.inl ⟨f, d⟩))), t, rfl, rfl⟩
    | isolated_cap v i t =>
        exact ⟨Sum.inr (Sum.inr (Sum.inr
          (Sum.inr ⟨v, i⟩))), t, rfl, rfl⟩
  · rintro ⟨j, t, rfl, rfl⟩
    rcases j with d | j
    · exact ElementaryGlue.square_band d t
    rcases j with j | j
    · rcases j with ⟨f, d⟩
      exact ElementaryGlue.band_cap f d t
    rcases j with j | j
    · rcases j with ⟨f, d, i⟩
      exact ElementaryGlue.square_cap f d i i.property.1
        i.property.2 t
    rcases j with j | j
    · rcases j with ⟨f, d⟩
      exact ElementaryGlue.cap_seam f d t
    · rcases j with ⟨v, i⟩
      exact ElementaryGlue.isolated_cap v i t

theorem glueEndpointParam_not_interior
    (B : RibbonBlueprint G) (j : GlueIndex B) (terminal : Bool) :
    ¬ IsInteriorParam (glueEndpointParam B j terminal) := by
  cases terminal <;>
    simp [IsInteriorParam, glueEndpointParam,
      glueLength_pos B j]

theorem eq_endpointParam_of_not_interior
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (t : GlueParam B j) (ht : ¬ IsInteriorParam t) :
    ∃ terminal : Bool, t = glueEndpointParam B j terminal := by
  have ht0 := t.property.1
  have htL := t.property.2
  by_cases h0 : (t : ℝ) = 0
  · refine ⟨false, Subtype.ext ?_⟩
    simpa [glueEndpointParam] using h0
  · have h0' : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
    have hL : (t : ℝ) = glueLength B j := by
      by_contra hne
      exact ht ⟨h0', lt_of_le_of_ne htL hne⟩
    refine ⟨true, Subtype.ext ?_⟩
    simpa [glueEndpointParam] using hL

theorem glueSide_endpoint_mem
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (right terminal : Bool) :
    glueSide B j right (glueEndpointParam B j terminal) ∈
      glueEndpointSet B := by
  exact ⟨(j, right, terminal), rfl⟩

/-- Both occurrences of a paired side parameter have the same image in
the polygonal quotient, independently of the chosen Boolean occurrence. -/
theorem quotientMap_glueSide_eq
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (t : GlueParam B j) (right right' : Bool) :
    quotientMap B (glueSide B j right t) =
      quotientMap B (glueSide B j right' t) := by
  cases right <;> cases right'
  · rfl
  · exact @Quotient.sound _ (SurfaceSetoid B) _ _
      (Relation.EqvGen.rel _ _
        ((elementaryGlue_iff_exists_index B).mpr
          ⟨j, t, rfl, rfl⟩))
  · exact (@Quotient.sound _ (SurfaceSetoid B) _ _
      (Relation.EqvGen.rel _ _
        ((elementaryGlue_iff_exists_index B).mpr
          ⟨j, t, rfl, rfl⟩))).symm
  · rfl

private def squareCapGraph (B : RibbonBlueprint G) :
    Set (RawCell B × RawCell B) :=
  ⋃ f : B.rotationSystem.Face,
    ⋃ d : FaceDart B.rotationSystem f,
      ⋃ i : PositiveSquareSegment B f d,
        Set.range fun t : SegmentParam B d i =>
          (rawSquare B
              (G.dartVertex
                (FaceCycles.facePerm B.rotationSystem d))
              (squareBoundary B d i t),
            rawCapTriangle B f d (capBaseSegment B f d i t))

private def capSeamGraph (B : RibbonBlueprint G) :
    Set (RawCell B × RawCell B) :=
  ⋃ f : B.rotationSystem.Face,
    ⋃ d : FaceDart B.rotationSystem f,
      Set.range fun t :
          CapMetricGluing.LegParam
            (RibbonBoundaryGeometry.capRadius B f) =>
        (rawCapTriangle B f d
            (CapMetricGluing.faceRightLeg B f d t),
          rawCapTriangle B f
            (CapCombinatorics.successor
              B.rotationSystem f d)
            (CapMetricGluing.faceLeftLeg B f
              (CapCombinatorics.successor
                B.rotationSystem f d) t))

private def isolatedCapGraph (B : RibbonBlueprint G) :
    Set (RawCell B × RawCell B) :=
  ⋃ v : IsolatedVertex G,
    ⋃ i : Fin 4,
      Set.range fun t : Set.Icc (0 : ℝ) 1 =>
        (rawSquare B v (squareSide i t),
          rawIsolatedCap B v (oppositeSquareSide i t))

private theorem continuous_rawSquare
    (B : RibbonBlueprint G) (v : G.Vertex) :
    Continuous (rawSquare B v) := by
  exact continuous_inl.comp
    (continuous_sigmaMk.comp continuous_id)

private theorem continuous_rawBand
    (B : RibbonBlueprint G) (e : G.Edge) :
    Continuous (rawBand B e) := by
  exact continuous_inr.comp
    (continuous_inl.comp
      (continuous_sigmaMk.comp continuous_id))

private theorem continuous_rawCapTriangle
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous (rawCapTriangle B f d) := by
  exact continuous_inr.comp
    (continuous_inr.comp
      (continuous_inl.comp
        (continuous_sigmaMk.comp
          (continuous_sigmaMk.comp continuous_id))))

private theorem continuous_rawIsolatedCap
    (B : RibbonBlueprint G)
    (v : IsolatedVertex G) :
    Continuous (rawIsolatedCap B v) := by
  exact continuous_inr.comp
    (continuous_inr.comp
      (continuous_inr.comp
        (continuous_sigmaMk.comp continuous_id)))

theorem squareSide_isometry (i : Fin 4) :
    Isometry (squareSide i) := by
  apply Isometry.of_dist_eq
  intro s t
  change dist (squareSidePoint i s) (squareSidePoint i t) =
    dist (s : ℝ) (t : ℝ)
  fin_cases i <;>
    simp [squareSidePoint, Prod.dist_eq, Real.dist_eq,
      Fin.ext_iff, abs_sub_comm]
  all_goals
    congr 1
    ring

theorem oppositeSquareSide_isometry (i : Fin 4) :
    Isometry (oppositeSquareSide i) := by
  apply Isometry.of_dist_eq
  intro s t
  change
    dist ((oppositeSquareSide i s : RibbonBandGluing.UnitSquareCell).1)
        ((oppositeSquareSide i t : RibbonBandGluing.UnitSquareCell).1) =
      dist (s : ℝ) (t : ℝ)
  fin_cases i <;>
    simp [oppositeSquareSide, squareSide, squareSidePoint,
      Prod.dist_eq, Real.dist_eq, Fin.ext_iff, abs_sub_comm]
  all_goals
    congr 1
    ring

private theorem continuous_squareBandPair
    (B : RibbonBlueprint G) (d : G.Dart) :
    Continuous
      (fun t : RibbonBandGluing.AttachmentParam B d =>
        (rawSquare B (G.dartVertex d)
            (RibbonBandGluing.squareAttach B d t),
          rawBand B d.1
            (RibbonBandGluing.bandAttach B d t))) := by
  apply Continuous.prodMk
  · exact (continuous_rawSquare B _).comp
      (RibbonBandGluing.isometry_squareAttach B d).continuous
  · exact (continuous_rawBand B _).comp
      (RibbonBandGluing.isometry_bandAttach B d).continuous

private theorem continuous_bandCapPair
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous
      (fun t : SegmentParam B d 0 =>
        (rawBand B (d : G.Dart).1 (bandLongBoundary B d t),
          rawCapTriangle B f d
            (capBaseSegment B f d 0 t))) := by
  apply Continuous.prodMk
  · apply (continuous_rawBand B _).comp
    exact (bandLongBoundary_isometry B d).continuous
  · apply (continuous_rawCapTriangle B f d).comp
    exact (capBaseSegment_isometry B f d 0).continuous

private theorem continuous_squareCapPair
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f)
    (i : PositiveSquareSegment B f d) :
    Continuous
      (fun t : SegmentParam B d i =>
        (rawSquare B
            (G.dartVertex
              (FaceCycles.facePerm B.rotationSystem d))
            (squareBoundary B d i t),
          rawCapTriangle B f d
            (capBaseSegment B f d i t))) := by
  apply Continuous.prodMk
  · apply (continuous_rawSquare B _).comp
    exact (squareBoundary_isometry B d i).continuous
  · apply (continuous_rawCapTriangle B f d).comp
    exact (capBaseSegment_isometry B f d i).continuous

private theorem continuous_capSeamPair
    (B : RibbonBlueprint G)
    (f : B.rotationSystem.Face)
    (d : FaceDart B.rotationSystem f) :
    Continuous
      (fun t :
          CapMetricGluing.LegParam
            (RibbonBoundaryGeometry.capRadius B f) =>
        (rawCapTriangle B f d
            (CapMetricGluing.faceRightLeg B f d t),
          rawCapTriangle B f
            (CapCombinatorics.successor
              B.rotationSystem f d)
            (CapMetricGluing.faceLeftLeg B f
              (CapCombinatorics.successor
                B.rotationSystem f d) t))) := by
  apply Continuous.prodMk
  · exact (continuous_rawCapTriangle B f d).comp
      (CapMetricGluing.faceRightLeg_isometry B f d).continuous
  · exact
      (continuous_rawCapTriangle B f
        (CapCombinatorics.successor
          B.rotationSystem f d)).comp
        (CapMetricGluing.faceLeftLeg_isometry B f
          (CapCombinatorics.successor
            B.rotationSystem f d)).continuous

private theorem continuous_isolatedCapPair
    (B : RibbonBlueprint G)
    (v : IsolatedVertex G) (i : Fin 4) :
    Continuous
      (fun t : Set.Icc (0 : ℝ) 1 =>
        (rawSquare B v (squareSide i t),
          rawIsolatedCap B v (oppositeSquareSide i t))) := by
  apply Continuous.prodMk
  · exact (continuous_rawSquare B v).comp
      (squareSide_isometry i).continuous
  · exact (continuous_rawIsolatedCap B v).comp
      (oppositeSquareSide_isometry i).continuous

private theorem isCompact_squareBandGraph
    (B : RibbonBlueprint G) :
    IsCompact (squareBandGraph B) := by
  apply isCompact_iUnion
  intro d
  exact isCompact_range (continuous_squareBandPair B d)

private theorem isCompact_bandCapGraph
    (B : RibbonBlueprint G) :
    IsCompact (bandCapGraph B) := by
  apply isCompact_iUnion
  intro f
  apply isCompact_iUnion
  intro d
  exact isCompact_range (continuous_bandCapPair B f d)

private theorem isCompact_squareCapGraph
    (B : RibbonBlueprint G) :
    IsCompact (squareCapGraph B) := by
  apply isCompact_iUnion
  intro f
  apply isCompact_iUnion
  intro d
  apply isCompact_iUnion
  intro i
  exact isCompact_range (continuous_squareCapPair B f d i)

private theorem isCompact_capSeamGraph
    (B : RibbonBlueprint G) :
    IsCompact (capSeamGraph B) := by
  apply isCompact_iUnion
  intro f
  apply isCompact_iUnion
  intro d
  exact isCompact_range (continuous_capSeamPair B f d)

private theorem isCompact_isolatedCapGraph
    (B : RibbonBlueprint G) :
    IsCompact (isolatedCapGraph B) := by
  apply isCompact_iUnion
  intro v
  apply isCompact_iUnion
  intro i
  exact isCompact_range (continuous_isolatedCapPair B v i)

/-- The graph of the generating relation is the finite union of the five
displayed compact gluing families. -/
theorem elementaryGraph_eq
    (B : RibbonBlueprint G) :
    {p : RawCell B × RawCell B |
        ElementaryGlue B p.1 p.2} =
      squareBandGraph B ∪ bandCapGraph B ∪
        squareCapGraph B ∪ capSeamGraph B ∪
          isolatedCapGraph B := by
  ext p
  constructor
  · intro hp
    rcases p with ⟨x, y⟩
    change ElementaryGlue B x y at hp
    cases hp with
    | square_band d t =>
        apply Or.inl
        apply Or.inl
        apply Or.inl
        apply Or.inl
        exact Set.mem_iUnion.mpr ⟨d, ⟨t, rfl⟩⟩
    | band_cap f d t =>
        apply Or.inl
        apply Or.inl
        apply Or.inl
        apply Or.inr
        exact Set.mem_iUnion.mpr ⟨f,
          Set.mem_iUnion.mpr ⟨d, ⟨t, rfl⟩⟩⟩
    | square_cap f d i hi hpos t =>
        apply Or.inl
        apply Or.inl
        apply Or.inr
        refine Set.mem_iUnion.mpr ⟨f,
          Set.mem_iUnion.mpr ⟨d,
            Set.mem_iUnion.mpr ⟨⟨i, hi, hpos⟩, ?_⟩⟩⟩
        exact ⟨t, rfl⟩
    | cap_seam f d t =>
        apply Or.inl
        apply Or.inr
        exact Set.mem_iUnion.mpr ⟨f,
          Set.mem_iUnion.mpr ⟨d, ⟨t, rfl⟩⟩⟩
    | isolated_cap v i t =>
        apply Or.inr
        exact Set.mem_iUnion.mpr ⟨v,
          Set.mem_iUnion.mpr ⟨i, ⟨t, rfl⟩⟩⟩
  · intro hp
    rcases p with ⟨x, y⟩
    change ElementaryGlue B x y
    rcases hp with h | h
    · rcases h with h | h
      · rcases h with h | h
        · rcases h with h | h
          · simp only [squareBandGraph, Set.mem_iUnion,
              Set.mem_range] at h
            obtain ⟨d, t, h⟩ := h
            have hx := congrArg Prod.fst h
            have hy := congrArg Prod.snd h
            dsimp only at hx hy
            subst x
            subst y
            exact ElementaryGlue.square_band d t
          · simp only [bandCapGraph, Set.mem_iUnion,
              Set.mem_range] at h
            obtain ⟨f, d, t, h⟩ := h
            have hx := congrArg Prod.fst h
            have hy := congrArg Prod.snd h
            dsimp only at hx hy
            subst x
            subst y
            exact ElementaryGlue.band_cap f d t
        · simp only [squareCapGraph, Set.mem_iUnion,
            Set.mem_range] at h
          obtain ⟨f, d, i, t, h⟩ := h
          have hx := congrArg Prod.fst h
          have hy := congrArg Prod.snd h
          dsimp only at hx hy
          subst x
          subst y
          exact ElementaryGlue.square_cap f d i i.property.1
            i.property.2 t
      · simp only [capSeamGraph, Set.mem_iUnion,
          Set.mem_range] at h
        obtain ⟨f, d, t, h⟩ := h
        have hx := congrArg Prod.fst h
        have hy := congrArg Prod.snd h
        dsimp only at hx hy
        subst x
        subst y
        exact ElementaryGlue.cap_seam f d t
    · simp only [isolatedCapGraph, Set.mem_iUnion,
        Set.mem_range] at h
      obtain ⟨v, i, t, h⟩ := h
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      dsimp only at hx hy
      subst x
      subst y
      exact ElementaryGlue.isolated_cap v i t

/-- Every elementary boundary identification forms part of a closed
relation on the finite disjoint union of compact cells. -/
theorem isClosed_elementaryGraph
    (B : RibbonBlueprint G) :
    IsClosed {p : RawCell B × RawCell B |
      ElementaryGlue B p.1 p.2} := by
  rw [elementaryGraph_eq]
  exact
    ((((isCompact_squareBandGraph B).union
      (isCompact_bandCapGraph B)).union
      (isCompact_squareCapGraph B)).union
      (isCompact_capSeamGraph B)).union
      (isCompact_isolatedCapGraph B) |>.isClosed

/-- Once the finite boundary-incidence analysis supplies a uniform bound
on reduced gluing chains, Hausdorffness follows formally from compactness
and closedness.  This theorem records the exact remaining combinatorial
obligation, with no separation assumption on the quotient. -/
theorem t2Space_of_bounded_gluingChains
    (B : RibbonBlueprint G) (N : ℕ)
    (hbound :
      ∀ {x y : RawCell B},
        Relation.EqvGen (ElementaryGlue B) x y →
          ∃ n ≤ N,
            ClosedRelationQuotient.ExactPath
              (ElementaryGlue B) n x y) :
    T2Space (PolygonalSurface B) := by
  apply ClosedRelationQuotient.t2Space_quotient
    (SurfaceSetoid B)
  exact ClosedRelationQuotient.isClosed_eqvGen_of_bounded
    (isClosed_elementaryGraph B) N hbound

end PolygonalGlueClosed
end SdpBounds
