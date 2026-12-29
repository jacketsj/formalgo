import SdpBounds.Proofs.IsoscelesCapTriangle
import SdpBounds.Proofs.RibbonPlacement
import Mathlib.Topology.MetricSpace.Gluing

/-!
# Literal coordinate maps for gluing bands to vertex squares

For every dart, the common gluing parameter is the closed interval
`[0,width(e)]`.  It maps by translation to the reserved interval on the
bottom side of the incident unit square and to the corresponding short
side of the unit-long edge rectangle.  The target end is parameterized in
the reverse direction, which is the orientation-preserving ribbon gluing.
-/

namespace SdpBounds
namespace RibbonBandGluing

open Multigraph
open RibbonPlacement

variable {G : Multigraph}

/-- Closed metric interval used by one short-side attachment. -/
abbrev AttachmentParam (B : RibbonBlueprint G) (d : G.Dart) :=
  Set.Icc (0 : ℝ) (B.dartWidth d)

/-- Reserved interval on the incident vertex square, placed on its bottom
side. -/
noncomputable def squarePoint
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : AttachmentParam B d) : ℝ × ℝ :=
  (intervalStart B d + t, 0)

/-- Corresponding point of the edge rectangle.  The target end is reversed
so the two oriented surface charts glue compatibly. -/
noncomputable def bandPoint
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : AttachmentParam B d) : ℝ × ℝ :=
  if d.2 = false then
    (0, t)
  else
    (1, B.dartWidth d - t)

def InUnitSquare (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1

def InBandRectangle
    (B : RibbonBlueprint G) (e : G.Edge)
    (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 ∧
    0 ≤ p.2 ∧ p.2 ≤ B.width e

theorem squarePoint_mem
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : AttachmentParam B d) :
    InUnitSquare (squarePoint B d t) := by
  have hstart := intervalStart_nonneg B d
  have hend := interval_end_le_one B d
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have htw : (t : ℝ) ≤ B.dartWidth d := t.property.2
  unfold InUnitSquare squarePoint
  simp only [Prod.fst, Prod.snd]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> norm_num

theorem bandPoint_mem
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : AttachmentParam B d) :
    InBandRectangle B d.1 (bandPoint B d t) := by
  have ht0 : 0 ≤ (t : ℝ) := t.property.1
  have htw : (t : ℝ) ≤ B.dartWidth d := t.property.2
  have htw' : (t : ℝ) ≤ B.width d.1 := htw
  unfold InBandRectangle bandPoint RibbonBlueprint.dartWidth
  split_ifs with h
  · simp only [Prod.fst, Prod.snd]
    constructor
    · norm_num
    constructor
    · norm_num
    exact ⟨ht0, htw⟩
  · simp only [Prod.fst, Prod.snd]
    constructor
    · norm_num
    constructor
    · norm_num
    constructor <;> linarith

theorem squarePoint_injective
    (B : RibbonBlueprint G) (d : G.Dart) :
    Function.Injective (squarePoint B d) := by
  intro s t h
  apply Subtype.ext
  have hx := congrArg Prod.fst h
  dsimp only [squarePoint] at hx
  linarith

theorem bandPoint_injective
    (B : RibbonBlueprint G) (d : G.Dart) :
    Function.Injective (bandPoint B d) := by
  intro s t h
  apply Subtype.ext
  have hy := congrArg Prod.snd h
  unfold bandPoint at hy
  split_ifs at hy <;> dsimp at hy <;> linarith

/-- Translation into the square side preserves squared Euclidean
distance. -/
theorem sqLength_squarePoint
    (B : RibbonBlueprint G) (d : G.Dart)
    (s t : AttachmentParam B d) :
    IsoscelesCapTriangle.sqLength
        (squarePoint B d s) (squarePoint B d t) =
      ((s : ℝ) - t) ^ 2 := by
  unfold IsoscelesCapTriangle.sqLength squarePoint
  simp only [Prod.fst, Prod.snd, sub_self, zero_pow, add_zero]
  ring

/-- Both band-end parameterizations preserve the same squared Euclidean
distance, including the reversed target end. -/
theorem sqLength_bandPoint
    (B : RibbonBlueprint G) (d : G.Dart)
    (s t : AttachmentParam B d) :
    IsoscelesCapTriangle.sqLength
        (bandPoint B d s) (bandPoint B d t) =
      ((s : ℝ) - t) ^ 2 := by
  unfold IsoscelesCapTriangle.sqLength bandPoint
  split_ifs <;>
    simp only [Prod.fst, Prod.snd, sub_self, zero_pow, add_zero] <;>
    ring

theorem attachment_sqLength_agrees
    (B : RibbonBlueprint G) (d : G.Dart)
    (s t : AttachmentParam B d) :
    IsoscelesCapTriangle.sqLength
        (squarePoint B d s) (squarePoint B d t) =
      IsoscelesCapTriangle.sqLength
        (bandPoint B d s) (bandPoint B d t) := by
  rw [sqLength_squarePoint, sqLength_bandPoint]

/-! ## The actual metric quotient for one attachment -/

/-- The closed unit square, as a metric subspace of `ℝ × ℝ`. -/
abbrev UnitSquareCell :=
  {p : ℝ × ℝ // InUnitSquare p}

/-- The closed unit-long rectangle assigned to an edge. -/
abbrev BandRectangleCell
    (B : RibbonBlueprint G) (e : G.Edge) :=
  {p : ℝ × ℝ // InBandRectangle B e p}

theorem unitSquare_set_eq_Icc :
    {p : ℝ × ℝ | InUnitSquare p} =
      Set.Icc (0, 0) (1, 1) := by
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_Icc, Prod.mk_le_mk,
    Prod.fst, Prod.snd, InUnitSquare]
  aesop

theorem bandRectangle_set_eq_Icc
    (B : RibbonBlueprint G) (e : G.Edge) :
    {p : ℝ × ℝ | InBandRectangle B e p} =
      Set.Icc (0, 0) (1, B.width e) := by
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_Icc, Prod.mk_le_mk,
    Prod.fst, Prod.snd, InBandRectangle]
  aesop

instance unitSquareCellCompactSpace :
    CompactSpace UnitSquareCell := by
  unfold UnitSquareCell
  apply isCompact_iff_compactSpace.mp
  convert
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ
        Set.Icc (0 : ℝ) 1)) using 1
  ext p
  change
    (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ↔
      ((0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1))
  aesop

/-- A closed vertex square is connected. -/
instance unitSquareCellConnectedSpace :
    ConnectedSpace UnitSquareCell := by
  apply Subtype.connectedSpace
  constructor
  · exact ⟨(0, 0), le_rfl, zero_le_one,
      le_rfl, zero_le_one⟩
  · change IsPreconnected
      {p : ℝ × ℝ | InUnitSquare p}
    rw [show
      {p : ℝ × ℝ | InUnitSquare p} =
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_prod,
        Set.mem_Icc, InUnitSquare]
      aesop]
    exact isPreconnected_Icc.prod isPreconnected_Icc

instance bandRectangleCellCompactSpace
    (B : RibbonBlueprint G) (e : G.Edge) :
    CompactSpace (BandRectangleCell B e) := by
  unfold BandRectangleCell
  apply isCompact_iff_compactSpace.mp
  convert
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ
        Set.Icc (0 : ℝ) (B.width e))) using 1
  ext p
  change
    (0 ≤ p.1 ∧ p.1 ≤ 1 ∧
        0 ≤ p.2 ∧ p.2 ≤ B.width e) ↔
      ((0 ≤ p.1 ∧ p.1 ≤ 1) ∧
        (0 ≤ p.2 ∧ p.2 ≤ B.width e))
  aesop

/-- Every positive-width closed edge rectangle is connected. -/
instance bandRectangleCellConnectedSpace
    (B : RibbonBlueprint G) (e : G.Edge) :
    ConnectedSpace (BandRectangleCell B e) := by
  apply Subtype.connectedSpace
  constructor
  · exact ⟨(0, 0), le_rfl, zero_le_one,
      le_rfl, (B.width_pos e).le⟩
  · change IsPreconnected
      {p : ℝ × ℝ | InBandRectangle B e p}
    rw [show
      {p : ℝ × ℝ | InBandRectangle B e p} =
        Set.Icc (0 : ℝ) 1 ×ˢ
          Set.Icc (0 : ℝ) (B.width e) by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_prod,
        Set.mem_Icc, InBandRectangle]
      aesop]
    exact isPreconnected_Icc.prod isPreconnected_Icc

/-- The reserved square-side interval as a map into the closed square. -/
noncomputable def squareAttach
    (B : RibbonBlueprint G) (d : G.Dart) :
    AttachmentParam B d → UnitSquareCell :=
  fun t => ⟨squarePoint B d t, squarePoint_mem B d t⟩

/-- The corresponding short side as a map into the edge rectangle. -/
noncomputable def bandAttach
    (B : RibbonBlueprint G) (d : G.Dart) :
    AttachmentParam B d → BandRectangleCell B d.1 :=
  fun t => ⟨bandPoint B d t, bandPoint_mem B d t⟩

theorem dist_squarePoint
    (B : RibbonBlueprint G) (d : G.Dart)
    (s t : AttachmentParam B d) :
    dist (squarePoint B d s) (squarePoint B d t) =
      dist (s : ℝ) (t : ℝ) := by
  simp [squarePoint, Prod.dist_eq, Real.dist_eq]

theorem dist_bandPoint
    (B : RibbonBlueprint G) (d : G.Dart)
    (s t : AttachmentParam B d) :
    dist (bandPoint B d s) (bandPoint B d t) =
      dist (s : ℝ) (t : ℝ) := by
  unfold bandPoint
  split_ifs
  · change max |(0 : ℝ) - 0| |(s : ℝ) - t| = |(s : ℝ) - t|
    simp
  · change
      max |(1 : ℝ) - 1|
          |(B.dartWidth d - (s : ℝ)) - (B.dartWidth d - t)| =
        |(s : ℝ) - t|
    rw [show
      (B.dartWidth d - (s : ℝ)) - (B.dartWidth d - t) =
        (t : ℝ) - s by ring]
    simp [abs_sub_comm]

theorem isometry_squareAttach
    (B : RibbonBlueprint G) (d : G.Dart) :
    Isometry (squareAttach B d) := by
  apply Isometry.of_dist_eq
  intro s t
  exact dist_squarePoint B d s t

theorem isometry_bandAttach
    (B : RibbonBlueprint G) (d : G.Dart) :
    Isometry (bandAttach B d) := by
  apply Isometry.of_dist_eq
  intro s t
  exact dist_bandPoint B d s t

noncomputable local instance attachmentParamNonempty
    (B : RibbonBlueprint G) (d : G.Dart) :
    Nonempty (AttachmentParam B d) :=
  Set.nonempty_Icc_subtype (B.width_pos d.1).le

/-- The literal metric-space gluing of one edge rectangle to one incident
vertex square.  This is a quotient, not merely an equality of boundary
lengths. -/
abbrev SingleAttachment
    (B : RibbonBlueprint G) (d : G.Dart) :=
  Metric.GlueSpace (isometry_squareAttach B d) (isometry_bandAttach B d)

/-- Canonical inclusion of the square in the one-attachment quotient. -/
noncomputable def squareToSingleAttachment
    (B : RibbonBlueprint G) (d : G.Dart) :
    UnitSquareCell → SingleAttachment B d :=
  Metric.toGlueL (isometry_squareAttach B d) (isometry_bandAttach B d)

/-- Canonical inclusion of the band rectangle in the one-attachment
quotient. -/
noncomputable def bandToSingleAttachment
    (B : RibbonBlueprint G) (d : G.Dart) :
    BandRectangleCell B d.1 → SingleAttachment B d :=
  Metric.toGlueR (isometry_squareAttach B d) (isometry_bandAttach B d)

theorem squareToSingleAttachment_isometry
    (B : RibbonBlueprint G) (d : G.Dart) :
    Isometry (squareToSingleAttachment B d) :=
  Metric.toGlueL_isometry
    (isometry_squareAttach B d) (isometry_bandAttach B d)

theorem bandToSingleAttachment_isometry
    (B : RibbonBlueprint G) (d : G.Dart) :
    Isometry (bandToSingleAttachment B d) :=
  Metric.toGlueR_isometry
    (isometry_squareAttach B d) (isometry_bandAttach B d)

/-- The two canonical inclusions identify precisely the prescribed
parameterized boundary points. -/
theorem attachment_commutes
    (B : RibbonBlueprint G) (d : G.Dart) :
    squareToSingleAttachment B d ∘ squareAttach B d =
      bandToSingleAttachment B d ∘ bandAttach B d :=
  Metric.toGlue_commute
    (isometry_squareAttach B d) (isometry_bandAttach B d)

theorem attachment_point_eq
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : AttachmentParam B d) :
    squareToSingleAttachment B d (squareAttach B d t) =
      bandToSingleAttachment B d (bandAttach B d t) :=
  congrFun (attachment_commutes B d) t

/-- Every point of the quotient comes from one of its two closed cells. -/
theorem range_square_union_range_band
    (B : RibbonBlueprint G) (d : G.Dart) :
    Set.range (squareToSingleAttachment B d) ∪
        Set.range (bandToSingleAttachment B d) =
      Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  induction z using Quotient.inductionOn with
  | _ z =>
      cases z with
      | inl x =>
          exact Or.inl ⟨x, rfl⟩
      | inr y =>
          exact Or.inr ⟨y, rfl⟩

/-- The literal one-attachment quotient is compact.  This is proved from
the two compact cell images, rather than postulated as a property of the
gluing construction. -/
theorem isCompact_singleAttachment_univ
    (B : RibbonBlueprint G) (d : G.Dart) :
    IsCompact (Set.univ : Set (SingleAttachment B d)) := by
  rw [← range_square_union_range_band B d]
  simpa only [Set.image_univ] using
    (isCompact_univ.image
      (squareToSingleAttachment_isometry B d).continuous).union
    (isCompact_univ.image
      (bandToSingleAttachment_isometry B d).continuous)

noncomputable instance singleAttachmentCompactSpace
    (B : RibbonBlueprint G) (d : G.Dart) :
    CompactSpace (SingleAttachment B d) :=
  isCompact_univ_iff.mp (isCompact_singleAttachment_univ B d)

end RibbonBandGluing
end SdpBounds
