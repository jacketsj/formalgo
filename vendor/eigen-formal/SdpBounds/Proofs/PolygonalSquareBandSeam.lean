import SdpBounds.Proofs.PolygonalGlueBounded
import SdpBounds.Proofs.PolygonalPlanarCoordinates
import Mathlib.Topology.Piecewise

/-!
# A literal Euclidean chart across a square--band seam

This file starts the non-vertex part of the natural polygonal atlas.  An
interior point of a square--band attachment has a neighborhood obtained by
putting the square on the positive side of a real coordinate axis and the
band on the negative side.  The two formulas agree after passage to the
polygonal quotient, exactly because of the prescribed gluing equation.

The construction is deliberately made on one fixed open set, rather than
asserting abstractly that a glued side has a collar.
-/

namespace SdpBounds
namespace PolygonalSquareBandSeam

open Multigraph
open PolygonalSurfaceQuotient
open RibbonPlacement

variable {G : Multigraph}

/-- The open real-coordinate rectangle used across one square--band seam.
The first coordinate is arclength along the attachment and the second is
signed depth: positive in the square and negative in the band. -/
abbrev SeamDomain (B : RibbonBlueprint G) (d : G.Dart) :=
  {p : ℝ × ℝ //
    0 < p.1 ∧ p.1 < B.dartWidth d ∧
      -1 < p.2 ∧ p.2 < 1}

theorem isOpen_seamDomain
    (B : RibbonBlueprint G) (d : G.Dart) :
    IsOpen {p : ℝ × ℝ |
      0 < p.1 ∧ p.1 < B.dartWidth d ∧
        -1 < p.2 ∧ p.2 < 1} := by
  have h₁ : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have h₂ : IsOpen {p : ℝ × ℝ | p.1 < B.dartWidth d} :=
    isOpen_lt continuous_fst continuous_const
  have h₃ : IsOpen {p : ℝ × ℝ | (-1 : ℝ) < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have h₄ : IsOpen {p : ℝ × ℝ | p.2 < (1 : ℝ)} :=
    isOpen_lt continuous_snd continuous_const
  simpa only [Set.setOf_and] using
    h₁.inter (h₂.inter (h₃.inter h₄))

private theorem squareNear_mem
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : SeamDomain B d) :
    RibbonBandGluing.InUnitSquare
      (intervalStart B d + p.1.1, max p.1.2 0) := by
  have hstart := intervalStart_nonneg B d
  have hend := interval_end_le_one B d
  have ht0 : 0 ≤ p.1.1 := p.2.1.le
  have htw : p.1.1 ≤ B.dartWidth d := p.2.2.1.le
  have hs1 : p.1.2 < 1 := p.2.2.2.2
  unfold RibbonBandGluing.InUnitSquare
  dsimp only
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · exact le_max_right _ _
  · exact max_le hs1.le (by norm_num)

/-- The square-side representative, with negative signed depth clamped to
the common seam. -/
noncomputable def squareNear
    (B : RibbonBlueprint G) (d : G.Dart) :
    SeamDomain B d → RibbonBandGluing.UnitSquareCell :=
  fun p =>
    ⟨(intervalStart B d + p.1.1, max p.1.2 0),
      squareNear_mem B d p⟩

theorem continuous_squareNear
    (B : RibbonBlueprint G) (d : G.Dart) :
    Continuous (squareNear B d) := by
  exact Continuous.subtype_mk (by fun_prop) _

private theorem bandNear_mem
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : SeamDomain B d) :
    RibbonBandGluing.InBandRectangle B d.1
      (if d.2 = false then
        (max (-p.1.2) 0, p.1.1)
      else
        (1 - max (-p.1.2) 0, B.dartWidth d - p.1.1)) := by
  have ht0 : 0 ≤ p.1.1 := p.2.1.le
  have htw : p.1.1 ≤ B.dartWidth d := p.2.2.1.le
  have hsneg : -p.1.2 < 1 := by linarith [p.2.2.2.1]
  have hdepth0 : 0 ≤ max (-p.1.2) 0 := le_max_right _ _
  have hdepth1 : max (-p.1.2) 0 ≤ 1 :=
    max_le hsneg.le (by norm_num)
  unfold RibbonBandGluing.InBandRectangle
  split_ifs
  · dsimp only
    exact ⟨hdepth0, hdepth1, ht0, htw⟩
  · dsimp only
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    · simpa only [RibbonBlueprint.dartWidth]
        using (sub_le_self (B.width d.1) ht0)

/-- The band-side representative, with positive signed depth clamped to
the common seam.  The target end uses the reversed transverse coordinate
from the literal ribbon gluing. -/
noncomputable def bandNear
    (B : RibbonBlueprint G) (d : G.Dart) :
    SeamDomain B d → RibbonBandGluing.BandRectangleCell B d.1 :=
  fun p =>
    ⟨if d.2 = false then
        (max (-p.1.2) 0, p.1.1)
      else
        (1 - max (-p.1.2) 0, B.dartWidth d - p.1.1),
      bandNear_mem B d p⟩

theorem continuous_bandNear
    (B : RibbonBlueprint G) (d : G.Dart) :
    Continuous (bandNear B d) := by
  rcases d with ⟨e, b⟩
  cases b
  · apply Continuous.subtype_mk
    simp only [bandNear, Bool.false_eq, if_pos]
    fun_prop
  · apply Continuous.subtype_mk
    simp only [bandNear, Bool.true_eq_false, if_false]
    fun_prop

/-- At signed depth zero, the two representatives are precisely the two
points identified by the square--band generating gluing. -/
theorem quotient_squareNear_eq_bandNear
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : SeamDomain B d) (hp : p.1.2 = 0) :
    squareMap B (G.dartVertex d) (squareNear B d p) =
      bandMap B d.1 (bandNear B d p) := by
  let t : RibbonBandGluing.AttachmentParam B d :=
    ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩
  have hsquare :
      squareNear B d p = RibbonBandGluing.squareAttach B d t := by
    apply Subtype.ext
    simp [squareNear, RibbonBandGluing.squareAttach,
      RibbonBandGluing.squarePoint, t, hp]
  have hband :
      bandNear B d p = RibbonBandGluing.bandAttach B d t := by
    apply Subtype.ext
    by_cases hd : d.2 = false
    · simp [bandNear, RibbonBandGluing.bandAttach,
        RibbonBandGluing.bandPoint, t, hp, hd]
    · simp [bandNear, RibbonBandGluing.bandAttach,
        RibbonBandGluing.bandPoint, t, hp, hd]
  rw [hsquare, hband]
  exact square_band_eq B d t

/-- The actual map from the signed Euclidean seam rectangle to the full
polygonal quotient. -/
noncomputable def seamMap
    (B : RibbonBlueprint G) (d : G.Dart) :
    SeamDomain B d → PolygonalSurface B :=
  fun p =>
    if 0 ≤ p.1.2 then
      squareMap B (G.dartVertex d) (squareNear B d p)
    else
      bandMap B d.1 (bandNear B d p)

theorem continuous_seamMap
    (B : RibbonBlueprint G) (d : G.Dart) :
    Continuous (seamMap B d) := by
  unfold seamMap
  apply Continuous.if_le
  · exact (continuous_squareMap B (G.dartVertex d)).comp
      (continuous_squareNear B d)
  · exact (continuous_bandMap B d.1).comp
      (continuous_bandNear B d)
  · exact continuous_const
  · fun_prop
  · intro p hp
    exact quotient_squareNear_eq_bandNear B d p hp.symm

private theorem no_symmStep_rawSquare_rawSquare
    (B : RibbonBlueprint G)
    {v w : G.Vertex}
    {p q : RibbonBandGluing.UnitSquareCell} :
    ¬ClosedRelationQuotient.SymmStep
      (ElementaryGlue B) (rawSquare B v p) (rawSquare B w q) := by
  rintro (h | h) <;> cases h <;>
    simp [rawSquare, rawBand, rawCapTriangle, rawIsolatedCap] at *

theorem bandNear_open_of_neg
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : SeamDomain B d) (hp : ¬0 ≤ p.1.2) :
    PolygonalSurfaceInteriors.InOpenBandRectangle B d.1
      (bandNear B d p) := by
  have hs0 : p.1.2 < 0 := lt_of_not_ge hp
  have hsneg0 : 0 < -p.1.2 := by linarith
  have hsneg1 : -p.1.2 < 1 := by linarith [p.2.2.2.1]
  have ht0 : 0 < p.1.1 := p.2.1
  have htw : p.1.1 < B.dartWidth d := p.2.2.1
  rcases d with ⟨e, b⟩
  cases b
  · simpa [bandNear, PolygonalSurfaceInteriors.InOpenBandRectangle,
      max_eq_left hsneg0.le] using
      (show 0 < -p.1.2 ∧ -p.1.2 < 1 ∧
          0 < p.1.1 ∧ p.1.1 < B.width e by
        simpa only [RibbonBlueprint.dartWidth] using
          ⟨hsneg0, hsneg1, ht0, htw⟩)
  · have hx0 : 0 < 1 - -p.1.2 := by linarith
    have hx1 : 1 - -p.1.2 < 1 := by linarith
    change
      0 < 1 - max (-p.1.2) 0 ∧
        1 - max (-p.1.2) 0 < 1 ∧
        0 < B.dartWidth (e, true) - p.1.1 ∧
        B.dartWidth (e, true) - p.1.1 < B.width e
    rw [max_eq_left hsneg0.le]
    refine ⟨hx0, hx1, sub_pos.mpr htw, ?_⟩
    simp only [RibbonBlueprint.dartWidth]
    linarith

private theorem seam_eq_of_squareNear_eq
    (B : RibbonBlueprint G) (d : G.Dart)
    {p q : SeamDomain B d}
    (hp : 0 ≤ p.1.2) (hq : 0 ≤ q.1.2)
    (h : squareNear B d p = squareNear B d q) :
    p = q := by
  apply Subtype.ext
  apply Prod.ext
  · have hx := congrArg (fun z => z.1.1) h
    simpa [squareNear] using hx
  · have hy := congrArg (fun z => z.1.2) h
    simpa [squareNear, max_eq_left hp, max_eq_left hq] using hy

private theorem seam_eq_of_bandNear_eq
    (B : RibbonBlueprint G) (d : G.Dart)
    {p q : SeamDomain B d}
    (hp : ¬0 ≤ p.1.2) (hq : ¬0 ≤ q.1.2)
    (h : bandNear B d p = bandNear B d q) :
    p = q := by
  have hp0 : 0 ≤ -p.1.2 := by linarith [lt_of_not_ge hp]
  have hq0 : 0 ≤ -q.1.2 := by linarith [lt_of_not_ge hq]
  apply Subtype.ext
  apply Prod.ext
  · rcases d with ⟨e, b⟩
    cases b
    · have hy := congrArg (fun z => z.1.2) h
      simpa [bandNear] using hy
    · have hy := congrArg (fun z => z.1.2) h
      simp only [bandNear, Bool.true_eq_false, if_false] at hy
      linarith
  · rcases d with ⟨e, b⟩
    cases b
    · have hx := congrArg (fun z => z.1.1) h
      simp only [bandNear, Bool.false_eq, if_pos,
        max_eq_left hp0, max_eq_left hq0] at hx
      linarith
    · have hx := congrArg (fun z => z.1.1) h
      simp only [bandNear, Bool.true_eq_false, if_false,
        max_eq_left hp0, max_eq_left hq0] at hx
      linarith

/-- The only possible failure of injectivity of the signed seam
parameterization lies over the finite polygon-vertex saturation.  Away from
it, the complete equivalence closure reduces to equality or the unique
opposite side, so two square-side representatives cannot be identified
unless their signed coordinates agree. -/
theorem seamMap_injective_of_offExceptional
    (B : RibbonBlueprint G) (d : G.Dart)
    {p q : SeamDomain B d}
    (hpExc :
      rawSquare B (G.dartVertex d) (squareNear B d p) ∉
        PolygonalGlueBounded.glueExceptionalSet B)
    (hqExc :
      rawSquare B (G.dartVertex d) (squareNear B d q) ∉
        PolygonalGlueBounded.glueExceptionalSet B)
    (h : seamMap B d p = seamMap B d q) :
    p = q := by
  by_cases hp : 0 ≤ p.1.2
  · by_cases hq : 0 ≤ q.1.2
    · have hquot :
          quotientMap B
              (rawSquare B (G.dartVertex d) (squareNear B d p)) =
            quotientMap B
              (rawSquare B (G.dartVertex d) (squareNear B d q)) := by
        simpa [seamMap, hp, hq, squareMap] using h
      have heqv :
          Relation.EqvGen (ElementaryGlue B)
            (rawSquare B (G.dartVertex d) (squareNear B d p))
            (rawSquare B (G.dartVertex d) (squareNear B d q)) :=
        Quotient.exact hquot
      rcases
          PolygonalGlueBounded.eq_or_symmStep_of_eqvGen_off_exceptional
            B heqv hpExc with heq | hstep
      · have hsquare : squareNear B d p = squareNear B d q := by
          have hsigma := Sum.inl.inj heq
          simpa using congrArg Sigma.snd hsigma
        exact seam_eq_of_squareNear_eq B d hp hq hsquare
      · exact False.elim
          (no_symmStep_rawSquare_rawSquare B hstep)
    · have hqOpen := bandNear_open_of_neg B d q hq
      have hquot :
          quotientMap B
              (rawBand B d.1 (bandNear B d q)) =
            quotientMap B
              (rawSquare B (G.dartVertex d) (squareNear B d p)) := by
        simpa [seamMap, hp, hq, squareMap, bandMap] using h.symm
      have heqv :
          Relation.EqvGen (ElementaryGlue B)
            (rawBand B d.1 (bandNear B d q))
            (rawSquare B (G.dartVertex d) (squareNear B d p)) :=
        Quotient.exact hquot
      have hraw :=
        PolygonalSurfaceInteriors.eq_of_eqvGen_openBand
          B d.1 (bandNear B d q) hqOpen heqv
      simp [rawSquare, rawBand] at hraw
  · by_cases hq : 0 ≤ q.1.2
    · have hpOpen := bandNear_open_of_neg B d p hp
      have hquot :
          quotientMap B
              (rawBand B d.1 (bandNear B d p)) =
            quotientMap B
              (rawSquare B (G.dartVertex d) (squareNear B d q)) := by
        simpa [seamMap, hp, hq, squareMap, bandMap] using h
      have heqv :
          Relation.EqvGen (ElementaryGlue B)
            (rawBand B d.1 (bandNear B d p))
            (rawSquare B (G.dartVertex d) (squareNear B d q)) :=
        Quotient.exact hquot
      have hraw :=
        PolygonalSurfaceInteriors.eq_of_eqvGen_openBand
          B d.1 (bandNear B d p) hpOpen heqv
      simp [rawSquare, rawBand] at hraw
    · have hpOpen := bandNear_open_of_neg B d p hp
      have hband :
          bandNear B d p = bandNear B d q := by
        apply PolygonalSurfaceInteriors.bandMap_injective_on_open
          B d.1 hpOpen
        simpa [seamMap, hp, hq] using h
      exact seam_eq_of_bandNear_eq B d hp hq hband

/-- The signed seam domain with exactly the finite cone-point saturation
removed. -/
abbrev OffExceptionalDomain
    (B : RibbonBlueprint G) (d : G.Dart) :=
  {p : SeamDomain B d //
    rawSquare B (G.dartVertex d) (squareNear B d p) ∉
      PolygonalGlueBounded.glueExceptionalSet B}

private theorem continuous_rawSquareNear
    (B : RibbonBlueprint G) (d : G.Dart) :
    Continuous
      (fun p : SeamDomain B d =>
        rawSquare B (G.dartVertex d) (squareNear B d p)) := by
  exact continuous_inl.comp
    (continuous_sigmaMk.comp (continuous_squareNear B d))

theorem isOpen_offExceptional
    (B : RibbonBlueprint G) (d : G.Dart) :
    IsOpen
      {p : SeamDomain B d |
        rawSquare B (G.dartVertex d) (squareNear B d p) ∉
          PolygonalGlueBounded.glueExceptionalSet B} := by
  exact
    ((PolygonalGlueBounded.glueExceptionalSet_finite B).isClosed.preimage
      (continuous_rawSquareNear B d)).isOpen_compl

/-- Restriction of the seam map to its non-cone part. -/
noncomputable def offExceptionalMap
    (B : RibbonBlueprint G) (d : G.Dart) :
    OffExceptionalDomain B d → PolygonalSurface B :=
  fun p => seamMap B d p.1

theorem continuous_offExceptionalMap
    (B : RibbonBlueprint G) (d : G.Dart) :
    Continuous (offExceptionalMap B d) :=
  (continuous_seamMap B d).comp continuous_subtype_val

theorem injective_offExceptionalMap
    (B : RibbonBlueprint G) (d : G.Dart) :
    Function.Injective (offExceptionalMap B d) := by
  intro p q h
  apply Subtype.ext
  exact seamMap_injective_of_offExceptional B d p.2 q.2 h

/-- Standard complex signed coordinates on the non-cone seam domain. -/
noncomputable def offExceptionalCoord
    (B : RibbonBlueprint G) (d : G.Dart) :
    OffExceptionalDomain B d → ℂ :=
  fun p => Complex.equivRealProdCLM.symm p.1.1

theorem offExceptionalCoord_isOpenEmbedding
    (B : RibbonBlueprint G) (d : G.Dart) :
    Topology.IsOpenEmbedding (offExceptionalCoord B d) := by
  have h₁ :
      Topology.IsOpenEmbedding
        (Subtype.val :
          OffExceptionalDomain B d → SeamDomain B d) :=
    (isOpen_offExceptional B d).isOpenEmbedding_subtypeVal
  have h₂ :
      Topology.IsOpenEmbedding
        (Subtype.val : SeamDomain B d → ℝ × ℝ) :=
    (isOpen_seamDomain B d).isOpenEmbedding_subtypeVal
  exact
    Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp
      (h₂.comp h₁)

/-! ## Openness in the polygonal quotient -/

/-- The underlying real coordinate of the nonexceptional seam chart. -/
def offExceptionalReal
    (B : RibbonBlueprint G) (d : G.Dart) :
    OffExceptionalDomain B d → ℝ × ℝ :=
  fun p => p.1.1

theorem offExceptionalReal_isOpenEmbedding
    (B : RibbonBlueprint G) (d : G.Dart) :
    Topology.IsOpenEmbedding (offExceptionalReal B d) := by
  have h₁ :
      Topology.IsOpenEmbedding
        (Subtype.val :
          OffExceptionalDomain B d → SeamDomain B d) :=
    (isOpen_offExceptional B d).isOpenEmbedding_subtypeVal
  have h₂ :
      Topology.IsOpenEmbedding
        (Subtype.val : SeamDomain B d → ℝ × ℝ) :=
    (isOpen_seamDomain B d).isOpenEmbedding_subtypeVal
  exact h₂.comp h₁

/-- The ordinary open real set corresponding to a subset of the seam
parameter space. -/
def realImage
    (B : RibbonBlueprint G) (d : G.Dart)
    (s : Set (OffExceptionalDomain B d)) : Set (ℝ × ℝ) :=
  offExceptionalReal B d '' s

theorem isOpen_realImage
    (B : RibbonBlueprint G) (d : G.Dart)
    {s : Set (OffExceptionalDomain B d)} (hs : IsOpen s) :
    IsOpen (realImage B d s) :=
  (offExceptionalReal_isOpenEmbedding B d).isOpenMap s hs

/-- The part of the closed square belonging to a signed seam set.  Its
coordinate formula is meaningful on the closed square itself, so a set
open in signed coordinates pulls back to a relatively open set even along
the attached boundary. -/
def squareCollarSet
    (B : RibbonBlueprint G) (d : G.Dart)
    (s : Set (OffExceptionalDomain B d)) :
    Set RibbonBandGluing.UnitSquareCell :=
  {q | (q.1.1 - intervalStart B d, q.1.2) ∈ realImage B d s}

theorem isOpen_squareCollarSet
    (B : RibbonBlueprint G) (d : G.Dart)
    {s : Set (OffExceptionalDomain B d)} (hs : IsOpen s) :
    IsOpen (squareCollarSet B d s) := by
  exact (isOpen_realImage B d hs).preimage (by fun_prop)

/-- The signed seam coordinate read from the band rectangle. -/
noncomputable def bandSignedCoord
    (B : RibbonBlueprint G) (d : G.Dart)
    (q : RibbonBandGluing.BandRectangleCell B d.1) :
    ℝ × ℝ :=
  if d.2 = false then
    (q.1.2, -q.1.1)
  else
    (B.dartWidth d - q.1.2, q.1.1 - 1)

theorem continuous_bandSignedCoord
    (B : RibbonBlueprint G) (d : G.Dart) :
    Continuous (bandSignedCoord B d) := by
  rcases d with ⟨e, b⟩
  cases b
  · change Continuous
      (fun q : RibbonBandGluing.BandRectangleCell B e =>
        (q.1.2, -q.1.1))
    fun_prop
  · change Continuous
      (fun q : RibbonBandGluing.BandRectangleCell B e =>
        (B.width e - q.1.2, q.1.1 - 1))
    fun_prop

/-- The part of the closed band rectangle belonging to a signed seam set. -/
def bandCollarSet
    (B : RibbonBlueprint G) (d : G.Dart)
    (s : Set (OffExceptionalDomain B d)) :
    Set (RibbonBandGluing.BandRectangleCell B d.1) :=
  {q | bandSignedCoord B d q ∈ realImage B d s}

theorem isOpen_bandCollarSet
    (B : RibbonBlueprint G) (d : G.Dart)
    {s : Set (OffExceptionalDomain B d)} (hs : IsOpen s) :
    IsOpen (bandCollarSet B d s) :=
  (isOpen_realImage B d hs).preimage
    (continuous_bandSignedCoord B d)

/-- Fixed-cell inclusions into the raw finite disjoint union are open
embeddings, including at the relative boundary of a closed cell. -/
theorem rawSquareFixed_isOpenEmbedding
    (B : RibbonBlueprint G) (v : G.Vertex) :
    Topology.IsOpenEmbedding (rawSquare B v) := by
  exact Topology.IsOpenEmbedding.inl.comp
    Topology.IsOpenEmbedding.sigmaMk

theorem rawBandFixed_isOpenEmbedding
    (B : RibbonBlueprint G) (e : G.Edge) :
    Topology.IsOpenEmbedding (rawBand B e) := by
  exact Topology.IsOpenEmbedding.inr.comp
    (Topology.IsOpenEmbedding.inl.comp
      Topology.IsOpenEmbedding.sigmaMk)

/-- The complete raw saturation candidate for an open signed seam set. -/
def rawSeamSet
    (B : RibbonBlueprint G) (d : G.Dart)
    (s : Set (OffExceptionalDomain B d)) : Set (RawCell B) :=
  rawSquare B (G.dartVertex d) '' squareCollarSet B d s ∪
    rawBand B d.1 '' bandCollarSet B d s

theorem isOpen_rawSeamSet
    (B : RibbonBlueprint G) (d : G.Dart)
    {s : Set (OffExceptionalDomain B d)} (hs : IsOpen s) :
    IsOpen (rawSeamSet B d s) := by
  exact
    ((rawSquareFixed_isOpenEmbedding B (G.dartVertex d)).isOpenMap
      _ (isOpen_squareCollarSet B d hs)).union
    ((rawBandFixed_isOpenEmbedding B d.1).isOpenMap
      _ (isOpen_bandCollarSet B d hs))

theorem squareNear_mem_squareCollarSet
    (B : RibbonBlueprint G) (d : G.Dart)
    {s : Set (OffExceptionalDomain B d)}
    (p : OffExceptionalDomain B d) (hp : p ∈ s)
    (hdepth : 0 ≤ p.1.1.2) :
    squareNear B d p.1 ∈ squareCollarSet B d s := by
  change
    ((squareNear B d p.1).1.1 - intervalStart B d,
        (squareNear B d p.1).1.2) ∈
      offExceptionalReal B d '' s
  refine ⟨p, hp, ?_⟩
  apply Prod.ext <;>
    simp [offExceptionalReal, squareNear, max_eq_left hdepth]

theorem bandNear_mem_bandCollarSet
    (B : RibbonBlueprint G) (d : G.Dart)
    {s : Set (OffExceptionalDomain B d)}
    (p : OffExceptionalDomain B d) (hp : p ∈ s)
    (hdepth : p.1.1.2 ≤ 0) :
    bandNear B d p.1 ∈ bandCollarSet B d s := by
  change
    bandSignedCoord B d (bandNear B d p.1) ∈
      offExceptionalReal B d '' s
  refine ⟨p, hp, ?_⟩
  rcases d with ⟨e, b⟩
  cases b
  · apply Prod.ext <;>
      simp [offExceptionalReal, bandSignedCoord, bandNear,
        max_eq_left (by linarith : 0 ≤ -p.1.1.2)]
  · apply Prod.ext <;>
      simp [offExceptionalReal, bandSignedCoord, bandNear,
        max_eq_left (by linarith : 0 ≤ -p.1.1.2)]

/-- A square point belongs to the raw square half of a seam set precisely
when it is the positive-side representative of a parameter in that set. -/
theorem mem_squareCollarSet_iff
    (B : RibbonBlueprint G) (d : G.Dart)
    {s : Set (OffExceptionalDomain B d)}
    (q : RibbonBandGluing.UnitSquareCell) :
    q ∈ squareCollarSet B d s ↔
      ∃ p : OffExceptionalDomain B d,
        p ∈ s ∧ 0 ≤ p.1.1.2 ∧ squareNear B d p.1 = q := by
  constructor
  · rintro ⟨p, hp, hcoord⟩
    have hx := congrArg Prod.fst hcoord
    have hy := congrArg Prod.snd hcoord
    simp only [offExceptionalReal] at hx hy
    have hdepth : 0 ≤ p.1.1.2 := by
      rw [hy]
      exact q.2.2.2.1
    refine ⟨p, hp, hdepth, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change intervalStart B d + p.1.1.1 = q.1.1
      change p.1.1.1 =
        q.1.1 - intervalStart B d at hx
      linarith
    · change max p.1.1.2 0 = q.1.2
      rw [max_eq_left hdepth]
      change p.1.1.2 = q.1.2 at hy
      exact hy
  · rintro ⟨p, hp, hdepth, rfl⟩
    exact squareNear_mem_squareCollarSet B d p hp hdepth

/-- A band point belongs to the raw band half of a seam set precisely when
it is the nonpositive-side representative of a parameter in that set. -/
theorem mem_bandCollarSet_iff
    (B : RibbonBlueprint G) (d : G.Dart)
    {s : Set (OffExceptionalDomain B d)}
    (q : RibbonBandGluing.BandRectangleCell B d.1) :
    q ∈ bandCollarSet B d s ↔
      ∃ p : OffExceptionalDomain B d,
        p ∈ s ∧ p.1.1.2 ≤ 0 ∧ bandNear B d p.1 = q := by
  constructor
  · rintro ⟨p, hp, hcoord⟩
    rcases d with ⟨e, b⟩
    cases b
    · have hx := congrArg Prod.fst hcoord
      have hy := congrArg Prod.snd hcoord
      simp only [offExceptionalReal, bandSignedCoord,
        Bool.false_eq, if_pos] at hx hy
      have hdepth : p.1.1.2 ≤ 0 := by
        have hq0 : 0 ≤ q.1.1 := q.2.1
        linarith
      refine ⟨p, hp, hdepth, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change max (-p.1.1.2) 0 = q.1.1
        rw [max_eq_left (by linarith : 0 ≤ -p.1.1.2)]
        linarith
      · change p.1.1.1 = q.1.2
        exact hx
    · have hx := congrArg Prod.fst hcoord
      have hy := congrArg Prod.snd hcoord
      simp only [offExceptionalReal, bandSignedCoord,
        Bool.true_eq_false, if_false,
        RibbonBlueprint.dartWidth] at hx hy
      have hdepth : p.1.1.2 ≤ 0 := by
        have hq1 : q.1.1 ≤ 1 := q.2.2.1
        linarith
      refine ⟨p, hp, hdepth, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change 1 - max (-p.1.1.2) 0 = q.1.1
        rw [max_eq_left (by linarith : 0 ≤ -p.1.1.2)]
        linarith
      · change B.width e - p.1.1.1 = q.1.2
        linarith
  · rintro ⟨p, hp, hdepth, rfl⟩
    exact bandNear_mem_bandCollarSet B d p hp hdepth

theorem squareNear_open_of_pos
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : SeamDomain B d) (hp : 0 < p.1.2) :
    PolygonalSurfaceInteriors.InOpenUnitSquare
      (squareNear B d p) := by
  have hstart := intervalStart_nonneg B d
  have hend := interval_end_le_one B d
  have ht0 := p.2.1
  have htw := p.2.2.1
  have hp1 := p.2.2.2.2
  unfold PolygonalSurfaceInteriors.InOpenUnitSquare
  change
    0 < intervalStart B d + p.1.1 ∧
      intervalStart B d + p.1.1 < 1 ∧
      0 < max p.1.2 0 ∧ max p.1.2 0 < 1
  rw [max_eq_left hp.le]
  constructor
  · linarith
  constructor
  · linarith
  · exact ⟨hp, hp1⟩

/-- On the square half of the collar, the ordinary cell coordinate is the
signed seam coordinate translated by the attachment start. -/
theorem openUnitSquareCoord_squareNear_of_pos
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : SeamDomain B d) (hp : 0 < p.1.2) :
    PolygonalPlanarCoordinates.openUnitSquareCoord
        ⟨squareNear B d p, squareNear_open_of_pos B d p hp⟩ =
      (RibbonPlacement.intervalStart B d : ℂ) +
        Complex.equivRealProdCLM.symm p.1 := by
  apply Complex.ext
  · simp [PolygonalPlanarCoordinates.openUnitSquareCoord, squareNear]
  · simp [PolygonalPlanarCoordinates.openUnitSquareCoord, squareNear,
      max_eq_left hp.le]

/-- On the band half of the collar, the ordinary band coordinate is a
complex-affine function of the signed seam coordinate. -/
theorem openBandCoord_bandNear_of_neg
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : SeamDomain B d) (hp : ¬0 ≤ p.1.2) :
    PolygonalPlanarCoordinates.openBandCoord B d.1
        ⟨bandNear B d p, bandNear_open_of_neg B d p hp⟩ =
      if d.2 = false then
        Complex.I * Complex.equivRealProdCLM.symm p.1
      else
        (1 + Complex.I * B.dartWidth d) -
          Complex.I * Complex.equivRealProdCLM.symm p.1 := by
  have hs : p.1.2 < 0 := lt_of_not_ge hp
  rcases d with ⟨e, b⟩
  cases b
  · apply Complex.ext <;>
      simp [PolygonalPlanarCoordinates.openBandCoord, bandNear,
        max_eq_left (by linarith : 0 ≤ -p.1.2)]
  · apply Complex.ext <;>
      simp [PolygonalPlanarCoordinates.openBandCoord, bandNear,
        RibbonBlueprint.dartWidth,
        max_eq_left (by linarith : 0 ≤ -p.1.2)] <;>
      ring

theorem zero_raw_representatives
    (B : RibbonBlueprint G) (d : G.Dart)
    (p : SeamDomain B d) (hp : p.1.2 = 0) :
    ∃ t : PolygonalGlueClosed.GlueParam B (Sum.inl d),
      PolygonalGlueClosed.IsInteriorParam t ∧
      rawSquare B (G.dartVertex d) (squareNear B d p) =
        PolygonalGlueClosed.glueSide B (Sum.inl d) false t ∧
      rawBand B d.1 (bandNear B d p) =
        PolygonalGlueClosed.glueSide B (Sum.inl d) true t := by
  let t : RibbonBandGluing.AttachmentParam B d :=
    ⟨p.1.1, p.2.1.le, p.2.2.1.le⟩
  refine ⟨t, ?_, ?_, ?_⟩
  · exact ⟨p.2.1, p.2.2.1⟩
  · congr 1
    apply Subtype.ext
    simp [squareNear, PolygonalGlueClosed.glueSide,
      PolygonalGlueClosed.glueLeft,
      RibbonBandGluing.squareAttach,
      RibbonBandGluing.squarePoint, t, hp]
  · congr 1
    apply Subtype.ext
    by_cases hd : d.2 = false
    · simp [bandNear, PolygonalGlueClosed.glueSide,
        PolygonalGlueClosed.glueRight,
        RibbonBandGluing.bandAttach,
        RibbonBandGluing.bandPoint, t, hp, hd]
    · simp [bandNear, PolygonalGlueClosed.glueSide,
        PolygonalGlueClosed.glueRight,
        RibbonBandGluing.bandAttach,
        RibbonBandGluing.bandPoint, t, hp, hd]

private theorem eqvGen_from_square_mem_rawSeamSet
    (B : RibbonBlueprint G) (d : G.Dart)
    {s : Set (OffExceptionalDomain B d)}
    (p : OffExceptionalDomain B d) (hp : p ∈ s)
    (hdepth : 0 ≤ p.1.1.2)
    {x : RawCell B}
    (heq :
      Relation.EqvGen (ElementaryGlue B)
        (rawSquare B (G.dartVertex d) (squareNear B d p.1)) x) :
    x ∈ rawSeamSet B d s := by
  by_cases hpos : 0 < p.1.1.2
  · have hopen := squareNear_open_of_pos B d p.1 hpos
    have hx :=
      PolygonalSurfaceInteriors.eq_of_eqvGen_openSquare
        B (G.dartVertex d) (squareNear B d p.1) hopen heq
    rw [hx]
    exact Or.inl
      ⟨squareNear B d p.1,
        squareNear_mem_squareCollarSet B d p hp hdepth, rfl⟩
  · have hzero : p.1.1.2 = 0 := by linarith
    obtain ⟨t, ht, hsquare, hband⟩ :=
      zero_raw_representatives B d p.1 hzero
    rcases
        PolygonalGlueBounded.eq_or_symmStep_of_eqvGen_off_exceptional
          B heq p.2 with hx | hx
    · rw [← hx]
      exact Or.inl
        ⟨squareNear B d p.1,
          squareNear_mem_squareCollarSet B d p hp hdepth, rfl⟩
    · have hpartner :=
        PolygonalGlueBounded.eq_partner_of_symmStep_glueSide
          B (Sum.inl d) t false ht (hsquare ▸ p.2)
          (hsquare ▸ hx)
      have hxb :
          x = rawBand B d.1 (bandNear B d p.1) := by
        calc
          x = PolygonalGlueClosed.glueSide B
              (Sum.inl d) (!false) t := hpartner
          _ = PolygonalGlueClosed.glueSide B
              (Sum.inl d) true t := by simp
          _ = rawBand B d.1 (bandNear B d p.1) := hband.symm
      rw [hxb]
      exact Or.inr
        ⟨bandNear B d p.1,
          bandNear_mem_bandCollarSet B d p hp hzero.le, rfl⟩

private theorem eqvGen_from_band_mem_rawSeamSet
    (B : RibbonBlueprint G) (d : G.Dart)
    {s : Set (OffExceptionalDomain B d)}
    (p : OffExceptionalDomain B d) (hp : p ∈ s)
    (hdepth : p.1.1.2 ≤ 0)
    {x : RawCell B}
    (heq :
      Relation.EqvGen (ElementaryGlue B)
        (rawBand B d.1 (bandNear B d p.1)) x) :
    x ∈ rawSeamSet B d s := by
  by_cases hneg : p.1.1.2 < 0
  · have hopen :=
      bandNear_open_of_neg B d p.1 (by linarith)
    have hx :=
      PolygonalSurfaceInteriors.eq_of_eqvGen_openBand
        B d.1 (bandNear B d p.1) hopen heq
    rw [hx]
    exact Or.inr
      ⟨bandNear B d p.1,
        bandNear_mem_bandCollarSet B d p hp hdepth, rfl⟩
  · have hzero : p.1.1.2 = 0 := by linarith
    obtain ⟨t, _ht, hsquare, hband⟩ :=
      zero_raw_representatives B d p.1 hzero
    have hglue :
        Relation.EqvGen (ElementaryGlue B)
          (rawSquare B (G.dartVertex d) (squareNear B d p.1))
          (rawBand B d.1 (bandNear B d p.1)) := by
      rw [hsquare, hband]
      exact Relation.EqvGen.rel _ _
        ((PolygonalGlueClosed.elementaryGlue_iff_exists_index B).mpr
          ⟨Sum.inl d, t, rfl, rfl⟩)
    apply eqvGen_from_square_mem_rawSeamSet B d p hp hzero.ge
    exact Relation.EqvGen.trans _ _ _ hglue heq

/-- The proposed raw collar is genuinely saturated under the full
equivalence closure, not merely under the displayed one-step gluing. -/
theorem quotient_preimage_image_rawSeamSet
    (B : RibbonBlueprint G) (d : G.Dart)
    (s : Set (OffExceptionalDomain B d)) :
    quotientMap B ⁻¹' (quotientMap B '' rawSeamSet B d s) =
      rawSeamSet B d s := by
  ext x
  constructor
  · rintro ⟨r, hr, hquot⟩
    have heq :
        Relation.EqvGen (ElementaryGlue B) r x :=
      Quotient.exact hquot
    rcases hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_squareCollarSet_iff B d q).mp hq
      rw [← hpq] at heq
      exact eqvGen_from_square_mem_rawSeamSet
        B d p hp hdepth heq
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_bandCollarSet_iff B d q).mp hq
      rw [← hpq] at heq
      exact eqvGen_from_band_mem_rawSeamSet
        B d p hp hdepth heq
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The quotient image of the raw saturated collar is exactly the image of
the signed seam parameterization. -/
theorem image_offExceptionalMap
    (B : RibbonBlueprint G) (d : G.Dart)
    (s : Set (OffExceptionalDomain B d)) :
    offExceptionalMap B d '' s =
      quotientMap B '' rawSeamSet B d s := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    by_cases hdepth : 0 ≤ p.1.1.2
    · refine ⟨rawSquare B (G.dartVertex d)
          (squareNear B d p.1), ?_, ?_⟩
      · exact Or.inl
          ⟨squareNear B d p.1,
            squareNear_mem_squareCollarSet B d p hp hdepth, rfl⟩
      · simp [offExceptionalMap, seamMap, hdepth, squareMap]
    · refine ⟨rawBand B d.1 (bandNear B d p.1), ?_, ?_⟩
      · exact Or.inr
          ⟨bandNear B d p.1,
            bandNear_mem_bandCollarSet B d p hp
              (le_of_lt (lt_of_not_ge hdepth)), rfl⟩
      · simp [offExceptionalMap, seamMap, hdepth, bandMap]
  · rintro ⟨r, hr, rfl⟩
    rcases hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_squareCollarSet_iff B d q).mp hq
      refine ⟨p, hp, ?_⟩
      simp [offExceptionalMap, seamMap, hdepth, squareMap, hpq]
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨p, hp, hdepth, hpq⟩ :=
        (mem_bandCollarSet_iff B d q).mp hq
      refine ⟨p, hp, ?_⟩
      by_cases hneg : p.1.1.2 < 0
      · have hnge : ¬0 ≤ p.1.1.2 := by linarith
        simp [offExceptionalMap, seamMap, hnge, bandMap, hpq]
      · have hzero : p.1.1.2 = 0 := by linarith
        rw [show offExceptionalMap B d p =
            squareMap B (G.dartVertex d) (squareNear B d p.1) by
          simp [offExceptionalMap, seamMap, hzero]]
        rw [← hpq]
        exact quotient_squareNear_eq_bandNear B d p.1 hzero

theorem offExceptionalMap_isOpenMap
    (B : RibbonBlueprint G) (d : G.Dart) :
    IsOpenMap (offExceptionalMap B d) := by
  intro s hs
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen
    (quotientMap B ⁻¹' (offExceptionalMap B d '' s))
  rw [image_offExceptionalMap B d s,
    quotient_preimage_image_rawSeamSet B d s]
  exact isOpen_rawSeamSet B d hs

/-- The non-cone square--band seam parameterization is a genuine open
embedding into the polygonal quotient. -/
theorem offExceptionalMap_isOpenEmbedding
    (B : RibbonBlueprint G) (d : G.Dart) :
    Topology.IsOpenEmbedding (offExceptionalMap B d) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_offExceptionalMap B d)
    (injective_offExceptionalMap B d)
    (offExceptionalMap_isOpenMap B d)

private theorem openSquare_not_exceptional
    (B : RibbonBlueprint G) (v : G.Vertex)
    (q : RibbonBandGluing.UnitSquareCell)
    (hq : PolygonalSurfaceInteriors.InOpenUnitSquare q) :
    rawSquare B v q ∉
      PolygonalGlueBounded.glueExceptionalSet B := by
  have hnotSide :
      ∀ (j : PolygonalGlueClosed.GlueIndex B)
        (t : PolygonalGlueClosed.GlueParam B j)
        (right : Bool),
        rawSquare B v q ≠
          PolygonalGlueClosed.glueSide B j right t := by
    intro j t right heq
    have hglue :
        ElementaryGlue B
          (PolygonalGlueClosed.glueLeft B j t)
          (PolygonalGlueClosed.glueRight B j t) :=
      (PolygonalGlueClosed.elementaryGlue_iff_exists_index B).mpr
        ⟨j, t, rfl, rfl⟩
    have hn :=
      PolygonalSurfaceInteriors.elementary_not_incident_openSquare
        B v q hq hglue
    cases right
    · exact hn.1 (by
        simpa [PolygonalGlueClosed.glueSide] using heq.symm)
    · exact hn.2 (by
        simpa [PolygonalGlueClosed.glueSide] using heq.symm)
  intro hex
  rcases hex with hex | hex
  · obtain ⟨⟨j, right, terminal⟩, heq⟩ := hex
    exact hnotSide j
      (PolygonalGlueClosed.glueEndpointParam B j terminal)
      right heq.symm
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hex
    obtain ⟨right, hright⟩ := Set.mem_iUnion.mp hj
    obtain ⟨t, _ht, heq⟩ := hright
    exact hnotSide j t (!right) heq.symm

/-- Every square--band seam has a nonexceptional signed collar point, so
its open-embedding chart can be bundled as a partial homeomorphism. -/
noncomputable instance offExceptionalDomainNonempty
    (B : RibbonBlueprint G) (d : G.Dart) :
    Nonempty (OffExceptionalDomain B d) := by
  let p : ℝ × ℝ := (B.dartWidth d / 2, 1 / 2)
  have hp : p ∈ {z : ℝ × ℝ |
      0 < z.1 ∧ z.1 < B.dartWidth d ∧
        -1 < z.2 ∧ z.2 < 1} := by
    dsimp only [p]
    have hw := B.width_pos d.1
    exact ⟨by positivity, by
      simpa only [RibbonBlueprint.dartWidth] using
        (half_lt_self hw), by norm_num, by norm_num⟩
  let ps : SeamDomain B d := ⟨p, hp⟩
  have hopen :
      PolygonalSurfaceInteriors.InOpenUnitSquare
        (squareNear B d ps) := by
    apply squareNear_open_of_pos
    norm_num [ps, p]
  exact ⟨⟨ps,
    openSquare_not_exceptional B (G.dartVertex d)
      (squareNear B d ps) hopen⟩⟩

/-- Every strict-interior square--band gluing point outside the finite
exceptional set lies in the range of the signed seam chart. -/
theorem quotient_glueSide_mem_range_offExceptionalMap
    (B : RibbonBlueprint G) (d : G.Dart)
    (t : PolygonalGlueClosed.GlueParam B (Sum.inl d))
    (ht : PolygonalGlueClosed.IsInteriorParam t)
    (hnot :
      PolygonalGlueClosed.glueSide B (Sum.inl d) false t ∉
        PolygonalGlueBounded.glueExceptionalSet B) :
    quotientMap B
        (PolygonalGlueClosed.glueSide B (Sum.inl d) false t) ∈
      Set.range (offExceptionalMap B d) := by
  let p : SeamDomain B d :=
    ⟨((t : ℝ), 0), ht.1, ht.2, by norm_num, by norm_num⟩
  have hraw :
      rawSquare B (G.dartVertex d) (squareNear B d p) =
        PolygonalGlueClosed.glueSide B (Sum.inl d) false t := by
    congr 1
    apply Subtype.ext
    simp [squareNear, PolygonalGlueClosed.glueSide,
      PolygonalGlueClosed.glueLeft,
      RibbonBandGluing.squareAttach,
      RibbonBandGluing.squarePoint, p]
  let q : OffExceptionalDomain B d := ⟨p, hraw ▸ hnot⟩
  refine ⟨q, ?_⟩
  change seamMap B d p =
    quotientMap B
      (PolygonalGlueClosed.glueSide B (Sum.inl d) false t)
  rw [← hraw]
  simp [seamMap, squareMap, p]

end PolygonalSquareBandSeam
end SdpBounds
