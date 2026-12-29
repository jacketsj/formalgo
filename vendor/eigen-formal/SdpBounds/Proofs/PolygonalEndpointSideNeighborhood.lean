import SdpBounds.Proofs.PolygonalEndpointNeighborhood
import SdpBounds.Proofs.PolygonalEndpointSectorSupport

/-!
# Endpoint neighborhoods avoiding nonincident polygon sides

An arbitrary Hausdorff-separating neighborhood of a raw polygon corner can
still reach a remote side of the same polygon.  Such a neighborhood is too
large for a cone chart: a point on that remote side is glued to a polygon
which is not adjacent to the chosen corner.

Here we remove every side which does not contain the chosen corner.  Each
side is a compact interval, there are only finitely many sides, and the
corner belongs to none of the removed intervals.  The resulting set is
therefore an honest open star piece around the corner.
-/

namespace SdpBounds
namespace PolygonalEndpointSideNeighborhood

open PolygonalEndpointCombinatorics
open PolygonalEndpointIncidence
open PolygonalEndpointLink
open PolygonalEndpointNeighborhood
open PolygonalEndpointSectorSupport
open PolygonalGlueBounded
open PolygonalGlueClosed
open PolygonalSurfaceQuotient
open RibbonBoundarySegments
open RibbonCellComplex

variable {G : Multigraph}

/-- Every parametrized raw side is continuous. -/
theorem continuous_glueSide
    (B : RibbonBlueprint G) (j : GlueIndex B) (right : Bool) :
    Continuous (glueSide B j right) := by
  rcases j with d | ⟨f, d⟩ | ⟨f, d, i⟩ |
      ⟨f, d⟩ | ⟨v, i⟩ <;>
    cases right
  · exact continuous_inl.comp
      ((continuous_sigmaMk.comp continuous_id).comp
        (RibbonBandGluing.isometry_squareAttach B d).continuous)
  · exact continuous_inr.comp
      (continuous_inl.comp
        ((continuous_sigmaMk.comp continuous_id).comp
          (RibbonBandGluing.isometry_bandAttach B d).continuous))
  · exact continuous_inr.comp
      (continuous_inl.comp
        ((continuous_sigmaMk.comp continuous_id).comp
          (bandLongBoundary_isometry B d).continuous))
  · exact continuous_inr.comp
      (continuous_inr.comp
        (continuous_inl.comp
          ((continuous_sigmaMk.comp
            (continuous_sigmaMk.comp continuous_id)).comp
              (capBaseSegment_isometry B f d 0).continuous)))
  · exact continuous_inl.comp
      ((continuous_sigmaMk.comp continuous_id).comp
        (squareBoundary_isometry B d i).continuous)
  · exact continuous_inr.comp
      (continuous_inr.comp
        (continuous_inl.comp
          ((continuous_sigmaMk.comp
            (continuous_sigmaMk.comp continuous_id)).comp
              (capBaseSegment_isometry B f d i).continuous)))
  · exact continuous_inr.comp
      (continuous_inr.comp
        (continuous_inl.comp
          ((continuous_sigmaMk.comp
            (continuous_sigmaMk.comp continuous_id)).comp
              (CapMetricGluing.faceRightLeg_isometry B f d).continuous)))
  · exact continuous_inr.comp
      (continuous_inr.comp
        (continuous_inl.comp
          ((continuous_sigmaMk.comp
            (continuous_sigmaMk.comp continuous_id)).comp
              (CapMetricGluing.faceLeftLeg_isometry B f
                (CapCombinatorics.successor
                  B.rotationSystem f d)).continuous)))
  · exact continuous_inl.comp
      ((continuous_sigmaMk.comp continuous_id).comp
        (PolygonalGlueClosed.squareSide_isometry i).continuous)
  · exact continuous_inr.comp
      (continuous_inr.comp
        (continuous_inr.comp
          ((continuous_sigmaMk.comp continuous_id).comp
            (PolygonalGlueClosed.oppositeSquareSide_isometry i).continuous)))

theorem isClosed_range_glueSide
    (B : RibbonBlueprint G) (j : GlueIndex B) (right : Bool) :
    IsClosed (Set.range (glueSide B j right)) :=
  (isCompact_range (continuous_glueSide B j right)).isClosed

/-- A raw side occurrence is incident with a raw corner if the corner is
one of its two displayed endpoints. -/
def SideIncident
    (B : RibbonBlueprint G) (x : RawCell B)
    (j : GlueIndex B) (right : Bool) : Prop :=
  x =
      glueSide B j right
        (glueEndpointParam B j false) ∨
    x =
      glueSide B j right
        (glueEndpointParam B j true)

/-- Union of all raw side occurrences not incident with `x`. -/
noncomputable def nonIncidentSideSet
    (B : RibbonBlueprint G) (x : RawCell B) :
    Set (RawCell B) := by
  classical
  exact
    ⋃ j : GlueIndex B, ⋃ right : Bool,
      if SideIncident B x j right then ∅
      else Set.range (glueSide B j right)

theorem isClosed_nonIncidentSideSet
    (B : RibbonBlueprint G) (x : RawCell B) :
    IsClosed (nonIncidentSideSet B x) := by
  classical
  unfold nonIncidentSideSet
  apply isClosed_iUnion_of_finite
  intro j
  apply isClosed_iUnion_of_finite
  intro right
  split_ifs
  · exact isClosed_empty
  · exact isClosed_range_glueSide B j right

/-- A polygon endpoint does not lie on a side declared nonincident with
it.  Endpoint incidence is used here to rule out a hidden interior-side
representation. -/
theorem endpoint_not_mem_nonIncidentSideSet
    (B : RibbonBlueprint G)
    {x : RawCell B}
    (hx : x ∈ glueEndpointSet B) :
    x ∉ nonIncidentSideSet B x := by
  classical
  intro hmem
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨right, hright⟩ := Set.mem_iUnion.mp hj
  by_cases hinc : SideIncident B x j right
  · simpa [hinc] using hright
  · simp only [hinc, if_false, Set.mem_range] at hright
    obtain ⟨t, ht⟩ := hright
    have htNot : ¬ IsInteriorParam t := by
      intro htInt
      exact glueSide_interior_not_mem_endpointSet
        B j right t htInt (ht ▸ hx)
    obtain ⟨terminal, hterminal⟩ :=
      eq_endpointParam_of_not_interior B j t htNot
    apply hinc
    cases terminal
    · exact Or.inl (ht.symm.trans
        (congrArg (glueSide B j right) hterminal))
    · exact Or.inr (ht.symm.trans
        (congrArg (glueSide B j right) hterminal))

/-- A parametrization of the closed half of a side which is far from the
selected endpoint.  For the zero endpoint this is `[L/2,L]`; for the
terminal endpoint this is `[0,L/2]`. -/
noncomputable def farSideParam
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (terminal : Bool) :
    GlueParam B j → GlueParam B j :=
  fun t =>
    if terminal then
      ⟨(t : ℝ) / 2,
        div_nonneg t.property.1 (by norm_num),
        by
          linarith [t.property.2, glueLength_pos B j]⟩
    else
      ⟨glueLength B j / 2 + (t : ℝ) / 2,
        by
          linarith [glueLength_pos B j, t.property.1],
        by linarith [t.property.2]⟩

theorem continuous_farSideParam
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (terminal : Bool) :
    Continuous (farSideParam B j terminal) := by
  cases terminal
  · apply Continuous.subtype_mk
    exact continuous_const.add
      (continuous_subtype_val.div_const 2)
  · apply Continuous.subtype_mk
    exact continuous_subtype_val.div_const 2

theorem isClosed_range_farSide
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (right terminal : Bool) :
    IsClosed
      (Set.range
        (fun t =>
          glueSide B j right
            (farSideParam B j terminal t))) :=
  (isCompact_range
    ((continuous_glueSide B j right).comp
      (continuous_farSideParam B j terminal))).isClosed

/-- For every side actually incident with `x`, retain only the near open
half and declare the opposite closed half forbidden. -/
noncomputable def farIncidentSideSet
    (B : RibbonBlueprint G) (x : RawCell B) :
    Set (RawCell B) := by
  classical
  exact
    ⋃ j : GlueIndex B, ⋃ right : Bool,
      if x =
          glueSide B j right
            (glueEndpointParam B j false) then
        Set.range
          (fun t =>
            glueSide B j right
              (farSideParam B j false t))
      else if x =
          glueSide B j right
            (glueEndpointParam B j true) then
        Set.range
          (fun t =>
            glueSide B j right
              (farSideParam B j true t))
      else ∅

theorem isClosed_farIncidentSideSet
    (B : RibbonBlueprint G) (x : RawCell B) :
    IsClosed (farIncidentSideSet B x) := by
  classical
  unfold farIncidentSideSet
  apply isClosed_iUnion_of_finite
  intro j
  apply isClosed_iUnion_of_finite
  intro right
  split_ifs
  · exact isClosed_range_farSide B j right false
  · exact isClosed_range_farSide B j right true
  · exact isClosed_empty

/-- The chosen endpoint itself is outside all of its far side halves. -/
theorem endpoint_not_mem_farIncidentSideSet
    (B : RibbonBlueprint G) (x : RawCell B) :
    x ∉ farIncidentSideSet B x := by
  classical
  intro hmem
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨right, hright⟩ := Set.mem_iUnion.mp hj
  by_cases hzero :
      x =
        glueSide B j right
          (glueEndpointParam B j false)
  · rw [if_pos hzero] at hright
    obtain ⟨t, ht⟩ := hright
    have hp :=
      glueSide_injective B j right
        (hzero.symm.trans ht.symm)
    have hv := congrArg Subtype.val hp
    simp only [glueEndpointParam, Bool.false_eq_true, if_false,
      farSideParam] at hv
    linarith [glueLength_pos B j, t.property.1]
  · by_cases hone :
      x =
        glueSide B j right
          (glueEndpointParam B j true)
    · rw [if_neg hzero, if_pos hone] at hright
      obtain ⟨t, ht⟩ := hright
      have hp :=
        glueSide_injective B j right
          (hone.symm.trans ht.symm)
      have hv := congrArg Subtype.val hp
      simp only [glueEndpointParam, if_true,
        farSideParam] at hv
      linarith [glueLength_pos B j, t.property.2]
    · simpa [hzero, hone] using hright

/-- The raw open star piece at a sector: it stays in that raw polygon,
inside the chosen Hausdorff-separating neighborhood, and away from every
nonincident side. -/
noncomputable def sectorStarPiece
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : Sector B u) :
    Set (RawCell B) :=
  separatingOpen B s.1 ∩
    sameRawCell B s.1 ∩
      (nonIncidentSideSet B s.1)ᶜ ∩
        (farIncidentSideSet B s.1)ᶜ

theorem isOpen_sectorStarPiece
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : Sector B u) :
    IsOpen (sectorStarPiece B s) :=
  (((isOpen_separatingOpen B s.1).inter
    (isOpen_sameRawCell B s.1)).inter
      (isClosed_nonIncidentSideSet B s.1).isOpen_compl).inter
        (isClosed_farIncidentSideSet B s.1).isOpen_compl

theorem sector_mem_sectorStarPiece
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : Sector B u) :
    s.1 ∈ sectorStarPiece B s :=
  ⟨⟨⟨mem_separatingOpen B s.1,
    mem_sameRawCell B s.1⟩,
    endpoint_not_mem_nonIncidentSideSet B s.property.1⟩,
    endpoint_not_mem_farIncidentSideSet B s.1⟩

/-- A side parameter lies in the open half adjacent to the selected
endpoint. -/
def NearEndpointParam
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (terminal : Bool) (t : GlueParam B j) : Prop :=
  if terminal then glueLength B j / 2 < (t : ℝ)
  else (t : ℝ) < glueLength B j / 2

/-- A point of a refined sector piece which lies on a raw side lies in
the near half of an endpoint of that side, and that endpoint is precisely
the sector corner. -/
theorem exists_endpoint_of_glueSide_mem_sectorStarPiece
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : Sector B u) (j : GlueIndex B) (right : Bool)
    (t : GlueParam B j)
    (hmem : glueSide B j right t ∈ sectorStarPiece B s) :
    ∃ terminal : Bool,
      s.1 =
        glueSide B j right
          (glueEndpointParam B j terminal) ∧
      NearEndpointParam B j terminal t := by
  classical
  have hincident : SideIncident B s.1 j right := by
    by_contra hnot
    apply hmem.1.2
    unfold nonIncidentSideSet
    apply Set.mem_iUnion.mpr
    refine ⟨j, Set.mem_iUnion.mpr ⟨right, ?_⟩⟩
    simp only [hnot, if_false, Set.mem_range]
    exact ⟨t, rfl⟩
  rcases hincident with hzero | hone
  · refine ⟨false, hzero, ?_⟩
    simp only [NearEndpointParam, Bool.false_eq_true, if_false]
    by_contra hnear
    have hhalf : glueLength B j / 2 ≤ (t : ℝ) :=
      le_of_not_gt hnear
    apply hmem.2
    unfold farIncidentSideSet
    apply Set.mem_iUnion.mpr
    refine ⟨j, Set.mem_iUnion.mpr ⟨right, ?_⟩⟩
    rw [if_pos hzero]
    let q : GlueParam B j :=
      ⟨2 * (t : ℝ) - glueLength B j,
        by linarith,
        by linarith [t.property.2]⟩
    refine ⟨q, ?_⟩
    apply congrArg (glueSide B j right)
    apply Subtype.ext
    simp [q, farSideParam]
    ring
  · refine ⟨true, hone, ?_⟩
    simp only [NearEndpointParam, if_true]
    by_contra hnear
    have hhalf : (t : ℝ) ≤ glueLength B j / 2 :=
      le_of_not_gt hnear
    apply hmem.2
    unfold farIncidentSideSet
    apply Set.mem_iUnion.mpr
    refine ⟨j, Set.mem_iUnion.mpr ⟨right, ?_⟩⟩
    have hnotzero :
        s.1 ≠
          glueSide B j right
            (glueEndpointParam B j false) := by
      intro heq
      have hp :=
        glueSide_injective B j right
          (heq.symm.trans hone)
      have hv := congrArg Subtype.val hp
      simp [glueEndpointParam] at hv
      exact (ne_of_gt (glueLength_pos B j)) hv.symm
    rw [if_neg hnotzero, if_pos hone]
    let q : GlueParam B j :=
      ⟨2 * (t : ℝ),
        by linarith [t.property.1],
        by linarith⟩
    refine ⟨q, ?_⟩
    apply congrArg (glueSide B j right)
    apply Subtype.ext
    simp [q, farSideParam]

/-- The near halves belonging to the two different endpoints of a side
are disjoint. -/
theorem terminal_eq_of_nearEndpointParam
    (B : RibbonBlueprint G) (j : GlueIndex B)
    (t : GlueParam B j) {a b : Bool}
    (ha : NearEndpointParam B j a t)
    (hb : NearEndpointParam B j b t) :
    a = b := by
  cases a <;> cases b
  · rfl
  · simp [NearEndpointParam] at ha hb
    linarith
  · simp [NearEndpointParam] at ha hb
    linarith
  · rfl

/-- The union of the genuine raw star pieces at a quotient endpoint. -/
noncomputable def rawEndpointStar
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Set (RawCell B) :=
  ⋃ s : Sector B u, sectorStarPiece B s

theorem isOpen_rawEndpointStar
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    IsOpen (rawEndpointStar B u) := by
  apply isOpen_iUnion
  exact fun s => isOpen_sectorStarPiece B s

theorem sector_mem_rawEndpointStar
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (s : Sector B u) :
    s.1 ∈ rawEndpointStar B u :=
  Set.mem_iUnion.mpr ⟨s, sector_mem_sectorStarPiece B s⟩

theorem fiber_subset_rawEndpointStar
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    {x : RawCell B}
    (hx : quotientMap B x = vertexPoint B u) :
    x ∈ rawEndpointStar B u := by
  let x₀ : Sector B u := Classical.choice inferInstance
  have hsetoid : Relation.EqvGen (ElementaryGlue B) x x₀.1 :=
    Quotient.exact (hx.trans x₀.property.2.symm)
  have hxEndpoint : x ∈ glueEndpointSet B :=
    (eqvGen_preserves_endpointSet B hsetoid).mpr x₀.property.1
  exact sector_mem_rawEndpointStar B u
    ⟨x, hxEndpoint, hx⟩

/-- The quotient endpoint has an open neighborhood whose complete raw
preimage is contained in the genuine raw endpoint star. -/
theorem exists_open_endpointStar
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    ∃ V : Set (PolygonalSurface B),
      IsOpen V ∧ vertexPoint B u ∈ V ∧
        quotientMap B ⁻¹' V ⊆ rawEndpointStar B u := by
  exact
    ClosedRelationQuotient.exists_open_quotient_nhds_preimage_subset
      (SurfaceSetoid B)
      (PolygonalGlueBounded.isClosed_surfaceSetoidGraph B)
      (vertexPoint B u)
      (isOpen_rawEndpointStar B u)
      (fun x hx => fiber_subset_rawEndpointStar B u hx)

end PolygonalEndpointSideNeighborhood
end SdpBounds
