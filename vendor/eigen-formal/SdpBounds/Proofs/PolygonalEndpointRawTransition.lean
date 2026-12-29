import SdpBounds.Proofs.PolygonalEndpointRawCoordinate

/-!
# Gluing invariance of the raw endpoint coordinate

The near-half refinement ensures that two representatives on opposite
occurrences of one glued side choose the same endpoint of the parameter
interval.  The positive link development then identifies their sector
indices as literal cyclic successors.  The boundary identities from
`PolygonalEndpointConeTransition` prove equality of their powered
coordinates.
-/

namespace SdpBounds
namespace PolygonalEndpointRawTransition

open PolygonalEndpointCombinatorics
open PolygonalEndpointConeTransition
open PolygonalEndpointDevelopment
open PolygonalEndpointLink
open PolygonalEndpointNeighborhood
open PolygonalEndpointOrientation
open PolygonalEndpointOrientedCycle
open PolygonalEndpointRawCoordinate
open PolygonalEndpointSideNeighborhood
open PolygonalGlueClosed
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- A negatively oriented boundary ray of a developed sector is its
terminal ray. -/
theorem eq_turn_developed_of_orientation_false
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : Sector B u) (p : SectorRay B s)
    (hp : vertexRayOrientation B (⟨s, p⟩ : VertexRay B u) = false) :
    (⟨s, p⟩ : VertexRay B u) =
      turnRay B (actualRegularity B)
        (developedOrientedRay B (actualRegularity B) u
          (sectorIndex B s)).1 := by
  let r : VertexRay B u :=
    (developedOrientedRay B (actualRegularity B) u
      (sectorIndex B s)).1
  have hrs : r.1 = s := by
    exact developedSectorEquiv_sectorIndex B s
  rcases same_sector_eq_or_turn B (actualRegularity B) r
      (⟨s, p⟩ : VertexRay B u) hrs with h | h
  · have hrtrue :
        vertexRayOrientation B r = true :=
      (developedOrientedRay B (actualRegularity B) u
        (sectorIndex B s)).property
    rw [h] at hp
    exact Bool.noConfusion (hrtrue.symm.trans hp)
  · exact h

/-- Away from the cyclic wrap, crossing the terminal ray advances the
developed sector index by one. -/
theorem sectorIndex_across_succ
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : Sector B u) (p : SectorRay B s)
    (hp : vertexRayOrientation B (⟨s, p⟩ : VertexRay B u) = false)
    (hi :
      (sectorIndex B s).val + 1 <
        Fintype.card (Sector B u)) :
    sectorIndex B (acrossSector B (⟨s, p⟩ : VertexRay B u)) =
      ⟨(sectorIndex B s).val + 1, hi⟩ := by
  let i := sectorIndex B s
  let is : Fin (Fintype.card (Sector B u)) := ⟨i.val + 1, hi⟩
  have hpturn :=
    eq_turn_developed_of_orientation_false B s p hp
  have hflag :=
    developedOrientedRay_succ_flag B u i.val hi
  have hpflag := congrArg
    (fun r : VertexRay B u => r.2.1) hpturn
  have hacross :
      (developedOrientedRay B (actualRegularity B) u is).1.2.1 =
        across B p.1 := by
    dsimp only [is, i] at hflag ⊢
    exact hflag.trans
      (congrArg (across B) hpflag.symm)
  apply (developedSectorEquiv B (actualRegularity B) u).injective
  rw [developedSectorEquiv_sectorIndex]
  change
    acrossSector B (⟨s, p⟩ : VertexRay B u) =
      developedSectorEquiv B (actualRegularity B) u is
  apply Subtype.ext
  calc
    (acrossSector B (⟨s, p⟩ : VertexRay B u)).1 =
        rawPoint B (across B p.1) := rfl
    _ =
        rawPoint B
          (developedOrientedRay B
            (actualRegularity B) u is).1.2.1 := by
          rw [hacross]
    _ =
        (developedOrientedRay B
          (actualRegularity B) u is).1.1.1 :=
      (developedOrientedRay B
        (actualRegularity B) u is).1.2.property
    _ =
        (developedSectorEquiv B
          (actualRegularity B) u is).1 := by
      rw [developedOrientedRay_sector]

/-- Crossing the terminal ray of the final developed sector wraps to
index zero. -/
theorem sectorIndex_across_wrap
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : Sector B u) (p : SectorRay B s)
    (hp : vertexRayOrientation B (⟨s, p⟩ : VertexRay B u) = false)
    (hi :
      ¬(sectorIndex B s).val + 1 <
        Fintype.card (Sector B u)) :
    sectorIndex B (acrossSector B (⟨s, p⟩ : VertexRay B u)) =
      ⟨0, Fintype.card_pos⟩ := by
  have hilast :
      sectorIndex B s = lastDevelopedIndex B u := by
    apply Fin.ext
    dsimp only [lastDevelopedIndex]
    have hle := (sectorIndex B s).isLt
    omega
  have hpturn :=
    eq_turn_developed_of_orientation_false B s p hp
  have hflag := developedOrientedRay_wrap_flag B u
  have hacross :
      (developedOrientedRay B (actualRegularity B) u
        ⟨0, Fintype.card_pos⟩).1.2.1 =
        across B p.1 := by
    have hpflag := congrArg
      (fun r : VertexRay B u => r.2.1) hpturn
    rw [hilast] at hpflag
    exact hflag.trans
      (congrArg (across B) hpflag.symm)
  apply (developedSectorEquiv B (actualRegularity B) u).injective
  rw [developedSectorEquiv_sectorIndex]
  change
    acrossSector B (⟨s, p⟩ : VertexRay B u) =
      developedSectorEquiv B (actualRegularity B) u
        ⟨0, Fintype.card_pos⟩
  apply Subtype.ext
  calc
    (acrossSector B (⟨s, p⟩ : VertexRay B u)).1 =
        rawPoint B (across B p.1) := rfl
    _ =
        rawPoint B
          (developedOrientedRay B (actualRegularity B) u
            ⟨0, Fintype.card_pos⟩).1.2.1 := by
          rw [hacross]
    _ =
        (developedOrientedRay B (actualRegularity B) u
          ⟨0, Fintype.card_pos⟩).1.1.1 :=
      (developedOrientedRay B (actualRegularity B) u
        ⟨0, Fintype.card_pos⟩).1.2.property
    _ =
        (developedSectorEquiv B (actualRegularity B) u
          ⟨0, Fintype.card_pos⟩).1 := by
      rw [developedOrientedRay_sector]

/-- The successor boundary identity with an explicitly identified
endpoint flag. -/
theorem developedConeCoord_succ_of_flag
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (i : ℕ)
    (hi : i + 1 < Fintype.card (Sector B u))
    (p : EndpointFlag B)
    (hp :
      p =
        (turnRay B (actualRegularity B)
          (developedOrientedRay B (actualRegularity B) u
            ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩).1).2.1)
    (t : GlueParam B p.1) :
    developedConeCoord B u
        ⟨i, lt_trans (Nat.lt_succ_self i) hi⟩
        (glueSide B p.1 p.2.1 t) =
      developedConeCoord B u ⟨i + 1, hi⟩
        (glueSide B p.1 (!p.2.1) t) := by
  subst p
  exact developedConeCoord_succ_gluedRay B u i hi t

/-- The wrap boundary identity with an explicitly identified endpoint
flag. -/
theorem developedConeCoord_wrap_of_flag
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (p : EndpointFlag B)
    (hp :
      p =
        (turnRay B (actualRegularity B)
          (developedOrientedRay B (actualRegularity B) u
            (lastDevelopedIndex B u)).1).2.1)
    (t : GlueParam B p.1) :
    developedConeCoord B u (lastDevelopedIndex B u)
        (glueSide B p.1 p.2.1 t) =
      developedConeCoord B u ⟨0, Fintype.card_pos⟩
        (glueSide B p.1 (!p.2.1) t) := by
  subst p
  exact developedConeCoord_wrap_gluedRay B u t

/-- Gluing invariance when the first occurrence is the terminal
(negative-orientation) ray of its developed sector. -/
theorem rawEndpointCoord_eq_across_of_orientation_false
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (j : GlueIndex B) (right : Bool) (t : GlueParam B j)
    (hx :
      glueSide B j right t ∈ rawEndpointStar B u)
    (hy :
      glueSide B j (!right) t ∈ rawEndpointStar B u)
    (terminal : Bool)
    (hs :
      (sectorOfPoint B
        (⟨glueSide B j right t, hx⟩ :
          RawEndpointStarPoint B u)).1 =
        glueSide B j right
          (glueEndpointParam B j terminal))
    (ht :
      (sectorOfPoint B
        (⟨glueSide B j (!right) t, hy⟩ :
          RawEndpointStarPoint B u)).1 =
        glueSide B j (!right)
          (glueEndpointParam B j terminal))
    (horient :
      rayOrientation B (j, right, terminal) = false) :
    rawEndpointCoord B u
        (⟨glueSide B j right t, hx⟩ :
          RawEndpointStarPoint B u) =
      rawEndpointCoord B u
        (⟨glueSide B j (!right) t, hy⟩ :
          RawEndpointStarPoint B u) := by
  let X : RawEndpointStarPoint B u :=
    ⟨glueSide B j right t, hx⟩
  let Y : RawEndpointStarPoint B u :=
    ⟨glueSide B j (!right) t, hy⟩
  let s : Sector B u := sectorOfPoint B X
  let q : Sector B u := sectorOfPoint B Y
  let pflag : EndpointFlag B := (j, right, terminal)
  let pray : VertexRay B u :=
    ⟨s, ⟨pflag, hs.symm⟩⟩
  have hpray :
      vertexRayOrientation B pray = false := by
    exact horient
  have hq :
      q = acrossSector B pray := by
    apply Subtype.ext
    exact ht.trans rfl
  have hpturn :=
    eq_turn_developed_of_orientation_false
      B s pray.2 hpray
  have hpflag :
      pflag =
        (turnRay B (actualRegularity B)
          (developedOrientedRay B (actualRegularity B) u
            (sectorIndex B s)).1).2.1 :=
    congrArg (fun r : VertexRay B u => r.2.1) hpturn
  have hXpiece :
      X.1 ∈ sectorStarPiece B s :=
    mem_sectorStarPiece_sectorOfPoint B X
  have hYpiece :
      Y.1 ∈ sectorStarPiece B q :=
    mem_sectorStarPiece_sectorOfPoint B Y
  rw [rawEndpointCoord_eq_on_piece B s X hXpiece,
    rawEndpointCoord_eq_on_piece B q Y hYpiece]
  by_cases hi :
      (sectorIndex B s).val + 1 <
        Fintype.card (Sector B u)
  · have hindex :=
      sectorIndex_across_succ B s pray.2 hpray hi
    rw [hq, hindex]
    exact
      developedConeCoord_succ_of_flag B u
        (sectorIndex B s).val hi pflag hpflag t
  · have hindex :=
      sectorIndex_across_wrap B s pray.2 hpray hi
    have hilast :
        sectorIndex B s = lastDevelopedIndex B u := by
      apply Fin.ext
      dsimp only [lastDevelopedIndex]
      have hle := (sectorIndex B s).isLt
      omega
    rw [hq, hindex, hilast]
    exact
      developedConeCoord_wrap_of_flag B u
        pflag (hilast ▸ hpflag) t

/-- The raw powered coordinate is invariant under either occurrence of
every literal polygon-side gluing, provided both representatives lie in
the refined endpoint star. -/
theorem rawEndpointCoord_eq_across_glueSide
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (j : GlueIndex B) (right : Bool) (t : GlueParam B j)
    (hx :
      glueSide B j right t ∈ rawEndpointStar B u)
    (hy :
      glueSide B j (!right) t ∈ rawEndpointStar B u) :
    rawEndpointCoord B u
        (⟨glueSide B j right t, hx⟩ :
          RawEndpointStarPoint B u) =
      rawEndpointCoord B u
        (⟨glueSide B j (!right) t, hy⟩ :
          RawEndpointStarPoint B u) := by
  let X : RawEndpointStarPoint B u :=
    ⟨glueSide B j right t, hx⟩
  let Y : RawEndpointStarPoint B u :=
    ⟨glueSide B j (!right) t, hy⟩
  let s : Sector B u := sectorOfPoint B X
  let q : Sector B u := sectorOfPoint B Y
  have hXpiece :
      X.1 ∈ sectorStarPiece B s :=
    mem_sectorStarPiece_sectorOfPoint B X
  have hYpiece :
      Y.1 ∈ sectorStarPiece B q :=
    mem_sectorStarPiece_sectorOfPoint B Y
  obtain ⟨a, hsa, hna⟩ :=
    exists_endpoint_of_glueSide_mem_sectorStarPiece
      B s j right t hXpiece
  obtain ⟨b, hqb, hnb⟩ :=
    exists_endpoint_of_glueSide_mem_sectorStarPiece
      B q j (!right) t hYpiece
  have hab : a = b :=
    terminal_eq_of_nearEndpointParam B j t hna hnb
  subst b
  by_cases horient :
      rayOrientation B (j, right, a) = false
  · exact
      rawEndpointCoord_eq_across_of_orientation_false
        B u j right t hx hy a hsa hqb horient
  · have horientTrue :
        rayOrientation B (j, right, a) = true := by
      cases h : rayOrientation B (j, right, a)
      · exact False.elim (horient h)
      · rfl
    have hacross :
        rayOrientation B (j, !right, a) = false := by
      have h :=
        rayOrientation_across B (j, right, a)
      simpa [across, horientTrue] using h
    have hswap :=
      rawEndpointCoord_eq_across_of_orientation_false
        B u j (!right) t hy
        (by simpa using hx) a hqb
        (by simpa using hsa) hacross
    simpa using hswap.symm

/-- The raw coordinate of every polygon endpoint in the refined star is
the cone origin. -/
theorem rawEndpointCoord_eq_zero_of_endpoint
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (x : RawEndpointStarPoint B u)
    (hx : x.1 ∈ glueEndpointSet B) :
    rawEndpointCoord B u x = 0 := by
  let s : Sector B u := sectorOfPoint B x
  have hxpiece :
      x.1 ∈ sectorStarPiece B s :=
    mem_sectorStarPiece_sectorOfPoint B x
  have hxs : x.1 = s.1 := by
    by_contra hne
    have hd :=
      disjoint_separatingOpen B hx s.property.1 hne
    exact Set.disjoint_left.mp hd
      (mem_separatingOpen B x.1) hxpiece.1.1.1
  rw [rawEndpointCoord_eq_on_piece B s x hxpiece]
  have hraw :
      x.1 =
        rawPoint B
          (developedOrientedRay B (actualRegularity B) u
            (sectorIndex B s)).1.2.1 := by
    calc
      x.1 = s.1 := hxs
      _ =
          (developedOrientedRay B (actualRegularity B) u
            (sectorIndex B s)).1.1.1 :=
        (developedOrientedRay_sectorIndex_rawPoint B s).symm
      _ =
          rawPoint B
            (developedOrientedRay B (actualRegularity B) u
              (sectorIndex B s)).1.2.1 :=
        (developedOrientedRay B (actualRegularity B) u
          (sectorIndex B s)).1.2.property.symm
  rw [hraw]
  exact developedConeCoord_rawPoint B u (sectorIndex B s)

/-- The raw coordinate is constant on every quotient-equivalence class
which meets the refined endpoint star. -/
theorem rawEndpointCoord_eq_of_eqvGen
    (B : RibbonBlueprint G) (u : EndpointVertex B)
    (x y : RawEndpointStarPoint B u)
    (hxy : Relation.EqvGen (ElementaryGlue B) x.1 y.1) :
    rawEndpointCoord B u x = rawEndpointCoord B u y := by
  by_cases hxEndpoint : x.1 ∈ glueEndpointSet B
  · have hyEndpoint : y.1 ∈ glueEndpointSet B :=
      (eqvGen_preserves_endpointSet B hxy).mp hxEndpoint
    rw [rawEndpointCoord_eq_zero_of_endpoint B u x hxEndpoint,
      rawEndpointCoord_eq_zero_of_endpoint B u y hyEndpoint]
  · have hxExceptional :
        x.1 ∉ PolygonalGlueBounded.glueExceptionalSet B := by
      rwa [glueExceptionalSet_eq_endpointSet B]
    rcases
        PolygonalGlueBounded.eq_or_symmStep_of_eqvGen_off_exceptional
          B hxy hxExceptional with hEq | hstep
    · have hxySubtype : x = y := Subtype.ext hEq
      rw [hxySubtype]
    · obtain ⟨j, t, right, hxside, hyside⟩ :=
        (PolygonalGlueBounded.symmStep_iff_exists_glueSide B).mp hstep
      have hxmem :
          glueSide B j right t ∈ rawEndpointStar B u := by
        rw [← hxside]
        exact x.property
      have hymem :
          glueSide B j (!right) t ∈ rawEndpointStar B u := by
        rw [← hyside]
        exact y.property
      have hcoord :=
        rawEndpointCoord_eq_across_glueSide
          B u j right t hxmem hymem
      have hX :
          (⟨glueSide B j right t, hxmem⟩ :
            RawEndpointStarPoint B u) = x :=
        Subtype.ext hxside.symm
      have hY :
          (⟨glueSide B j (!right) t, hymem⟩ :
            RawEndpointStarPoint B u) = y :=
        Subtype.ext hyside.symm
      rwa [hX, hY] at hcoord

end PolygonalEndpointRawTransition
end SdpBounds
