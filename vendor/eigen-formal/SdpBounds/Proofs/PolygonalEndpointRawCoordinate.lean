import SdpBounds.Proofs.PolygonalEndpointSectorWedge
import SdpBounds.Proofs.PolygonalEndpointSideNeighborhood

/-!
# A continuous powered coordinate on the raw endpoint star

Every point of the refined raw star belongs to a unique sector piece.
The finite angular development therefore assigns it an unambiguous
powered cone coordinate.  This file proves continuity before passing to
the polygonal quotient.
-/

namespace SdpBounds
namespace PolygonalEndpointRawCoordinate

open scoped Topology

open PolygonalEndpointCombinatorics
open PolygonalEndpointConeTransition
open PolygonalEndpointDevelopment
open PolygonalEndpointLink
open PolygonalEndpointNeighborhood
open PolygonalEndpointOrientedCycle
open PolygonalEndpointSectorSupport
open PolygonalEndpointSectorWedge
open PolygonalEndpointSideNeighborhood
open PolygonalGlueClosed
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- A point cannot lie in two distinct refined sector pieces. -/
theorem sectorStarPiece_unique
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    {x : RawCell B} {s t : Sector B u}
    (hs : x ∈ sectorStarPiece B s)
    (ht : x ∈ sectorStarPiece B t) :
    s = t := by
  apply Subtype.ext
  by_contra hst
  have hd :=
    disjoint_separatingOpen B
      s.property.1 t.property.1 hst
  exact Set.disjoint_left.mp hd hs.1.1.1 ht.1.1.1

/-- The developed index carrying a specified raw sector. -/
noncomputable def sectorIndex
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : Sector B u) :
    Fin (Fintype.card (Sector B u)) :=
  (developedSectorEquiv B (actualRegularity B) u).symm s

@[simp] theorem developedSectorEquiv_sectorIndex
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : Sector B u) :
    developedSectorEquiv B (actualRegularity B) u
        (sectorIndex B s) = s :=
  (developedSectorEquiv B (actualRegularity B) u).apply_symm_apply s

@[simp] theorem developedOrientedRay_sectorIndex_rawPoint
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : Sector B u) :
    (developedOrientedRay B (actualRegularity B) u
      (sectorIndex B s)).1.1.1 = s.1 := by
  have h :=
    developedOrientedRay_sector B (actualRegularity B) u
      (sectorIndex B s)
  rw [developedSectorEquiv_sectorIndex] at h
  exact congrArg Subtype.val h

/-- Raw points on which the endpoint-star coordinate is defined. -/
abbrev RawEndpointStarPoint
    (B : RibbonBlueprint G) (u : EndpointVertex B) :=
  {x : RawCell B // x ∈ rawEndpointStar B u}

/-- The unique sector piece containing a raw star point. -/
noncomputable def sectorOfPoint
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x : RawEndpointStarPoint B u) :
    Sector B u :=
  Classical.choose (Set.mem_iUnion.mp x.property)

theorem mem_sectorStarPiece_sectorOfPoint
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x : RawEndpointStarPoint B u) :
    x.1 ∈ sectorStarPiece B (sectorOfPoint B x) :=
  Classical.choose_spec (Set.mem_iUnion.mp x.property)

theorem sectorOfPoint_eq_of_mem
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x : RawEndpointStarPoint B u) (s : Sector B u)
    (hx : x.1 ∈ sectorStarPiece B s) :
    sectorOfPoint B x = s :=
  sectorStarPiece_unique B
    (mem_sectorStarPiece_sectorOfPoint B x) hx

/-- Powered cone coordinate on the disjoint raw star. -/
noncomputable def rawEndpointCoord
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    RawEndpointStarPoint B u → ℂ :=
  fun x =>
    developedConeCoord B u
      (sectorIndex B (sectorOfPoint B x)) x.1

theorem rawEndpointCoord_eq_on_piece
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (s : Sector B u) (x : RawEndpointStarPoint B u)
    (hx : x.1 ∈ sectorStarPiece B s) :
    rawEndpointCoord B u x =
      developedConeCoord B u (sectorIndex B s) x.1 := by
  rw [rawEndpointCoord, sectorOfPoint_eq_of_mem B x s hx]

/-- The raw powered coordinate vanishes exactly at the raw corner selected
by the point's sector piece. -/
theorem rawEndpointCoord_eq_zero_iff
    (B : RibbonBlueprint G) {u : EndpointVertex B}
    (x : RawEndpointStarPoint B u) :
    rawEndpointCoord B u x = 0 ↔
      x.1 = (sectorOfPoint B x).1 := by
  let s : Sector B u := sectorOfPoint B x
  let i : Fin (Fintype.card (Sector B u)) := sectorIndex B s
  have hxpiece :
      x.1 ∈ sectorStarPiece B s :=
    mem_sectorStarPiece_sectorOfPoint B x
  have hxcell :
      rawCellIndex B x.1 =
        rawCellIndex B
          (developedOrientedRay B (actualRegularity B) u i).1.1.1 := by
    dsimp only [i, s]
    rw [developedOrientedRay_sectorIndex_rawPoint]
    exact hxpiece.1.1.2
  constructor
  · intro hzero
    rw [rawEndpointCoord_eq_on_piece B s x hxpiece] at hzero
    unfold developedConeCoord at hzero
    have hz :
        rayAngularCoord B
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.1 x.1 = 0 :=
      (ComplexConeCoordinates.centeredConePower_eq_zero_iff
        (ne_of_gt (directedConeExponent_pos B u)) _).mp hzero
    by_contra hne
    exact developedRayAngularCoord_ne_zero
      B u i x.1 hxcell
      (by
        intro heq
        apply hne
        exact heq.trans
          (developedOrientedRay_sectorIndex_rawPoint B s))
      hz
  · intro hx
    rw [rawEndpointCoord_eq_on_piece B s x hxpiece]
    have hraw :
        x.1 =
          rawPoint B
            (developedOrientedRay B
              (actualRegularity B) u i).1.2.1 := by
      calc
        x.1 = s.1 := hx
        _ =
            (developedOrientedRay B
              (actualRegularity B) u i).1.1.1 := by
          dsimp only [i]
          exact
            (developedOrientedRay_sectorIndex_rawPoint B s).symm
        _ =
            rawPoint B
              (developedOrientedRay B
                (actualRegularity B) u i).1.2.1 :=
          (developedOrientedRay B
            (actualRegularity B) u i).1.2.property.symm
    rw [hraw]
    exact developedConeCoord_rawPoint B u i

/-- The raw endpoint-star coordinate is continuous, including at every
raw occurrence of the cone point. -/
theorem continuous_rawEndpointCoord
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Continuous (rawEndpointCoord B u) := by
  rw [continuous_iff_continuousAt]
  intro x
  let s : Sector B u := sectorOfPoint B x
  have hxpiece :
      x.1 ∈ sectorStarPiece B s :=
    mem_sectorStarPiece_sectorOfPoint B x
  have hxcell :
      rawCellIndex B x.1 =
        rawCellIndex B
          (developedOrientedRay B (actualRegularity B) u
            (sectorIndex B s)).1.1.1 := by
    rw [developedOrientedRay_sectorIndex_rawPoint]
    exact hxpiece.1.1.2
  have hfixed :
      ContinuousAt
        (fun y : RawEndpointStarPoint B u =>
          developedConeCoord B u (sectorIndex B s) y.1) x :=
    (continuousAt_developedConeCoord_of_sameCell
      B u (sectorIndex B s) x.1 hxcell).comp
        continuousAt_subtype_val
  have hnhds :
      ∀ᶠ y in 𝓝 x, y.1 ∈ sectorStarPiece B s :=
    continuousAt_subtype_val.eventually
      ((isOpen_sectorStarPiece B s).mem_nhds hxpiece)
  apply hfixed.congr_of_eventuallyEq
  filter_upwards [hnhds] with y hy
  exact rawEndpointCoord_eq_on_piece B s y hy

end PolygonalEndpointRawCoordinate
end SdpBounds
