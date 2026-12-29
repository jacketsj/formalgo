import SdpBounds.Proofs.PolygonalComponentFlatCover

/-!
# Finite endpoint classes of the polygonal quotient

Every possible non-flat point of the polygonal surface is the image of an
endpoint of one of the finitely many paired sides.  This file packages those
endpoint occurrences and quotients them by equality in the already-constructed
polygonal surface.  The resulting finite type is an exact, duplication-free
index for the exceptional quotient points.
-/

namespace SdpBounds
namespace PolygonalEndpointCombinatorics

open Multigraph
open PolygonalSurfaceQuotient

variable {G : Multigraph}

/-- A paired side, one of its two raw occurrences, and one of its two
endpoints. -/
abbrev EndpointFlag (B : RibbonBlueprint G) :=
  PolygonalGlueClosed.GlueIndex B × Bool × Bool

/-- The literal raw-cell point represented by an endpoint flag. -/
noncomputable def rawPoint
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    RawCell B :=
  PolygonalGlueClosed.glueSide B p.1 p.2.1
    (PolygonalGlueClosed.glueEndpointParam B p.1 p.2.2)

/-- The point of the polygonal quotient represented by an endpoint flag. -/
noncomputable def quotientPoint
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    PolygonalSurface B :=
  quotientMap B (rawPoint B p)

/-- Crossing the paired side while keeping the same endpoint. -/
def across
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    EndpointFlag B :=
  (p.1, !p.2.1, p.2.2)

@[simp]
theorem across_across
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    across B (across B p) = p := by
  rcases p with ⟨j, right, terminal⟩
  cases right <;> rfl

theorem quotientPoint_across
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    quotientPoint B (across B p) = quotientPoint B p := by
  exact PolygonalGlueClosed.quotientMap_glueSide_eq
    B p.1
      (PolygonalGlueClosed.glueEndpointParam B p.1 p.2.2)
      (!p.2.1) p.2.1

/-- Equality in the polygonal quotient is the endpoint-vertex equivalence
relation. -/
def endpointSetoid (B : RibbonBlueprint G) :
    Setoid (EndpointFlag B) where
  r p q := quotientPoint B p = quotientPoint B q
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h₁ h₂ => h₁.trans h₂
  }

/-- The finite set of actual polygonal vertices, with duplicate side
occurrences removed. -/
abbrev EndpointVertex (B : RibbonBlueprint G) :=
  Quotient (endpointSetoid B)

noncomputable instance endpointVertexFintype
    (B : RibbonBlueprint G) :
    Fintype (EndpointVertex B) :=
  Fintype.ofFinite _

/-- The underlying point of the polygonal surface. -/
noncomputable def vertexPoint
    (B : RibbonBlueprint G) :
    EndpointVertex B → PolygonalSurface B :=
  Quotient.lift (quotientPoint B) (fun _ _ h => h)

@[simp]
theorem vertexPoint_mk
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    vertexPoint B (Quotient.mk (endpointSetoid B) p) =
      quotientPoint B p :=
  rfl

theorem injective_vertexPoint
    (B : RibbonBlueprint G) :
    Function.Injective (vertexPoint B) := by
  intro u v h
  induction u using Quotient.inductionOn with
  | _ p =>
      induction v using Quotient.inductionOn with
      | _ q =>
          exact Quotient.sound h

theorem range_rawPoint
    (B : RibbonBlueprint G) :
    Set.range (rawPoint B) =
      PolygonalGlueClosed.glueEndpointSet B := by
  rfl

theorem range_quotientPoint
    (B : RibbonBlueprint G) :
    Set.range (quotientPoint B) =
      PolygonalComponentFlatCover.exceptionalQuotientSet B := by
  rw [PolygonalComponentFlatCover.exceptionalQuotientSet_eq_endpoint_image,
    ← range_rawPoint]
  exact Set.range_comp' (quotientMap B) (rawPoint B)

theorem range_vertexPoint
    (B : RibbonBlueprint G) :
    Set.range (vertexPoint B) =
      PolygonalComponentFlatCover.exceptionalQuotientSet B := by
  apply Set.Subset.antisymm
  · rintro z ⟨u, rfl⟩
    induction u using Quotient.inductionOn with
    | _ p =>
        rw [vertexPoint_mk]
        rw [← range_quotientPoint]
        exact ⟨p, rfl⟩
  · intro z hz
    rw [← range_quotientPoint] at hz
    obtain ⟨p, rfl⟩ := hz
    exact ⟨Quotient.mk (endpointSetoid B) p, rfl⟩

/-- The unique endpoint vertex underlying an exceptional quotient point. -/
noncomputable def vertexOfExceptional
    (B : RibbonBlueprint G)
    (z : PolygonalComponentFlatCover.exceptionalQuotientSet B) :
    EndpointVertex B :=
  Classical.choose (by
    show z.1 ∈ Set.range (vertexPoint B)
    rw [range_vertexPoint]
    exact z.property)

theorem vertexPoint_vertexOfExceptional
    (B : RibbonBlueprint G)
    (z : PolygonalComponentFlatCover.exceptionalQuotientSet B) :
    vertexPoint B (vertexOfExceptional B z) = z.1 :=
  Classical.choose_spec (by
    show z.1 ∈ Set.range (vertexPoint B)
    rw [range_vertexPoint]
    exact z.property)

/-- The finite endpoint-vertex type is in bijection with the exceptional
subset of the polygonal surface. -/
noncomputable def endpointVertexEquiv
    (B : RibbonBlueprint G) :
    EndpointVertex B ≃
      PolygonalComponentFlatCover.exceptionalQuotientSet B where
  toFun u := ⟨vertexPoint B u, by
    rw [← range_vertexPoint]
    exact ⟨u, rfl⟩⟩
  invFun := vertexOfExceptional B
  left_inv u :=
    injective_vertexPoint B
      (vertexPoint_vertexOfExceptional B
        ⟨vertexPoint B u, by
          rw [← range_vertexPoint]
          exact ⟨u, rfl⟩⟩)
  right_inv z :=
    Subtype.ext (vertexPoint_vertexOfExceptional B z)

/-- A distinct raw polygonal point incident with an actual endpoint
vertex.  A single raw point may occur as the endpoint of two parametrized
sides; using raw points rather than flags removes that duplication. -/
abbrev IncidentRawEndpoint
    (B : RibbonBlueprint G) (u : EndpointVertex B) :=
  {x : RawCell B //
    x ∈ PolygonalGlueClosed.glueEndpointSet B ∧
      quotientMap B x = vertexPoint B u}

noncomputable instance incidentRawEndpointFintype
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Fintype (IncidentRawEndpoint B u) :=
  (PolygonalGlueClosed.glueEndpointSet_finite B).subset
    (fun _ hx => hx.1) |>.fintype

noncomputable instance incidentRawEndpointNonempty
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    Nonempty (IncidentRawEndpoint B u) := by
  induction u using Quotient.inductionOn with
  | _ p =>
      exact ⟨⟨rawPoint B p,
        ⟨by
          rw [← range_rawPoint]
          exact ⟨p, rfl⟩,
        rfl⟩⟩⟩

theorem incidentRawEndpoint_card_pos
    (B : RibbonBlueprint G) (u : EndpointVertex B) :
    0 < Fintype.card (IncidentRawEndpoint B u) :=
  Fintype.card_pos

/-- Every endpoint flag supplies its raw occurrence in the corresponding
endpoint vertex. -/
noncomputable def incidentOfFlag
    (B : RibbonBlueprint G) (p : EndpointFlag B) :
    IncidentRawEndpoint B
      (Quotient.mk (endpointSetoid B) p) :=
  ⟨rawPoint B p,
    ⟨by
      rw [← range_rawPoint]
      exact ⟨p, rfl⟩,
    rfl⟩⟩

end PolygonalEndpointCombinatorics
end SdpBounds
