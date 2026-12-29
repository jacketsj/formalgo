import SdpBounds.Proofs.PolygonalStrictCharts
import SdpBounds.Proofs.PolygonalSurfaceComponents

/-!
# Disjoint planar coordinates for the energy-carrying cells

Only vertex squares and edge bands occur in the cell energy used by the
SDP estimate.  This file packages their strict interiors as one finite
family of open subsets of `ℂ`, parameterized into a fixed rotation-system
component.  It also proves that the tagged union of those
parameterizations is injective.  Thus a meromorphic fibre can count all
square and band sheets at once.
-/

namespace SdpBounds
namespace PolygonalEnergyCells

open PolygonalInteriorCharts
open PolygonalPlanarCoordinates
open PolygonalStrictCharts
open PolygonalSurfaceComponents
open PolygonalSurfaceInteriors
open PolygonalSurfaceQuotient

variable {G : Multigraph}

abbrev ComponentVertex
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :=
  {v : G.Vertex // B.rotationSystem.componentOf v = c}

abbrev ComponentEdge
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :=
  {e : G.Edge //
    B.rotationSystem.componentOf (G.source e) = c}

/-- The finite family of cells whose coordinate derivatives enter the
ribbon energy. -/
abbrev EnergyCell
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :=
  ComponentVertex B c ⊕ ComponentEdge B c

noncomputable instance energyCellFintype
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Fintype (EnergyCell B c) :=
  Fintype.ofFinite _

noncomputable instance energyCellDecidableEq
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    DecidableEq (EnergyCell B c) :=
  Classical.decEq _

/-- The open complex coordinate domain of an energy cell. -/
noncomputable def domain
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    EnergyCell B c → Set ℂ
  | Sum.inl v => (squareChart B v).target
  | Sum.inr e => (bandChart B e).target

theorem isOpen_domain
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (i : EnergyCell B c) :
    IsOpen (domain B c i) := by
  cases i with
  | inl v => exact (squareChart B v).open_target
  | inr e => exact (bandChart B e).open_target

noncomputable def basePoint
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    ComponentSurface B c :=
  let v : G.Vertex :=
    Classical.choose (B.rotationSystem.component_surjective c)
  ⟨squareMap B v squareCenter,
    Classical.choose_spec
      (B.rotationSystem.component_surjective c)⟩

/-- Inverse planar coordinate, restricted to the chosen component.
Outside its open coordinate domain it is assigned an irrelevant fixed
base point so that it is a total function. -/
noncomputable def parameterization
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (i : EnergyCell B c) (z : ℂ) :
    ComponentSurface B c := by
  classical
  cases i with
  | inl v =>
      by_cases hz : z ∈ (squareChart B v).target
      · refine ⟨(squareChart B v).symm z, ?_⟩
        rw [squareChart_target] at hz
        obtain ⟨p, rfl⟩ := hz
        rw [squareChart_symm_openUnitSquareCoord]
        exact v.property
      · exact basePoint B c
  | inr e =>
      by_cases hz : z ∈ (bandChart B e).target
      · refine ⟨(bandChart B e).symm z, ?_⟩
        rw [bandChart_target] at hz
        obtain ⟨p, rfl⟩ := hz
        rw [bandChart_symm_openBandCoord]
        exact e.property
      · exact basePoint B c

theorem parameterization_square_coord
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : ComponentVertex B c)
    (p : OpenUnitSquareCell) :
    parameterization B c (Sum.inl v)
        (openUnitSquareCoord p) =
      ⟨openSquareMap B v p, by simpa [openSquareMap] using v.property⟩ := by
  apply Subtype.ext
  simp [parameterization, squareChart_target,
    squareChart_symm_openUnitSquareCoord]

theorem parameterization_band_coord
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : ComponentEdge B c)
    (p : OpenBandRectangleCell B e) :
    parameterization B c (Sum.inr e)
        (openBandCoord B e p) =
      ⟨openBandMap B e p, by simpa [openBandMap] using e.property⟩ := by
  apply Subtype.ext
  simp [parameterization, bandChart_target,
    bandChart_symm_openBandCoord]

/-- Equality of two strict square points in the polygonal quotient remembers
both the square label and its Euclidean point.  This is exported for the
separate collar--band--collar strip atlas. -/
theorem openSquareMap_eq
    (B : RibbonBlueprint G)
    {v w : G.Vertex} {p q : OpenUnitSquareCell}
    (h : openSquareMap B v p = openSquareMap B w q) :
    v = w ∧ HEq p q := by
  have hraw :=
    rawSquare_eq_of_quotient_eq B v w p q p.property h
  simp only [rawSquare, Sum.inl.injEq, Sigma.mk.injEq] at hraw
  obtain ⟨hvw, hpq⟩ := hraw
  subst w
  refine ⟨rfl, ?_⟩
  exact heq_of_eq (Subtype.ext (eq_of_heq hpq))

/-- Equality of two strict band points in the polygonal quotient remembers
both the band label and its Euclidean point. -/
theorem openBandMap_eq
    (B : RibbonBlueprint G)
    {e k : G.Edge}
    {p : OpenBandRectangleCell B e}
    {q : OpenBandRectangleCell B k}
    (h : openBandMap B e p = openBandMap B k q) :
    e = k ∧ HEq p q := by
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawBand B e p) (rawBand B k q) :=
    Quotient.exact h
  have hraw :=
    (eq_of_eqvGen_openBand B e p p.property heqv).symm
  simp only [rawBand, Sum.inr.injEq, Sum.inl.injEq,
    Sigma.mk.injEq] at hraw
  obtain ⟨hek, hpq⟩ := hraw
  subst k
  refine ⟨rfl, ?_⟩
  exact heq_of_eq (Subtype.ext (eq_of_heq hpq))

/-- A strict square point is never identified with a strict band point. -/
theorem openSquareMap_ne_openBandMap
    (B : RibbonBlueprint G)
    (v : G.Vertex) (e : G.Edge)
    (p : OpenUnitSquareCell)
    (q : OpenBandRectangleCell B e) :
    openSquareMap B v p ≠ openBandMap B e q := by
  intro h
  have heqv :
      Relation.EqvGen (ElementaryGlue B)
        (rawSquare B v p) (rawBand B e q) :=
    Quotient.exact h
  have hraw :=
    eq_of_eqvGen_openSquare B v p p.property heqv
  simp [rawSquare, rawBand] at hraw

/-- The tagged union of strict square and band coordinates embeds in the
component surface. -/
theorem parameterization_injOn
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Set.InjOn
      (fun p : EnergyCell B c × ℂ =>
        parameterization B c p.1 p.2)
      {p | p.2 ∈ domain B c p.1} := by
  classical
  intro p hp q hq hpq
  rcases p with ⟨i, z⟩
  rcases q with ⟨j, w⟩
  cases i with
  | inl v =>
      change z ∈ (squareChart B v).target at hp
      rw [squareChart_target] at hp
      obtain ⟨ps, rfl⟩ := hp
      change
        parameterization B c (Sum.inl v)
            (openUnitSquareCoord ps) =
          parameterization B c j w at hpq
      rw [parameterization_square_coord] at hpq
      cases j with
      | inl u =>
          change w ∈ (squareChart B u).target at hq
          rw [squareChart_target] at hq
          obtain ⟨qs, rfl⟩ := hq
          rw [parameterization_square_coord] at hpq
          have hval :
              openSquareMap B v ps =
                openSquareMap B u qs :=
            congrArg Subtype.val hpq
          obtain ⟨hvu, hpqu⟩ := openSquareMap_eq B hval
          have hvu' : v = u := Subtype.ext hvu
          subst u
          have hpq' : ps = qs := eq_of_heq hpqu
          subst qs
          rfl
      | inr e =>
          change w ∈ (bandChart B e).target at hq
          rw [bandChart_target] at hq
          obtain ⟨qs, rfl⟩ := hq
          rw [parameterization_band_coord] at hpq
          exact False.elim
            (openSquareMap_ne_openBandMap B v e ps qs
              (congrArg Subtype.val hpq))
  | inr e =>
      change z ∈ (bandChart B e).target at hp
      rw [bandChart_target] at hp
      obtain ⟨ps, rfl⟩ := hp
      change
        parameterization B c (Sum.inr e)
            (openBandCoord B e ps) =
          parameterization B c j w at hpq
      rw [parameterization_band_coord] at hpq
      cases j with
      | inl v =>
          change w ∈ (squareChart B v).target at hq
          rw [squareChart_target] at hq
          obtain ⟨qs, rfl⟩ := hq
          rw [parameterization_square_coord] at hpq
          exact False.elim
            (openSquareMap_ne_openBandMap B v e qs ps
              (congrArg Subtype.val hpq).symm)
      | inr k =>
          change w ∈ (bandChart B k).target at hq
          rw [bandChart_target] at hq
          obtain ⟨qs, rfl⟩ := hq
          rw [parameterization_band_coord] at hpq
          have hval :
              openBandMap B e ps =
                openBandMap B k qs :=
            congrArg Subtype.val hpq
          obtain ⟨hek, hpqk⟩ := openBandMap_eq B hval
          have hek' : e = k := Subtype.ext hek
          subst k
          have hpq' : ps = qs := eq_of_heq hpqk
          subst qs
          rfl

end PolygonalEnergyCells
end SdpBounds
