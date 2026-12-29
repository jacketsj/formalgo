import SdpBounds.Proofs.PolygonalDegreeEnergy
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Strict charts on one polygonal component

The quotient components are clopen.  Restricting each already-proved strict
polygon chart to a component therefore gives a genuine partial chart on the
component subtype.  These are the atlas members used by the local
meromorphic-energy argument.
-/

namespace SdpBounds
namespace PolygonalComponentStrictCharts

open PolygonalInteriorCharts
open PolygonalStrictCharts
open PolygonalSurfaceComponents

variable {G : Multigraph}

/-- A component fibre as an open subset of the full polygonal quotient. -/
def componentOpen
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    TopologicalSpace.Opens
      (PolygonalSurfaceQuotient.PolygonalSurface B) :=
  ⟨{x | componentMap B x = c},
    (isClopen_componentFiber B c).isOpen⟩

noncomputable instance componentOpenNonempty
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component) :
    Nonempty (componentOpen B c) := by
  obtain ⟨v, hv⟩ := B.rotationSystem.component_surjective c
  exact ⟨⟨PolygonalSurfaceQuotient.squareMap B v
      PolygonalSurfaceComponents.squareCenter, by
    simpa [componentOpen] using hv⟩⟩

/-- Strict square chart restricted to a fixed component. -/
noncomputable def squareChart
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : PolygonalEnergyCells.ComponentVertex B c) :
    OpenPartialHomeomorph (ComponentSurface B c) ℂ :=
  (PolygonalStrictCharts.squareChart B v).subtypeRestr
    (componentOpenNonempty B c)

/-- Strict band chart restricted to a fixed component. -/
noncomputable def bandChart
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : PolygonalEnergyCells.ComponentEdge B c) :
    OpenPartialHomeomorph (ComponentSurface B c) ℂ :=
  (PolygonalStrictCharts.bandChart B e).subtypeRestr
    (componentOpenNonempty B c)

/-- Strict cap-triangle chart restricted to a fixed component.  It is
allowed to have empty source when the indicated face belongs to a different
component; this uniform indexing is convenient for the finite atlas. -/
noncomputable def capTriangleChart
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    OpenPartialHomeomorph (ComponentSurface B c) ℂ :=
  (PolygonalStrictCharts.capTriangleChart B f d).subtypeRestr
    (componentOpenNonempty B c)

/-- Strict isolated-cap chart restricted to a fixed component. -/
noncomputable def isolatedCapChart
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : RibbonCellComplex.IsolatedVertex G) :
    OpenPartialHomeomorph (ComponentSurface B c) ℂ :=
  (PolygonalStrictCharts.isolatedCapChart B v).subtypeRestr
    (componentOpenNonempty B c)

/-- Square--band seam chart restricted to a fixed component. -/
noncomputable def squareBandSeamChart
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (d : G.Dart) :
    OpenPartialHomeomorph (ComponentSurface B c) ℂ :=
  (PolygonalStrictCharts.squareBandSeamChart B d).subtypeRestr
    (componentOpenNonempty B c)

/-- Band--cap seam chart restricted to a fixed component. -/
noncomputable def bandCapSeamChart
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    OpenPartialHomeomorph (ComponentSurface B c) ℂ :=
  (PolygonalStrictCharts.bandCapSeamChart B f d).subtypeRestr
    (componentOpenNonempty B c)

/-- Square--cap seam chart restricted to a fixed component. -/
noncomputable def squareCapSeamChart
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f)
    (i : PolygonalGlueClosed.PositiveSquareSegment B f d) :
    OpenPartialHomeomorph (ComponentSurface B c) ℂ :=
  (PolygonalStrictCharts.squareCapSeamChart B f d i).subtypeRestr
    (componentOpenNonempty B c)

/-- Cap--cap radial seam chart restricted to a fixed component. -/
noncomputable def capSeamChart
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (f : B.rotationSystem.Face)
    (d : RibbonCellComplex.FaceDart B.rotationSystem f) :
    OpenPartialHomeomorph (ComponentSurface B c) ℂ :=
  (PolygonalStrictCharts.capSeamChart B f d).subtypeRestr
    (componentOpenNonempty B c)

theorem squareChart_target
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : PolygonalEnergyCells.ComponentVertex B c) :
    (squareChart B c v).target =
      (PolygonalStrictCharts.squareChart B v).target := by
  ext z
  constructor
  · intro hz
    exact
      (PolygonalStrictCharts.squareChart B v).subtypeRestr_target_subset
        (componentOpenNonempty B c)
        (by simpa only [squareChart] using hz)
  · intro hz
    rw [← (PolygonalStrictCharts.squareChart B v).image_source_eq_target]
      at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hcomp : componentMap B x = c := by
      rw [PolygonalStrictCharts.squareChart_source] at hx
      obtain ⟨p, rfl⟩ := hx
      exact v.property
    let xs : componentOpen B c := ⟨x, hcomp⟩
    have hz' :=
      (PolygonalStrictCharts.squareChart B v).map_subtype_source
        (componentOpenNonempty B c) (x := xs) hx
    simpa only [squareChart] using hz'

theorem bandChart_target
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : PolygonalEnergyCells.ComponentEdge B c) :
    (bandChart B c e).target =
      (PolygonalStrictCharts.bandChart B e).target := by
  ext z
  constructor
  · intro hz
    exact
      (PolygonalStrictCharts.bandChart B e).subtypeRestr_target_subset
        (componentOpenNonempty B c)
        (by simpa only [bandChart] using hz)
  · intro hz
    rw [← (PolygonalStrictCharts.bandChart B e).image_source_eq_target]
      at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hcomp : componentMap B x = c := by
      rw [PolygonalStrictCharts.bandChart_source] at hx
      obtain ⟨p, rfl⟩ := hx
      exact e.property
    let xs : componentOpen B c := ⟨x, hcomp⟩
    have hz' :=
      (PolygonalStrictCharts.bandChart B e).map_subtype_source
        (componentOpenNonempty B c) (x := xs) hx
    simpa only [bandChart] using hz'

theorem squareChart_symm
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : PolygonalEnergyCells.ComponentVertex B c)
    {z : ℂ} (hz : z ∈ (squareChart B c v).target) :
    ((squareChart B c v).symm z : ComponentSurface B c).1 =
      (PolygonalStrictCharts.squareChart B v).symm z := by
  exact
    (PolygonalStrictCharts.squareChart B v).subtypeRestr_symm_apply
      (componentOpenNonempty B c) hz

theorem bandChart_symm
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : PolygonalEnergyCells.ComponentEdge B c)
    {z : ℂ} (hz : z ∈ (bandChart B c e).target) :
    ((bandChart B c e).symm z : ComponentSurface B c).1 =
      (PolygonalStrictCharts.bandChart B e).symm z := by
  exact
    (PolygonalStrictCharts.bandChart B e).subtypeRestr_symm_apply
      (componentOpenNonempty B c) hz

/-- The total square parameterization used by the energy theorem is the
inverse component chart on its strict domain. -/
theorem squareParameterization_eq_symm
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (v : PolygonalEnergyCells.ComponentVertex B c)
    {z : ℂ} (hz : z ∈ PolygonalDegreeEnergy.squareDomain B c v) :
    PolygonalDegreeEnergy.squareParameterization B c v z =
      (squareChart B c v).symm z := by
  have hzfull :
      z ∈ (PolygonalStrictCharts.squareChart B v).target := by
    simpa only [PolygonalDegreeEnergy.squareDomain,
      PolygonalEnergyCells.domain] using hz
  have hzcomp : z ∈ (squareChart B c v).target := by
    rw [squareChart_target]
    exact hzfull
  apply Subtype.ext
  rw [squareChart_symm B c v hzcomp]
  simp only [PolygonalDegreeEnergy.squareParameterization,
    PolygonalEnergyCells.parameterization, hzfull, dite_true]

/-- The total band parameterization used by the energy theorem is the
inverse component chart on its strict domain. -/
theorem bandParameterization_eq_symm
    (B : RibbonBlueprint G)
    (c : B.rotationSystem.Component)
    (e : PolygonalEnergyCells.ComponentEdge B c)
    {z : ℂ}
    (hz : z ∈ PolygonalEnergyCells.domain B c (Sum.inr e)) :
    PolygonalEnergyCells.parameterization B c (Sum.inr e) z =
      (bandChart B c e).symm z := by
  have hzfull :
      z ∈ (PolygonalStrictCharts.bandChart B e).target := by
    simpa only [PolygonalEnergyCells.domain] using hz
  have hzcomp : z ∈ (bandChart B c e).target := by
    rw [bandChart_target]
    exact hzfull
  apply Subtype.ext
  rw [bandChart_symm B c e hzcomp]
  simp only [PolygonalEnergyCells.parameterization, hzfull, dite_true]

end PolygonalComponentStrictCharts
end SdpBounds
