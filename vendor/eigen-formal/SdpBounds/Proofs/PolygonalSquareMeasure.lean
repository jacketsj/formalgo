import SdpBounds.Proofs.PolygonalSurfaceInteriors
import SdpBounds.Proofs.VertexSquareMeasure

/-!
# The vertex-square measure on the literal polygonal quotient

The canonical map of a closed square need not be globally injective at its
boundary, because boundary points are deliberately glued to bands and caps.
Its strict interior is injective by
`PolygonalSurfaceInteriors.squareMap_injective_on_open`.  The exceptional
boundary has product area zero, so every point-fibre of the closed-square
map is null.  This gives the exact chart package required by Hersch
centering without assuming a topological embedding.
-/

open scoped unitInterval

namespace SdpBounds
namespace PolygonalSquareMeasure

open MeasureTheory
open PolygonalSurfaceQuotient
open PolygonalSurfaceInteriors

variable {G : Multigraph}

noncomputable instance polygonalSurfaceMeasurableSpace
    (B : RibbonBlueprint G) :
    MeasurableSpace (PolygonalSurface B) :=
  borel (PolygonalSurface B)

instance polygonalSurfaceBorelSpace
    (B : RibbonBlueprint G) :
    BorelSpace (PolygonalSurface B) :=
  ⟨rfl⟩

/-- The evident identification of the probability unit square with the
closed Euclidean square cell. -/
def unitSquareCell
    (p : unitInterval × unitInterval) :
    RibbonBandGluing.UnitSquareCell :=
  ⟨((p.1 : ℝ), (p.2 : ℝ)), by
    exact ⟨p.1.property.1, p.1.property.2,
      p.2.property.1, p.2.property.2⟩⟩

theorem continuous_unitSquareCell :
    Continuous unitSquareCell :=
  Continuous.subtype_mk (by fun_prop) _

theorem unitSquareCell_injective :
    Function.Injective unitSquareCell := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (fun z => z.1.1) h
  · apply Subtype.ext
    exact congrArg (fun z => z.1.2) h

/-- The four sides of the probability square. -/
def OnBoundary (p : unitInterval × unitInterval) : Prop :=
  (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 ∨
    (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1

private def zeroPoint : unitInterval := ⟨0, by simp⟩

private def onePoint : unitInterval := ⟨1, by simp⟩

private def zeroSide : Set unitInterval := {zeroPoint}

private def oneSide : Set unitInterval := {onePoint}

private theorem mem_zeroSide_iff (x : unitInterval) :
    x ∈ zeroSide ↔ (x : ℝ) = 0 := by
  change x ∈ ({zeroPoint} : Set unitInterval) ↔ _
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    apply Subtype.ext
    exact h

private theorem mem_oneSide_iff (x : unitInterval) :
    x ∈ oneSide ↔ (x : ℝ) = 1 := by
  change x ∈ ({onePoint} : Set unitInterval) ↔ _
  rw [Set.mem_singleton_iff]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    apply Subtype.ext
    exact h

private theorem onBoundary_set_eq :
    {p : unitInterval × unitInterval | OnBoundary p} =
      (zeroSide ×ˢ Set.univ) ∪ (oneSide ×ˢ Set.univ) ∪
        (Set.univ ×ˢ zeroSide) ∪ (Set.univ ×ˢ oneSide) := by
  ext p
  simp only [Set.mem_setOf_eq, OnBoundary, Set.mem_union,
    Set.mem_prod, Set.mem_univ, and_true, true_and,
    mem_zeroSide_iff, mem_oneSide_iff]
  tauto

theorem measurableSet_onBoundary :
    MeasurableSet {p : unitInterval × unitInterval | OnBoundary p} := by
  rw [onBoundary_set_eq]
  change MeasurableSet
    (({zeroPoint} ×ˢ Set.univ) ∪
      ({onePoint} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {zeroPoint}) ∪
      (Set.univ ×ˢ {onePoint}))
  exact
    ((((MeasurableSet.singleton zeroPoint).prod
      MeasurableSet.univ).union
      ((MeasurableSet.singleton onePoint).prod
        MeasurableSet.univ)).union
      (MeasurableSet.univ.prod
        (MeasurableSet.singleton zeroPoint))).union
      (MeasurableSet.univ.prod
        (MeasurableSet.singleton onePoint))

/-- The boundary of the probability square has product area zero. -/
theorem squareMeasure_onBoundary :
    SquareEstimate.squareMeasure
      {p : unitInterval × unitInterval | OnBoundary p} = 0 := by
  have hs0 : (volume : Measure unitInterval) zeroSide = 0 :=
    measure_singleton zeroPoint
  have hs1 : (volume : Measure unitInterval) oneSide = 0 :=
    measure_singleton onePoint
  rw [onBoundary_set_eq]
  apply measure_union_null
  · apply measure_union_null
    · apply measure_union_null
      · rw [SquareEstimate.squareMeasure, Measure.prod_prod,
          hs0, zero_mul]
      · rw [SquareEstimate.squareMeasure, Measure.prod_prod,
          hs1, zero_mul]
    · rw [SquareEstimate.squareMeasure, Measure.prod_prod,
        hs0, mul_zero]
  · rw [SquareEstimate.squareMeasure, Measure.prod_prod,
      hs1, mul_zero]

theorem open_of_not_onBoundary
    {p : unitInterval × unitInterval}
    (hp : ¬ OnBoundary p) :
    InOpenUnitSquare (unitSquareCell p) := by
  have hx0 : (p.1 : ℝ) ≠ 0 := by
    intro h
    exact hp (Or.inl h)
  have hx1 : (p.1 : ℝ) ≠ 1 := by
    intro h
    exact hp (Or.inr (Or.inl h))
  have hy0 : (p.2 : ℝ) ≠ 0 := by
    intro h
    exact hp (Or.inr (Or.inr (Or.inl h)))
  have hy1 : (p.2 : ℝ) ≠ 1 := by
    intro h
    exact hp (Or.inr (Or.inr (Or.inr h)))
  exact ⟨lt_of_le_of_ne p.1.property.1 (Ne.symm hx0),
    lt_of_le_of_ne p.1.property.2 hx1,
    lt_of_le_of_ne p.2.property.1 (Ne.symm hy0),
    lt_of_le_of_ne p.2.property.2 hy1⟩

/-- A fibre of a canonical closed-square map consists of boundary points
and at most one strict-interior point. -/
theorem square_fibre_subset_boundary_union_singleton
    (B : RibbonBlueprint G) (v : G.Vertex)
    (x : PolygonalSurface B)
    {p₀ : unitInterval × unitInterval}
    (hp₀ :
      squareMap B v (unitSquareCell p₀) = x)
    (hp₀open : ¬ OnBoundary p₀) :
    (fun p : unitInterval × unitInterval =>
        squareMap B v (unitSquareCell p)) ⁻¹' ({x} : Set _) ⊆
      {p | OnBoundary p} ∪ {p₀} := by
  intro p hp
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
  by_cases hboundary : OnBoundary p
  · exact Set.mem_union_left _ hboundary
  · apply Set.mem_union_right
    simp only [Set.mem_singleton_iff]
    apply unitSquareCell_injective
    apply squareMap_injective_on_open B v
    · exact open_of_not_onBoundary hboundary
    · exact open_of_not_onBoundary hp₀open
    · exact hp.trans hp₀.symm

/-- Every point-fibre of a canonical square map has square area zero. -/
theorem square_fibre_null
    (B : RibbonBlueprint G) (v : G.Vertex)
    (x : PolygonalSurface B) :
    SquareEstimate.squareMeasure
      ((fun p : unitInterval × unitInterval =>
          squareMap B v (unitSquareCell p)) ⁻¹'
        ({x} : Set _)) = 0 := by
  let fibre : Set (unitInterval × unitInterval) :=
    (fun p => squareMap B v (unitSquareCell p)) ⁻¹' {x}
  by_cases hopen :
      ∃ p₀ ∈ fibre, ¬ OnBoundary p₀
  · obtain ⟨p₀, hp₀, hp₀open⟩ := hopen
    apply measure_mono_null
      (square_fibre_subset_boundary_union_singleton
        B v x hp₀ hp₀open)
    rw [measure_union_null squareMeasure_onBoundary
      (measure_singleton p₀)]
  · apply measure_mono_null
      (show fibre ⊆ {p | OnBoundary p} by
        intro p hp
        by_contra hpboundary
        exact hopen ⟨p, hp, hpboundary⟩)
    exact squareMeasure_onBoundary

/-- Canonical vertex-square parameterizations of the polygonal quotient,
with atomlessness proved from the literal gluing relation. -/
noncomputable def canonicalCharts
    (B : RibbonBlueprint G) :
    VertexSquareMeasure.Charts G (PolygonalSurface B) where
  toFun := fun v p => squareMap B v (unitSquareCell p)
  measurable := fun v =>
    ((continuous_squareMap B v).comp
      continuous_unitSquareCell).measurable
  null_fibre := square_fibre_null B

end PolygonalSquareMeasure
end SdpBounds
