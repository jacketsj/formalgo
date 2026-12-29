import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Constructing a complex manifold from a finite compatible atlas

This is a small, general-purpose constructor.  It keeps the point-set
coverage and the analytic coordinate-change obligations explicit, and then
builds the corresponding `ChartedSpace` and `IsManifold` instances without
adding any global assumption.
-/

open scoped Manifold ContDiff Topology

namespace SdpBounds
namespace FiniteComplexAtlas

/-- Complete data for a finite complex-analytic atlas on an existing
topological space. -/
structure Data (M : Type*) [TopologicalSpace M] where
  Index : Type
  [indexFintype : Fintype Index]
  chart : Index → OpenPartialHomeomorph M ℂ
  cover : ∀ x : M, ∃ i : Index, x ∈ (chart i).source
  compatible :
    ∀ i j : Index,
      ContDiffOn ℂ ω
        (𝓘(ℂ) ∘ (chart i).symm ≫ₕ chart j ∘ 𝓘(ℂ).symm)
        (𝓘(ℂ).symm ⁻¹'
            ((chart i).symm ≫ₕ chart j).source ∩
          Set.range 𝓘(ℂ))

attribute [instance] Data.indexFintype

variable {M : Type*} [TopologicalSpace M]

/-- The charted-space structure selected from a finite atlas. -/
@[reducible] noncomputable def Data.toChartedSpace
    (A : Data M) : ChartedSpace ℂ M where
  atlas := Set.range A.chart
  chartAt x := A.chart (Classical.choose (A.cover x))
  mem_chart_source x :=
    Classical.choose_spec (A.cover x)
  chart_mem_atlas x :=
    ⟨Classical.choose (A.cover x), rfl⟩

/-- Every member of the supplied finite family is literally a member of
the constructed atlas, whether or not it was selected as `chartAt` at a
particular point. -/
theorem Data.chart_mem_atlas
    (A : Data M) (i : A.Index) :
    letI := A.toChartedSpace
    A.chart i ∈ atlas ℂ M := by
  letI := A.toChartedSpace
  exact ⟨i, rfl⟩

/-- Pairwise analytic compatibility supplies the complex-manifold
structure. -/
@[reducible] noncomputable def Data.toIsManifold
    (A : Data M) :
    letI := A.toChartedSpace
    IsManifold 𝓘(ℂ) ω M := by
  letI := A.toChartedSpace
  apply isManifold_of_contDiffOn 𝓘(ℂ) ω M
  intro e e' he he'
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := he'
  exact A.compatible i j

end FiniteComplexAtlas
end SdpBounds
