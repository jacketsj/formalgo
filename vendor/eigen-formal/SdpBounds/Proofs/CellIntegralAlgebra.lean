import SdpBounds.Proofs.PolygonalCellPaths

/-!
# Endpoint algebra for integrals inside a convex cell

After a convex polygon is mapped continuously into a Riemann surface,
primitive-continuation integration inside that polygon is an endpoint
difference.  The lemmas here package the resulting zero, reversal, and
telescoping identities without imposing smoothness on any path.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace SdpBounds
namespace CellIntegralAlgebra

open Jacobians
open PathPrimitiveAlgebra
open PolygonalCellPaths

variable
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E}

/-- Integral of the canonical affine path between two points in a convex
cell after mapping the cell into the surface. -/
noncomputable def cellIntegral
    (η : HolomorphicOneForms X)
    (hs : Convex ℝ s)
    (F : s → X) (hF : Continuous F)
    (p q : s) : ℂ :=
  pathPrimValue η
    ((convexPath hs p q).map hF).extend
    ((convexPath hs p q).map hF).continuous_extend.continuousOn

/-- Every path in the same convex cell has the canonical endpoint
integral. -/
theorem pathPrimValue_eq_cellIntegral
    (η : HolomorphicOneForms X)
    (hs : Convex ℝ s)
    (F : s → X) (hF : Continuous F)
    {p q : s} (a : Path p q) :
    pathPrimValue η (a.map hF).extend
        (a.map hF).continuous_extend.continuousOn =
      cellIntegral η hs F hF p q :=
  pathPrimValue_eq_of_homotopic η
    (mapped_convexPaths_homotopic hs a
      (convexPath hs p q) F hF)

@[simp] theorem cellIntegral_self
    (η : HolomorphicOneForms X)
    (hs : Convex ℝ s)
    (F : s → X) (hF : Continuous F)
    (p : s) :
    cellIntegral η hs F hF p p = 0 := by
  unfold cellIntegral
  have hhom :
      Path.Homotopic
        ((convexPath hs p p).map hF)
        (Path.refl (F p)) := by
    have hconst :
        convexPath hs p p = Path.refl p := by
      ext t
      simp [convexPath_apply]
    rw [hconst]
    rfl
  rw [pathPrimValue_eq_of_homotopic η hhom,
    pathPrimValue_refl]

theorem cellIntegral_symm
    (η : HolomorphicOneForms X)
    (hs : Convex ℝ s)
    (F : s → X) (hF : Continuous F)
    (p q : s) :
    cellIntegral η hs F hF q p =
      -cellIntegral η hs F hF p q := by
  let a := convexPath hs p q
  have h :=
    pathPrimValue_eq_cellIntegral η hs F hF a.symm
  have hmap :
      a.symm.map hF = (a.map hF).symm := by
    ext t
    rfl
  rw [hmap, pathPrimValue_symm] at h
  calc
    cellIntegral η hs F hF q p =
        -pathPrimValue η (a.map hF).extend
          (a.map hF).continuous_extend.continuousOn := h.symm
    _ = -cellIntegral η hs F hF p q := by
      rw [pathPrimValue_eq_cellIntegral η hs F hF a]

/-- Chasles/telescoping identity for three points of one convex cell. -/
theorem cellIntegral_add
    (η : HolomorphicOneForms X)
    (hs : Convex ℝ s)
    (F : s → X) (hF : Continuous F)
    (p q r : s) :
    cellIntegral η hs F hF p q +
        cellIntegral η hs F hF q r =
      cellIntegral η hs F hF p r := by
  let a := convexPath hs p q
  let b := convexPath hs q r
  have h :=
    pathPrimValue_eq_cellIntegral η hs F hF (a.trans b)
  rw [Path.map_trans, pathPrimValue_trans] at h
  simpa only [
    pathPrimValue_eq_cellIntegral η hs F hF a,
    pathPrimValue_eq_cellIntegral η hs F hF b] using h

theorem cellIntegral_sub
    (η : HolomorphicOneForms X)
    (hs : Convex ℝ s)
    (F : s → X) (hF : Continuous F)
    (o p q : s) :
    cellIntegral η hs F hF p q =
      cellIntegral η hs F hF o q -
        cellIntegral η hs F hF o p := by
  have h := cellIntegral_add η hs F hF o p q
  linear_combination h

/-- The oriented boundary of a triangle in one convex cell has zero
integral. -/
theorem cellIntegral_triangle
    (η : HolomorphicOneForms X)
    (hs : Convex ℝ s)
    (F : s → X) (hF : Continuous F)
    (p q r : s) :
    cellIntegral η hs F hF p q +
        cellIntegral η hs F hF q r +
        cellIntegral η hs F hF r p = 0 := by
  rw [cellIntegral_add η hs F hF p q r,
    cellIntegral_symm η hs F hF p r]
  ring

end CellIntegralAlgebra
end SdpBounds
