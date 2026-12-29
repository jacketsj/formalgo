import Jacobians.H1Genus
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Local holomorphy of the finite meromorphic representative

The upstream library proves that `holoRepr` is globally holomorphic when a
meromorphic function has no poles anywhere.  For the polygonal energy cells
we need the sharper local statement: nonnegative order at the point under
consideration is enough.  This file extracts exactly that pointwise theorem
from the already-proved chart-normal-form lemma.
-/

open scoped Manifold ContDiff Topology

namespace SdpBounds

open Jacobians Jacobians.Dolbeault

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]

/-- At a non-pole, the limit-repaired finite representative is
holomorphic as a map on the Riemann surface. -/
theorem MeromorphicFunction.mdifferentiableAt_holoRepr_of_orderNonneg
    (f : MeromorphicFunction X) {x : X}
    (hx : 0 ≤ f.orderAtPoint x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f.holoRepr x := by
  let φ := chartAt (H := ℂ) x
  have hReprAna :
      AnalyticAt ℂ (f.holoRepr ∘ φ.symm) (φ x) :=
    f.analyticAt_holoRepr_chartPullback_of_orderNonneg hx
  have hIM : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le le_top
  refine (mdifferentiableWithinAt_univ ..).mp ?_
  apply
    DifferentiableWithinAt.mdifferentiableWithinAt_of_comp_extChartAt_symm
  have hdiff :
      DifferentiableWithinAt ℂ (f.holoRepr ∘ φ.symm)
        Set.univ (φ x) :=
    hReprAna.differentiableWithinAt
  have hextpt : (extChartAt 𝓘(ℂ) x) x = φ x := by
    simp [φ, mfld_simps]
  have hextsymm :
      ⇑(extChartAt 𝓘(ℂ) x).symm = ⇑φ.symm := by
    funext z
    simp [φ, mfld_simps]
  rw [hextpt, hextsymm]
  apply hdiff.mono
  simp [Set.preimage_univ, mfld_simps]

/-- Read the local finite representative through any member of the complex
atlas, not only the preferred chart at the point. -/
theorem MeromorphicFunction.differentiableAt_holoRepr_comp_atlas_symm
    (f : MeromorphicFunction X)
    (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ atlas ℂ X)
    {z : ℂ} (hz : z ∈ e.target)
    (horder : 0 ≤ f.orderAtPoint (e.symm z)) :
    DifferentiableAt ℂ (f.holoRepr ∘ e.symm) z := by
  have hsymm :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
    mdifferentiableAt_atlas_symm he hz
  have hf :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f.holoRepr (e.symm z) :=
    mdifferentiableAt_holoRepr_of_orderNonneg f horder
  exact mdifferentiableAt_iff_differentiableAt.mp
    (hf.comp z hsymm)

end SdpBounds
