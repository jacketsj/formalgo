import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Complex-affine partial homeomorphisms are analytic

This elementary lemma is the common analytic endpoint of all literal
polygonal seam calculations.  It proves both directions of a coordinate
change, as required by the structure groupoid.
-/

open scoped ContDiff Manifold

namespace SdpBounds
namespace ComplexAffineGroupoid

/-- A partial homeomorphism of `ℂ` which is the restriction of a
nonconstant complex-affine map belongs to the analytic groupoid. -/
theorem mem_of_eq_affine
    (e : OpenPartialHomeomorph ℂ ℂ)
    (a b : ℂ)
    (ha : a ≠ 0)
    (he : ∀ z ∈ e.source, e z = a * z + b) :
    e ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid,
    contDiffPregroupoid]
  simp only [modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, Set.preimage_id, Set.range_id,
    Set.inter_univ]
  constructor
  · exact
      (by fun_prop :
        ContDiff ℂ ω (fun z : ℂ => a * z + b)).contDiffOn.congr he
  · have hinv :
        ∀ z ∈ e.target, e.symm z = (z - b) / a := by
      intro z hz
      let x := e.symm z
      have hx : x ∈ e.source := e.map_target hz
      have hright : e x = z := e.rightInvOn hz
      have hax : a * x + b = z := (he x hx).symm.trans hright
      apply (eq_div_iff ha).2
      dsimp only [x] at hax ⊢
      calc
        e.symm z * a = a * e.symm z := mul_comm _ _
        _ = z - b := (eq_sub_iff_add_eq).2 hax
    exact
      (by fun_prop :
        ContDiff ℂ ω (fun z : ℂ => (z - b) / a)).contDiffOn.congr
          hinv

end ComplexAffineGroupoid
end SdpBounds
