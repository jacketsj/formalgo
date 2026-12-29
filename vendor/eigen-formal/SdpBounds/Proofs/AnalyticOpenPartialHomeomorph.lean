import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Analytic partial homeomorphisms from a nonvanishing derivative
-/

open scoped ContDiff Manifold

namespace SdpBounds
namespace AnalyticOpenPartialHomeomorph

/-- A complex partial homeomorphism whose forward map is analytic with
nonzero derivative throughout its source belongs to the analytic structure
groupoid.  Analyticity of its actual inverse follows from the local analytic
inverse theorem and the partial-homeomorphism inverse identities. -/
theorem mem_of_analytic_deriv_ne_zero
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hanalytic : ∀ z ∈ e.source, AnalyticAt ℂ e z)
    (hderiv : ∀ z ∈ e.source, deriv e z ≠ 0) :
    e ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid,
    contDiffPregroupoid]
  simp only [modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, Set.preimage_id, Set.range_id,
    Set.inter_univ]
  constructor
  · intro z hz
    exact (hanalytic z hz).contDiffAt.contDiffWithinAt
  · intro y hy
    let x := e.symm y
    have hx : x ∈ e.source := e.map_target hy
    have hxy : e x = y := e.rightInvOn hy
    have hcomp :
        AnalyticAt ℂ (e.symm ∘ e) x := by
      apply analyticAt_id.congr
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      simp only [Function.comp_apply, id_eq]
      exact (e.leftInvOn hz).symm
    have hinv :
        AnalyticAt ℂ e.symm (e x) :=
      (analyticAt_comp_iff_of_deriv_ne_zero
        (hanalytic x hx) (hderiv x hx)).mp hcomp
    rw [hxy] at hinv
    exact hinv.contDiffAt.contDiffWithinAt

end AnalyticOpenPartialHomeomorph
end SdpBounds
