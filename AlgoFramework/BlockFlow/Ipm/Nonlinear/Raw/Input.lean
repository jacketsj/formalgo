import BlockFlow.Ipm.Nonlinear.Parameters.Rounded
import BlockFlow.Ipm.Nonlinear.Call

/-! # Numerical refinement data without cut certificates

Only pointwise arithmetic guards are needed to construct the saddle system.
In particular any list of cuts can be used, regardless of cut quality.
-/
namespace BlockFlow.Ipm.Nonlinear.Raw

open Driver Loop Saddle Gen.Curvature

variable {I : BlockInstance} (d : Problem I)

abbrev Cuts (I : BlockInstance) := List (Finset (Fin (I.n + I.m)))

noncomputable abbrev point (s : IpmState I) := trimState s (multipliers d.R s)

structure Ready (s : IpmState I) : Prop where
  range : InRange I d.R (point d s).X
  trimmed : ∀ j, I.P (I.flowOf (point d s).X) j ≤ 3 * I.loadOf (point d s).X j
  budget : 0 < (point d s).Γ
  scale : 0 ≤ s.st.tau

theorem ready {p r} {s : IpmState I}
    (hs : ActiveInv d.schedule (costGrad I.totalCost) d.ε p r s) : Ready d s := by
  have h := active_trim_invariant d.curvature d.edges hs (d.trim hs)
  exact ⟨d.inRange hs (d.trim hs), h.trimmed, h.gamma_pos, hs.ipm.1.tau_pos.le⟩

noncomputable def params (s : IpmState I) (q : ℝ) (cs : Cuts I) :=
  Parameters.roundedRefineParameters I.m (point d s).Γ d.L d.ε q (refineDimension I cs.length)

-- Sketch: The point checks give the hypotheses for the saddle
-- map. No quality or overlap assumption occurs in these hypotheses.
theorem safe {s : IpmState I} (h : Ready d s) {q : ℝ} (hq : 0 ≤ q) (cs : Cuts I) :
    let p := params d s q cs
    Hyp I (point d s).X cs (costGrad I.totalCost) p.h p.alpha p.mu := by
  let p := params d s q cs
  have hm := zero_lt_one.trans_le d.edges
  have hp : p.Valid I.m (point d s).Γ d.L d.ε q (refineDimension I cs.length) :=
    Parameters.rounded_refine_parameters_valid hm h.budget d.curvature.1 d.eps_pos hq
      (by unfold refineDimension; positivity)
  have hu := p.mu_bounds hp d.curvature.1 d.eps_pos d.eps_le hq
  exact ⟨h.range.pos, h.trimmed, p.h_pos hp hm h.budget,
    zero_lt_one.trans_le (p.alpha_ge_one hp d.curvature.1 d.eps_pos d.eps_le hq),
    hu.1, hu.2, gradLocal_costGrad d.curvature, gradMono_costGrad d.curvature⟩

end BlockFlow.Ipm.Nonlinear.Raw
