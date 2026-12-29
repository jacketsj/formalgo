import BlockFlow.Ipm.Nonlinear.Parameters.RoundedSize
import BlockFlow.Ipm.Nonlinear.Refine.CallPlan
import BlockFlow.Ipm.Driver.CutDegree
import BlockFlow.Ipm.Driver.BudgetSize

/-!
# Sizes of the live nonlinear refinement parameters

Paper §§5.2–6. Retain the sparse dimension and actual condition factor
for the leading iteration count. Coarser polynomial bounds in the
dyadic input scale are used only in logarithmic precision estimates.
-/

namespace BlockFlow.Ipm.Nonlinear.Size

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Gen
open BlockFlow.Gen.Curvature BlockFlow.Rbcd.Budget

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap)

noncomputable abbrev B := dyadicScale d.R

/-- The numerical parameters and initial budget of a live call are
polynomially bounded when quality and overlap are. -/
structure ParameterEnvelope (j : ℕ) : Prop where
  parameters : ParameterSizes c.params (B (d := d)) j
  ell_log : c.params.ell ≤ ((j : ℝ) + 115) * scaleBits d.R
  U_upper : initialBound c ≤ B (d := d) ^ (j + 20)
  U_linear : initialBound c ≤
    (19 * (overlap : ℝ) + 1200 * c.params.ell + 25) * (I.n + I.m)
  rowMass : 2 * (overlap : ℝ) + 1 ≤ B (d := d) ^ (j + 2)
  alpha_le : c.params.alpha ≤ 8 * (q + 1) * (d.L / Real.sqrt d.ε)

-- Sketch: The trimmed Γ, data bounds and sparse dimension discharge the
-- existing parameter size theorem, independently of the cost blocks.
theorem parameter_envelope (j : ℕ) (hq : q ≤ B (d := d) ^ j)
    (ho : (overlap : ℝ) ≤ B (d := d) ^ j) : ParameterEnvelope c j := by
  have h := d.data.mono (le_dyadicScale d.R)
  have hB := h.two_le
  have hΓ : 1 / dyadicScale d.R ^ 169 ≤ c.trimmed.Γ ∧ c.trimmed.Γ ≤ 50 * I.m :=
    ⟨c.gammaLower, c.trimmedInv.gamma_le⟩
  have hN := refineDimension_power d.data.two_le d.size ho c.cuts
    c.reply.property.overlap c.reply.property.nonempty
  have hN0 : 0 ≤ refineDimension I c.cuts.length := by unfold refineDimension; positivity
  have hp : ParameterSizes c.params (B (d := d)) j :=
    Parameters.rounded_parameter_sizes d.data.two_le d.edges h.edges_le hΓ.1 hΓ.2 d.curvature.1 h.curvature_le
      d.eps_pos d.eps_le h.inv_eps_le c.quality hq hN0 hN
  have he : 0 ≤ c.params.ell := by linarith [hp.ell_lower]
  refine ⟨hp, ?_, ?_, ?_, sparse_rowMass_power hB ho, ?_⟩
  · change (refinementLog I.m (refineDimension I c.cuts.length) : ℝ) ≤ _
    exact_mod_cast refinementLog_le_scale d.data.two_le h.edges_le hN
  · exact refinementU_power d.data.two_le d.size ho c.cuts
      c.reply.property.overlap c.reply.property.nonempty c.params he hp.ell_upper
  · exact refinementU_le_size c.cuts c.reply.property.overlap c.reply.property.nonempty c.params he
  · exact c.valid.alpha_hi.trans_eq (by ring)

-- Sketch: The chosen hierarchy oracle supplies both polynomial exponents
-- with a degree depending only on its failure exponent.
theorem hierarchy_envelope (a : ℕ)
    (c : Call d (cutQuality d.R a) (cutOverlap d.R)) :
    ParameterEnvelope c (cutDegree a) :=
  parameter_envelope c (cutDegree a) (cutQuality_pow d.data.two_le a) (cutOverlap_pow d.data.two_le a)

-- Sketch: The unfolded input bound dominates the curvature directly.
theorem curvature_power : d.L ≤ B (d := d) :=
  d.data.curvature_le.trans (le_dyadicScale d.R)

-- Sketch: The base cost uses m≤B, ε⁻¹≤B, and the constant 200≤B⁸.
theorem baseCost_power : baseCost c ≤ B (d := d) ^ 10 := by
  let x := B (d := d)
  have h := d.data.mono (le_dyadicScale d.R)
  have hx : 2 ≤ x := h.two_le
  have hx0 : 0 ≤ x := by linarith
  have hε : 0 < d.ε := d.eps_pos
  have hm : (I.m : ℝ) ≤ x ^ 1 := by simpa using h.edges_le
  have he : 1 / d.ε ≤ x ^ 1 := by simpa [one_div] using h.inv_eps_le
  change 200 * (I.m : ℝ) / d.ε ≤ x ^ 10
  rw [show 200 * (I.m : ℝ) / d.ε = (200 * I.m) * (1 / d.ε) by ring]
  exact mul_le_power (a := 9) (b := 1) hx0
    (mul_le_power (a := 8) (b := 1) hx0 (constant_le_power hx (by norm_num)) hm (by positivity))
    he (by positivity)

end BlockFlow.Ipm.Nonlinear.Size
