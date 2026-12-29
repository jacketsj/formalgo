import BlockFlow.Ipm.Nonlinear.Size.Sampling
import BlockFlow.Ipm.Nonlinear.Size.Leading

/-!
# Logarithmic scale bounds for all refinement settings

The polynomial envelopes supply explicit ceiling-log bounds for the
positive numerical inputs. These include the relative precision of
the full residual test and the local block search.
-/

namespace BlockFlow.Ipm.Nonlinear.Size

open BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Gen

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ}
  (c : Call d q overlap) {j : ℕ}

/-- Logarithmic magnitudes and inverse magnitudes of the call parameters. -/
structure ParameterBits (j : ℕ) : Prop where
  curvature : scaleBits d.L ≤ scaleBits d.R
  step : scaleBits c.params.h ≤ 4*scaleBits d.R
  inverse_step : scaleBits (1/c.params.h) ≤ 85*scaleBits d.R
  alpha : scaleBits c.params.alpha ≤ (j+6)*scaleBits d.R
  ell : scaleBits c.params.ell ≤ (j+8)*scaleBits d.R
  inverse_mu : scaleBits (1/c.params.mu) ≤ (4*j+44)*scaleBits d.R
  inverse_eta : scaleBits (1/c.params.eta) ≤ (5*j+201)*scaleBits d.R
  initial : scaleBits (initialBound c) ≤ (j+20)*scaleBits d.R

-- Sketch: Each upper or reciprocal-lower power bound translates to
-- a ceiling logarithm by the common dyadic scale lemma.
theorem parameter_bits (e : ParameterEnvelope c j) : ParameterBits c j := by
  have hx : 2 ≤ B (d := d) := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 < B (d := d) := by linarith
  have hL : d.L ≤ B (d := d)^1 := by simpa using curvature_power (d := d)
  have hh : c.params.h ≤ B (d := d)^4 := e.parameters.h_upper.trans
    (constant_le_power hx (by norm_num))
  exact ⟨by simpa using scaleBits_le_mul_of_le_power hL, scaleBits_le_mul_of_le_power hh,
    scaleBits_le_mul_of_le_power (inv_le_power hx0 e.parameters.h_lower),
    scaleBits_le_mul_of_le_power e.parameters.alpha_upper,
    scaleBits_le_mul_of_le_power e.parameters.ell_upper,
    scaleBits_le_mul_of_le_power (inv_le_power hx0 e.parameters.mu_lower),
    scaleBits_le_mul_of_le_power (inv_le_power hx0 e.parameters.eta_lower),
    scaleBits_le_mul_of_le_power e.U_upper⟩

-- Sketch: The chosen common precision uses the explicit error and
-- uniform local Lipschitz estimates, together with the magnitude cap.
theorem local_precision_bits {k : ℕ} (e : ParameterEnvelope c j) (hk : k ≤ I.m) :
    scaleBits (responseBound (initialBound c)) ≤ (j+31)*scaleBits d.R ∧
      scaleBits (priceBound (initialBound c)) ≤ (j+33)*scaleBits d.R ∧
      scaleBits (1 / blockRadius c k) ≤ (5*j+133)*scaleBits d.R ∧
      scaleBits (blockLip c k) ≤ (15*j+398)*scaleBits d.R ∧
      scaleBits (1 / rootError (initialBound c) k (callPlan c k)) ≤ (40*j+1059)*scaleBits d.R := by
  obtain ⟨hr,hl⟩ := block_regularity_bits c e hk
  exact ⟨scaleBits_le_mul_of_le_power (response_power c e),
    scaleBits_le_mul_of_le_power (price_power c e), hr, hl, rootError_bits c e hk⟩

end BlockFlow.Ipm.Nonlinear.Size
