import BlockFlow.Ipm.Nonlinear.Parameters.RawSettings
import BlockFlow.Ipm.Nonlinear.Parameters.RefineFuel
import BlockFlow.Ipm.Nonlinear.Size.Sampling

/-! # Public logarithmic fuel covers all good refinement calls

The existing sparse dimension, rate, regularization, gap and
sampling bounds fund the comparison searches in the new settings
methods. No knowledge of an exact response is used by the methods.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Gen BlockFlow.Ipm.Saddle BlockFlow.Ipm.Driver BlockFlow.Ipm.Nonlinear.Raw
open BlockFlow.Ipm.Nonlinear.Size BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Rbcd.Budget

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : Nat}
    (c : Call d q overlap) {j : Nat} (e : ParameterEnvelope c j)

/-- The numerical settings input of a call. On an exact-trim call this is
`rawInput` at the untrimmed state. -/
noncomputable abbrev _root_.BlockFlow.Ipm.Nonlinear.Call.rawInput : RefineInput ℝ :=
  ⟨I.m, c.trimmed.Γ, d.L, d.ε, q, refineDimension I c.cuts.length⟩

/-- The same public exponent pays the trial's three count searches. -/
def countFuel (degree ell : Nat) := (40*degree+1043)*ell

-- Sketch: Use the trimmed gamma bound and sparse dimension
-- bound with the public input envelope.
theorem rawRefineFunded (ho : (overlap : ℝ) ≤ dyadicScale d.R^j) :
    RefineFunded (c.rawInput) (refineFuel j (scaleBits d.R)) := by
  have h := d.data.mono (le_dyadicScale d.R)
  have hΓ : 1 / dyadicScale d.R ^ 169 ≤ c.trimmed.Γ ∧ c.trimmed.Γ ≤ 50 * I.m :=
    ⟨c.gammaLower, c.trimmedInv.gamma_le⟩
  have hN := refineDimension_power d.data.two_le d.size ho c.cuts
    c.reply.property.overlap c.reply.property.nonempty
  exact refineFunded_of_bounds (c.rawInput) d.data.two_le d.edges h.edges_le
    hΓ.1 hΓ.2 d.eps_pos d.eps_le h.inv_eps_le hN

-- Sketch: Expose the scalar search arguments through the live
-- trial formulas. The coarse rate and inverse regularization
-- product, halving count and sample precision all fit this fuel.
include e in
theorem rawSettingsFunded {k : Nat} (hk : k ≤ I.m) (hblocks : I.K ≤ I.m) :
    SettingsFunded (c.rawInput) (sourceRefine (c.rawInput))
      (priceCount I c.cuts.length) (blockCount I) overlap k (countFuel j (scaleBits d.R)) := by
  let x := dyadicScale d.R
  let z := (callPlan c k).gap
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 < x := by linarith
  have hR := block_rate_power c e hk
  have hmu : 1/c.saddle.mu ≤ x^(4*j+44) := inv_le_power hx0 e.parameters.mu_lower
  have hratio : rate (initialBound c) ((2*overlap+1:ℝ)*k)/c.saddle.mu ≤ x^(6*j+86) := by
    rw [show rate (initialBound c) ((2*overlap+1:ℝ)*k)/c.saddle.mu=
      rate (initialBound c) ((2*overlap+1:ℝ)*k)*(1/c.saddle.mu) by ring,
      show 6*j+86=(2*j+42)+(4*j+44) by omega]
    exact mul_le_power hx0.le hR hmu (by positivity [c.saddle.mu_pos])
  have hb : x^(6*j+86) ≤ (2:ℝ)^countFuel j (scaleBits d.R) := by
    rw [countFuel,← dyadicScale_pow]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hh : scaleBits (initialBound c/(z/32)) ≤ countFuel j (scaleBits d.R) :=
    (halving_count c e k).trans (Nat.mul_le_mul_right _ (by omega))
  have hd : (callPlan c k).bits ≤ countFuel j (scaleBits d.R) :=
    sampling_bits_of_block_count c e hk hblocks
  have hpc : priceCount I c.cuts.length=c.saddle.p := by simp [priceCount,Call.saddle,system,systemWith]
  have hbc : blockCount I=c.saddle.q := by simp [blockCount,Call.saddle,system,systemWith]
  rw [hpc,hbc]
  change rate (initialBound c) ((2*overlap+1:ℝ)*k)/c.saddle.mu ≤ _ ∧
    initialBound c/(z/32) ≤ _ ∧ (callPlan c k).bits ≤ _
  exact ⟨hratio.trans hb,(scaleBits_le_iff _ _).mp hh,hd⟩

end BlockFlow.Ipm.Nonlinear.Parameters
