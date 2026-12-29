import BlockFlow.Ipm.Nonlinear.Parameters.Funding
import BlockFlow.Ipm.Nonlinear.Tape.TrialRaw

/-! # Funding with arbitrary declared block counts

The width of the sampling alphabet accounts for all declared blocks,
even empty ones. Use the tape's public block exponent; the rate and
halving estimates are unaffected.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Gen BlockFlow.Ipm.Driver BlockFlow.Ipm.Saddle BlockFlow.Ipm.Nonlinear.Raw
open BlockFlow.Ipm.Nonlinear.Size BlockFlow.Ipm.Nonlinear.Refine BlockFlow.Rbcd.Budget

variable {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : Nat}
    (c : Call d q overlap) {j : Nat} (e : ParameterEnvelope c j)

/-- The general logarithmic count cap, inclusive of empty blocks. -/
def wideCountFuel (degree blockExponent ell : Nat) :=
  (39*degree+max (degree+20) blockExponent+1023)*ell

include e in
-- Sketch: Bound the batch and halving targets by the previous
-- logarithmic estimates. For the alphabet use the general declared
-- block size bound rather than an edge-count assumption.
theorem rawSettingsFunded_wide {k w : Nat} (hk : k ≤ I.m)
    (hblocks : (I.K : ℝ) ≤ dyadicScale d.R^w) :
    SettingsFunded (c.rawInput) (sourceRefine (c.rawInput))
      (priceCount I c.cuts.length) (blockCount I) overlap k (wideCountFuel j w (scaleBits d.R)) := by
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
  have hb : x^(6*j+86) ≤ (2:ℝ)^wideCountFuel j w (scaleBits d.R) := by
    rw [wideCountFuel,← dyadicScale_pow]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hh : scaleBits (initialBound c/(z/32)) ≤ wideCountFuel j w (scaleBits d.R) :=
    (halving_count c e k).trans (Nat.mul_le_mul_right _ (by omega))
  have hd : (callPlan c k).bits ≤ wideCountFuel j w (scaleBits d.R) :=
    sampling_bits c e hk hblocks
  have hpc : priceCount I c.cuts.length=c.saddle.p := by simp [priceCount,Call.saddle,system,systemWith]
  have hbc : blockCount I=c.saddle.q := by simp [blockCount,Call.saddle,system,systemWith]
  rw [hpc,hbc]
  change rate (initialBound c) ((2*overlap+1:ℝ)*k)/c.saddle.mu ≤ _ ∧
    initialBound c/(z/32) ≤ _ ∧ (callPlan c k).bits ≤ _
  exact ⟨hratio.trans hb,(scaleBits_le_iff _ _).mp hh,hd⟩

-- Sketch: The existing public tape bound supplies the polynomial
-- bound for the declared block count. Every good job is funded.
theorem rawSettingsFunded_public (a : Nat) (job : Call d (cutQuality d.R a) (cutOverlap d.R))
    {k : Nat} (hk : k ≤ I.m) :
    SettingsFunded (job.rawInput)
      (sourceRefine (job.rawInput))
      (priceCount I job.cuts.length) (blockCount I) (cutOverlap d.R) k
      (Tape.samplingWidth d a) :=
  rawSettingsFunded_wide job (hierarchy_envelope a job) hk (Tape.blocks_le d)

end BlockFlow.Ipm.Nonlinear.Parameters
