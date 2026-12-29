import BlockFlow.Ipm.Nonlinear.Reachable.Sampling

/-! # Public settings fuel on every scheduled guarded job

The three bounded count searches return the actual numerical
settings whenever a raw job has the scheduled accuracy budget.
The result includes jobs on unsuccessful random branches. -/

namespace BlockFlow.Ipm.Nonlinear.Reachable.NumericJob

open Driver Loop Gen Saddle Rbcd.Budget Raw Parameters Refine

variable {I : BlockInstance} {d : Problem I} {a : Nat} (c : NumericJob d a)

-- Sketch: Combine the rate/regularization ratio, the halving
-- count, and the sampling alphabet bound at a common public fuel.
theorem rawSettingsFunded_public {p : Phase} {r k : Nat}
    (hs : GammaInv d.schedule (.active p r c.state)) (hk : k ≤ I.m) :
    SettingsFunded (rawInput d c.state (cutQuality d.R a) c.cuts)
      (sourceRefine (rawInput d c.state (cutQuality d.R a) c.cuts))
      (priceCount I c.cuts.length) (blockCount I) (cutOverlap d.R) k
      (Tape.samplingWidth d a) := by
  let j := cutDegree a
  let w := Tape.blockExponent I
  let x := dyadicScale d.R
  let z := (trialPlan c k).gap
  have e : Envelope c j := envelope c hs
  have hx : 2 ≤ x := d.data.two_le.trans (le_dyadicScale d.R)
  have hx0 : 0 < x := by linarith
  have hR := block_rate_power c e hk
  have hmu : 1/(saddle c).mu ≤ x^(4*j+44) := inv_le_power hx0 e.parameters.mu_lower
  have hratio : rate (initialBound c) ((2*cutOverlap d.R+1 : ℝ)*k)/(saddle c).mu ≤
      x^(6*j+86) := by
    rw [div_eq_mul_one_div,show 6*j+86=(2*j+42)+(4*j+44) by omega]
    exact mul_le_power hx0.le hR hmu (by positivity [(saddle c).mu_pos])
  have hb : x^(6*j+86) ≤ (2:ℝ)^Tape.samplingWidth d a := by
    change x^(6*j+86) ≤ (2:ℝ)^((39*j+max (j+20) w+1023)*scaleBits d.R)
    rw [← dyadicScale_pow]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hh : scaleBits (initialBound c/(z/32)) ≤ Tape.samplingWidth d a :=
    (halving_count c e k).trans (Nat.mul_le_mul_right _ (by
      change 30*j+872 ≤ 39*j+max (j+20) w+1023
      omega))
  have hd : (trialPlan c k).bits ≤ Tape.samplingWidth d a :=
    sampling_bits c e hk (Tape.blocks_le d)
  rw [priceCount_eq d c.ok (qualityCert d a) c.cuts,
    blockCount_eq d c.ok (qualityCert d a) c.cuts]
  change rate (initialBound c) ((2*cutOverlap d.R+1:ℝ)*k)/(saddle c).mu ≤ _ ∧
    initialBound c/(z/32) ≤ _ ∧ (trialPlan c k).bits ≤ _
  exact ⟨hratio.trans hb,(scaleBits_le_iff _ _).mp hh,hd⟩

end BlockFlow.Ipm.Nonlinear.Reachable.NumericJob

namespace BlockFlow.Ipm.Nonlinear.Reachable

open Driver Raw Parameters

theorem rawSettingsFunded_public {I : BlockInstance} {d : Problem I} {a : Nat}
    (c : Raw.Job d a) {p : Phase} {r k : Nat}
    (hs : GammaInv d.schedule (.active p r c.state)) (hk : k ≤ I.m) :
    SettingsFunded (rawInput d c.state (cutQuality d.R a) c.cuts)
      (sourceRefine (rawInput d c.state (cutQuality d.R a) c.cuts))
      (priceCount I c.cuts.length) (blockCount I) (cutOverlap d.R) k
      (Tape.samplingWidth d a) :=
  NumericJob.rawSettingsFunded_public (NumericJob.ofJob c) hs hk

end BlockFlow.Ipm.Nonlinear.Reachable
