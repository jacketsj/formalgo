import BlockFlow.Ipm.Nonlinear.Parameters.PublicCounts

/-! # Funding the public square-root-divided trial ceiling

The worst-case step scale has one factor each of network size,
block width and curvature, plus the twenty-fourth power of the
input logarithm. All are bounded by powers of the dyadic input
scale. Include the natural public constant's ceiling logarithm.
-/
namespace BlockFlow.Ipm.Nonlinear.Parameters
open BlockFlow.Gen BlockFlow.Ipm.Nonlinear.Raw BlockFlow.Ipm.Nonlinear.Size
open BlockFlow.Ipm.Driver

def trialStepsFuel (a ell : Nat) :=
  (Nat.clog 2 (hierarchyTrialConstantNat a)+28)*ell

-- Sketch: The explicit polynomial step cap fits C B^27 and
-- the inverse square root fits B. Absorb the constant by its
-- binary ceiling exponent and then take the natural ceiling.
theorem trialSteps_funded {I : BlockInstance} (d : Problem I) (a : Nat) :
    Tape.trialSteps d a ≤ 2^trialStepsFuel a (scaleBits d.R) := by
  let B := dyadicScale d.R
  let c := Nat.clog 2 (hierarchyTrialConstantNat a)
  have hB : 2 ≤ B := d.data.two_le.trans (le_dyadicScale d.R)
  have hB0 : 0 < B := by linarith
  have hb := d.data.mono (le_dyadicScale d.R)
  have hc : hierarchyTrialConstant a ≤ B^c := by
    have hh : (hierarchyTrialConstantNat a:ℝ) ≤ (2:ℝ)^c := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (hierarchyTrialConstantNat a)
    rw [hierarchyTrialConstantNat_cast] at hh
    exact hh.trans (pow_le_pow_left₀ (by norm_num) hB _)
  have hsize : (I.n+I.m:ℝ) ≤ B := d.size.trans (le_dyadicScale d.R)
  have hm : 1 ≤ I.m := by exact_mod_cast d.edges
  have hwidth : (width I:ℝ) ≤ B := (show (width I:ℝ) ≤ I.m by exact_mod_cast Work.width_le hm).trans hb.edges_le
  have hlog : (scaleBits d.R:ℝ) ≤ B := bits_le_dyadic d.R
  have hlog24 : (scaleBits d.R:ℝ)^24 ≤ B^24 := pow_le_pow_left₀ (by positivity) hlog _
  have hL : 0 ≤ d.L := zero_le_one.trans d.curvature.1
  have h1 : hierarchyTrialConstant a*(I.n+I.m:ℝ) ≤ B^(c+1) :=
    mul_le_power hB0.le hc (by simpa using hsize) (by positivity)
  have h2 : hierarchyTrialConstant a*(I.n+I.m:ℝ)*width I ≤ B^(c+1+1) :=
    mul_le_power hB0.le h1 (by simpa using hwidth) (by positivity)
  have h3 : hierarchyTrialConstant a*(I.n+I.m:ℝ)*width I*d.L ≤ B^(c+1+1+1) :=
    mul_le_power hB0.le h2 (by simpa using hb.curvature_le) hL
  have hsc : stepScale d a ≤ B^(c+27) := by
    unfold stepScale
    rw [show c+27=(((c+1)+1)+1)+24 by omega]
    exact mul_le_power hB0.le h3 hlog24 (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (scaleBits d.R)) 24)
  have hε := d.eps_pos
  have hs0 := Real.sqrt_pos.mpr hε
  have hs1 := Real.sqrt_le_one.mpr d.eps_le
  have hεs : d.ε ≤ Real.sqrt d.ε := by
    nlinarith only [Real.sq_sqrt hε.le,mul_nonneg hs0.le (sub_nonneg.mpr hs1)]
  have hinv : 1 / Real.sqrt d.ε ≤ B :=
    (one_div_le_one_div_of_le hε hεs).trans (by simpa [one_div] using hb.inv_eps_le)
  have hq : stepScale d a / Real.sqrt d.ε ≤ B^(c+28) := by
    rw [show stepScale d a / Real.sqrt d.ε=stepScale d a*(1/Real.sqrt d.ε) by ring,
      show c+28=(c+27)+1 by omega]
    exact mul_le_power hB0.le hsc (by simpa using hinv) (div_nonneg zero_le_one hs0.le)
  unfold Tape.trialSteps
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow,Nat.cast_ofNat,trialStepsFuel,← dyadicScale_pow]
  exact hq

theorem trialStepsM_public {I : BlockInstance} (d : Problem I) (a : Nat) :
    BlockFlow.Spec.evalExact (trialStepsM I.n I.m (width I) (scaleBits d.R) a
      (trialStepsFuel a (scaleBits d.R)) d.L d.ε)=some (Tape.trialSteps d a) := by
  rw [trialStepsM_raw,if_pos (trialSteps_funded d a)]

end BlockFlow.Ipm.Nonlinear.Parameters
