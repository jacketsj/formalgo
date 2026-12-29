import BlockFlow.Ipm.Nonlinear.Tape.Installed.Public

/-! # Public numerical tape allowance

The sampler reserves a pair of dyadic words at every allocated
trial step, including rejected trials. The ceiling in the
public step count is absorbed using the positive data scale.
The resulting bit allowance is linear in m, the block width
and L/√ε, up to the displayed logarithmic factors.
-/
namespace BlockFlow.Ipm.Nonlinear.Tape.Installed

open BlockFlow.Gen Driver Size Raw

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

/-- Common numerical scale in the bit-count estimate. -/
noncomputable def numericalScale : ℝ :=
  (I.m : ℝ) * width I * (d.L / Real.sqrt d.ε)

theorem width_one : (1 : ℝ) ≤ width I := by
  exact_mod_cast (le_max_left 1 I.arity)

theorem curvatureRatio_one : 1 ≤ d.L / Real.sqrt d.ε := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 d.eps_pos),one_mul]
  exact (Real.sqrt_le_one.mpr d.eps_le).trans d.curvature.1

theorem numericalScale_one : 1 ≤ numericalScale d := by
  unfold numericalScale
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le d.edges (width_one (I := I))) (curvatureRatio_one d)

theorem edges_le_numericalScale : (I.m : ℝ) ≤ numericalScale d := by
  unfold numericalScale
  calc
    _ ≤ (I.m : ℝ) * width I := le_mul_of_one_le_right (by positivity) (width_one (I := I))
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (curvatureRatio_one d)

theorem trialConstant_nonneg : 0 ≤ hierarchyTrialConstant a := by
  unfold hierarchyTrialConstant trialConstant
  positivity

theorem trialSteps_le :
    (trialSteps d a : ℝ) ≤ (3 * hierarchyTrialConstant a + 1) *
      numericalScale d * ((scaleBits d.R : ℝ) + 1)^24 := by
  let ell : ℝ := scaleBits d.R
  have he := d.eps_pos
  have hC := trialConstant_nonneg a
  have hnm : (I.n : ℝ) + I.m ≤ 3 * I.m := by
    have hm : 1 ≤ I.m := by exact_mod_cast d.edges
    exact_mod_cast (show I.n + I.m ≤ 3 * I.m by have := Work.size_le d.connected hm; omega)
  have hceil := Nat.ceil_lt_add_one (div_nonneg (stepScale_nonneg d a) (Real.sqrt_nonneg d.ε))
  have hratio : 0 ≤ d.L / Real.sqrt d.ε := zero_le_one.trans (curvatureRatio_one d)
  have hell : 1 ≤ ell+1 := by unfold ell; linarith [Nat.cast_nonneg (α := ℝ) (scaleBits d.R)]
  have hbase : 1 ≤ numericalScale d * (ell+1)^24 :=
    one_le_mul_of_one_le_of_one_le (numericalScale_one d)
      (one_le_pow₀ hell)
  have hscale : stepScale d a / Real.sqrt d.ε ≤
      3 * hierarchyTrialConstant a * numericalScale d * (ell+1)^24 := by
    unfold stepScale numericalScale
    calc
      _ = hierarchyTrialConstant a * ((I.n : ℝ)+I.m) * width I *
          (d.L / Real.sqrt d.ε) * ell^24 := by ring
      _ ≤ hierarchyTrialConstant a * (3*(I.m : ℝ)) * width I *
          (d.L / Real.sqrt d.ε) * (ell+1)^24 := by
        gcongr
        · exact le_add_of_nonneg_right zero_le_one
      _ = _ := by ring
  calc
    _ ≤ stepScale d a / Real.sqrt d.ε + 1 := hceil.le
    _ ≤ 3 * hierarchyTrialConstant a * numericalScale d * (ell+1)^24 +
        numericalScale d * (ell+1)^24 := add_le_add hscale hbase
    _ = _ := by unfold ell; ring

/-- Sampling-width coefficient before including the possible
extra bit length of an oversized declared block family. -/
def samplingConstant (a : ℕ) : ℕ := 40 * cutDegree a + 1044

theorem samplingWidth_le :
    samplingWidth d a ≤ samplingConstant a * (blockExponent I + 1) * (scaleBits d.R+1) := by
  let j := cutDegree a
  let w := blockExponent I
  let C := samplingConstant a
  have hc : 1 ≤ C := by unfold C samplingConstant; omega
  have hm : max (j+20) w ≤ j+20+w := max_le (by omega) (by omega)
  have hw : w ≤ C*w := Nat.le_mul_of_pos_left _ (by omega)
  have hlin : 39*j + max (j+20) w+1023 ≤ C*(w+1) := by
    rw [Nat.mul_succ]
    have hC : C = 40*j+1044 := rfl
    omega
  unfold samplingWidth
  exact Nat.mul_le_mul hlin (Nat.le_succ _)

noncomputable def numericalCoefficient (a : ℕ) : ℝ :=
  4 * (a+15 : ℝ) * (3 * hierarchyTrialConstant a + 1) * samplingConstant a

theorem numericalCoefficient_nonneg : 0 ≤ numericalCoefficient a := by
  unfold numericalCoefficient
  positivity [trialConstant_nonneg a]

theorem numericalBudget_le :
    (numericalBudget d a : ℝ) ≤ numericalCoefficient a * numericalScale d *
      ((blockExponent I : ℝ)+1) * ((scaleBits d.R : ℝ)+1)^26 := by
  let ell : ℝ := (scaleBits d.R : ℝ) + 1
  have hbits : (samplingWidth d a : ℝ) ≤
      (samplingConstant a : ℝ) * ((blockExponent I : ℝ)+1) * ell := by
    unfold ell
    exact_mod_cast samplingWidth_le d a
  have hsteps := trialSteps_le d a
  have hretries : (chosenRetries d.R a : ℝ) ≤ (a+15 : ℝ)*ell := by
    unfold chosenRetries ell
    push_cast
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  have hscale := numericalScale_one d
  have hC := trialConstant_nonneg a
  calc
    _ = 4 * (chosenRetries d.R a : ℝ) * (trialSteps d a : ℝ) *
        (samplingWidth d a : ℝ) := by
      unfold numericalBudget retryBits trialBits
      push_cast
      ring
    _ ≤ 4 * ((a+15 : ℝ)*ell) *
        ((3*hierarchyTrialConstant a+1)*numericalScale d*ell^24) *
        ((samplingConstant a : ℝ)*((blockExponent I : ℝ)+1)*ell) := by
      gcongr
    _ = _ := by unfold numericalCoefficient ell; ring

end BlockFlow.Ipm.Nonlinear.Tape.Installed
