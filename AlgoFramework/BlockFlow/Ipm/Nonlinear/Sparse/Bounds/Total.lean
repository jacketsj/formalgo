import BlockFlow.Ipm.Nonlinear.Sparse.Bounds.Setup

/-! # Total price of the guarded sparse refinements

The uniform retry bound holds on each raw job, including bad
cut families that pass the numerical guards. The schedule
bounds the number of jobs independently of their outcomes.
A single bound therefore covers every complete logged path.
-/
namespace BlockFlow.Ipm.Nonlinear.Sparse.Bounds

open Engine BlockFlow.Gen Driver Raw

noncomputable def stepCoefficient (a : ℕ) : ℝ :=
  50000+2*(a+15 : ℝ)*trialCoefficient a

noncomputable def totalCoefficient (a : ℕ) : ℝ :=
  4000*stepCoefficient a

theorem stepCoefficient_nonneg (a : ℕ) : 0 ≤ stepCoefficient a := by
  unfold stepCoefficient
  positivity [trialCoefficient_nonneg a]

variable {I : BlockInstance} {d : Problem I} {a : ℕ} (j : Raw.Job d a)

local notation "ell" => (scaleBits d.R : ℝ)
local notation "rho" => (d.L / Real.sqrt d.ε)

-- Sketch: The once-per-refinement work has a smaller exponent.
-- The amplified retry count adds one to the per-trial exponent.
theorem stepFee_le (hCost T n : ℕ) (hH : hCost ≤ Work.bitBudget d a)
    (hn : n ≤ 2*chosenRetries d.R a) :
    (stepFee j hCost T n : ℝ) ≤ stepCoefficient a * (mass I T : ℝ) * rho * ell^27 := by
  let M : ℝ := mass I T
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have he := ell_one (d := d)
  have hr := ratio_one (d := d)
  have hρ := zero_le_one.trans hr
  have he0 := zero_le_one.trans he
  have hn' : (n : ℝ) ≤ 2*(a+15 : ℝ)*ell := by
    unfold chosenRetries at hn
    rw [← Nat.mul_assoc] at hn
    exact_mod_cast hn
  have hS : (stepFee j hCost T n : ℝ) ≤ 50000*M*ell + n*(oneTrial j hCost T : ℝ) := by
    unfold M
    exact_mod_cast stepFee_additive j hCost T n
  have htrial := oneTrial_le j hCost T hH
  have hsetup : 50000*M*ell ≤ 50000*M*rho*ell^27 := calc
    _ ≤ 50000*M*ell^27 := mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using (pow_le_pow_right₀ he (by decide : 1 ≤ 27)))
      (mul_nonneg (by norm_num) hM)
    _ ≤ _ := by
      rw [show 50000*M*rho*ell^27 = (50000*M*ell^27)*rho by ring]
      exact le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (by norm_num) hM) (pow_nonneg he0 _)) hr
  calc
    _ ≤ 50000*M*ell + n*(oneTrial j hCost T : ℝ) := hS
    _ ≤ 50000*M*rho*ell^27 +
        (2*(a+15 : ℝ)*ell)*(trialCoefficient a*M*rho*ell^26) :=
      add_le_add hsetup (mul_le_mul hn' htrial (Nat.cast_nonneg _) (by positivity))
    _ = _ := by unfold stepCoefficient M; ring

variable (d a)

/-- Charge each occupied log slot once, reserving every
amplified trial whether or not it was actually needed. -/
noncomputable def totalStepFee (hCost T : ℕ) (l : Log d a) :=
  Recorded.charge (fun j => stepFee j hCost T (2*chosenRetries d.R a)) l

theorem totalStepFee_le (hCost T : ℕ) (hH : hCost ≤ Work.bitBudget d a) (l : Log d a) :
    (totalStepFee d a hCost T l : ℝ) ≤
      totalCoefficient a * (mass I T : ℝ) * rho * ell^29 := by
  let M : ℝ := stepCoefficient a * (mass I T : ℝ) * rho * ell^27
  have hM : 0 ≤ M := by
    unfold M
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (stepCoefficient_nonneg a) (Nat.cast_nonneg _))
        (zero_le_one.trans (ratio_one (d := d)))) (pow_nonneg (Nat.cast_nonneg _) _)
  have hA := actionLimit_logSquare (f0 := d.f0) (L := d.L) d.data.two_le
  calc
    _ ≤ (actionLimit d.schedule : ℝ)*M := Recorded.charge_le _ _ hM
      (fun j => stepFee_le j hCost T _ hH le_rfl)
    _ ≤ (4000*ell^2)*M := mul_le_mul_of_nonneg_right hA hM
    _ = _ := by unfold M totalCoefficient; ring

/-- The same bound restricted to the reserved retry work,
without the separate once-per-refinement setup bill. -/
theorem totalTrials_le (hCost T : ℕ) (hH : hCost ≤ Work.bitBudget d a) (l : Log d a) :
    (Raw.total d a (fun j => oneTrial j hCost T) l : ℝ) ≤
      (8000*(a+15 : ℝ)*trialCoefficient a) * (mass I T : ℝ) * rho * ell^29 := by
  let M : ℝ := trialCoefficient a * (mass I T : ℝ) * rho * ell^26
  have hM : 0 ≤ M := by
    unfold M
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (trialCoefficient_nonneg a) (Nat.cast_nonneg _))
        (zero_le_one.trans (ratio_one (d := d)))) (pow_nonneg (Nat.cast_nonneg _) _)
  have hA := actionLimit_logSquare (f0 := d.f0) (L := d.L) d.data.two_le
  have hs := Recorded.charge_le (fun j => oneTrial j hCost T) l hM
    (fun j => oneTrial_le j hCost T hH)
  unfold Raw.total
  push_cast
  calc
    _ ≤ 2*(chosenRetries d.R a : ℝ)*((actionLimit d.schedule : ℝ)*M) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 2*(chosenRetries d.R a : ℝ)*(4000*ell^2*M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hM) (by positivity)
    _ = _ := by unfold chosenRetries M; push_cast; ring

end BlockFlow.Ipm.Nonlinear.Sparse.Bounds
