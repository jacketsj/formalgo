import BlockFlow.Ipm.Nonlinear.Raw.Record

/-! # Work of the guarded trials on every path -/
namespace BlockFlow.Ipm.Nonlinear.Raw

open Engine Driver Gen Size OracleWork

variable {I : BlockInstance} (d : Problem I) (a : ℕ)

noncomputable def steps (j : Job d a) :=
  (config d a j.ok j.cuts).b.K

noncomputable def blocks (j : Job d a) :=
  Cap.limit (steps d a j) (2 / (width I : ℝ))

noncomputable def total (fee : Job d a → ℕ) (l : Log d a) :=
  2 * chosenRetries d.R a * Recorded.charge fee l

theorem width_pos (I : BlockInstance) : 0 < (width I : ℝ) := by
  exact Nat.cast_pos.mpr (Nat.succ_le_iff.mp (le_max_left 1 I.arity))

-- Sketch: Count every retry at the full budget of its own trial.
-- At most one job occupies each scheduled action.
theorem total_le (l : Log d a) (fee : Job d a → ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, (fee j : ℝ) ≤ stepScale d a / Real.sqrt d.ε * c) :
    (total d a fee l : ℝ) ≤ Work.allowance d a * width I * c := by
  have he := d.eps_pos
  have h0 := stepScale_nonneg d a
  have hu := Recorded.charge_le _ l (by positivity) h
  have hn := actionLimit_logSquare (f0 := d.f0) (L := d.L) d.data.two_le
  unfold total
  push_cast
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  apply le_trans (b := 2 * chosenRetries d.R a *
    (4000 * (scaleBits d.R : ℝ)^2 * (stepScale d a / Real.sqrt d.ε * c)))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity))
      (by positivity)
  · unfold stepScale Work.allowance Work.factor chosenRetries
    push_cast
    exact le_of_eq (by ring)

theorem steps_le (l : Log d a) :
    (total d a (steps d a) l : ℝ) ≤ Work.allowance d a * width I := by
  rw [← mul_one (Work.allowance d a * width I)]
  apply total_le d a l _ zero_le_one
  intro j
  rw [mul_one]
  exact (step_test d a _).mp j.fits.steps

theorem blocks_le (l : Log d a) :
    (total d a (blocks d a) l : ℝ) ≤ 8 * Work.allowance d a := by
  have hk := width_pos I
  have hb (j : Job d a) : (blocks d a j : ℝ) ≤
      stepScale d a / Real.sqrt d.ε * (8 / width I) := by
    unfold blocks Cap.limit
    refine (Nat.floor_le (by positivity)).trans ?_
    have ht : (steps d a j : ℝ) ≤ stepScale d a / Real.sqrt d.ε :=
      (step_test d a _).mp j.fits.steps
    rw [show 4 * (steps d a j : ℝ) * (2 / width I) =
      steps d a j * (8 / (width I : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  refine (total_le d a l _ (by positivity) hb).trans_eq ?_
  field_simp

noncomputable def responseCount (T : ℕ) (l : Log d a) :=
  total d a (blocks d a) l * responseFee (width I) (Work.bitBudget d a) T

open Work in
theorem responseCount_le (T : ℕ) (l : Log d a) :
    (responseCount d a T l : ℝ) ≤ priceFactor a * I.m * (d.L / Real.sqrt d.ε) *
      (width I : ℝ)^2 * ((width I : ℝ)^2 + T) * (scaleBits d.R : ℝ)^29 := by
  have hsize : (I.n : ℝ) + I.m ≤ 3 * I.m := by
    have hm : 1 ≤ I.m := by exact_mod_cast d.edges
    exact_mod_cast (show I.n + I.m ≤ 3*I.m by have := Work.size_le d.connected hm; omega)
  have hL : 0 ≤ d.L := zero_le_one.trans d.curvature.1
  have hf : 0 ≤ factor a := by
    unfold factor Size.hierarchyTrialConstant Size.trialConstant
    positivity
  unfold responseCount
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (blocks_le d a l) (by positivity :
    (0 : ℝ) ≤ responseFee (width I) (bitBudget d a) T)).trans ?_
  unfold allowance
  apply le_trans (b := 8 * (factor a * (3 * I.m) * (d.L / Real.sqrt d.ε) *
    (scaleBits d.R : ℝ)^27) * responseFee (width I) (bitBudget d a) T)
  · gcongr
  · unfold priceFactor responseFee bitBudget
    push_cast
    exact le_of_eq (by ring)

end BlockFlow.Ipm.Nonlinear.Raw
