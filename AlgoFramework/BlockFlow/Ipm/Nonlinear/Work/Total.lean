import BlockFlow.Ipm.Nonlinear.Work.History
import BlockFlow.Ipm.Nonlinear.Size.Leading

/-! # Summing the work of a complete adaptive solve

All counts include every allowed retry, including aborted trials.
The block allowance cancels the width factor in the step allowance.
-/
namespace BlockFlow.Ipm.Nonlinear.Work

open Driver Gen Refine Size

variable {I : BlockInstance} (d : Problem I) (a k : ℕ)

abbrev Path := Log d a (actionLimit d.schedule)

noncomputable def stepCount (l : Path d a) :=
  2 * chosenRetries d.R a * ((jobs d a l).map fun c => (callPlan c k).K).sum

noncomputable def blockCount (l : Path d a) :=
  2 * chosenRetries d.R a * ((jobs d a l).map fun c => Cap.blockLimit c k).sum

noncomputable def factor (a : ℕ) : ℝ := 8000 * (a + 15 : ℝ) * hierarchyTrialConstant a

noncomputable def allowance :=
  factor a * (I.n + I.m) * (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ)^27

-- Sketch: Charge all calls up to the initial rank. The capped
-- controller doubles the retry count relative to the uncapped one.
theorem steps_le (hk : 1 ≤ k) (l : Path d a) :
    (stepCount d a k l : ℝ) ≤ allowance d a * k := by
  have h := hierarchy_total_steps a k hk (jobs d a l) (jobs_length d a l)
  unfold stepCount allowance factor
  push_cast
  simpa only [List.map_map, Function.comp_def, mul_assoc] using
    (show 2 * ((chosenRetries d.R a : ℝ) *
        ((jobs d a l).map fun c => ((callPlan c k).K : ℝ)).sum) ≤
      8000 * (a + 15 : ℝ) * hierarchyTrialConstant a * (I.n + I.m) *
        (d.L / Real.sqrt d.ε) * (scaleBits d.R : ℝ)^27 * k by linarith only [h])

-- Sketch: Each paid block consumes a unit of the hard cap. Use the
-- natural floor to bound the sum before cancelling the common width.
theorem blocks_le (hk : 1 ≤ k) (l : Path d a) :
    (blockCount d a k l : ℝ) ≤ 8 * allowance d a := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hs (cs : List (Job d a)) :
      (↑(cs.map fun c => Cap.blockLimit c k).sum : ℝ) * k ≤
        8 * (↑(cs.map fun c => (callPlan c k).K).sum : ℝ) := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, mul_add]
      apply add_le_add _ ih
      unfold Cap.blockLimit Cap.limit
      calc
        _ ≤ (4 * (callPlan c k).K * (2 / (k : ℝ))) * k :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hk'.le
        _ = _ := by field_simp; ring
  apply le_of_mul_le_mul_right _ hk'
  have h : (blockCount d a k l : ℝ) * k ≤ 8 * stepCount d a k l := by
    unfold blockCount stepCount
    simp only [Nat.cast_mul]
    rw [mul_assoc, mul_left_comm 8]
    exact mul_le_mul_of_nonneg_left (hs _) (by positivity)
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (steps_le d a k hk l) (by norm_num))

end BlockFlow.Ipm.Nonlinear.Work
