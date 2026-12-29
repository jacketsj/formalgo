import BlockFlow.Ipm.Driver.LinearCallWork
import BlockFlow.Ipm.Driver.TrimWork
import BlockFlow.Ipm.Driver.PathWork

/-!
# L6: accumulated trim and solver budget

Paper §6. A driver uses at most O(log² R) actions. The verified
trim and sparse solve component fees give a uniform bound with
linear graph size and nine powers of the input logarithm.
Cut-family construction, sparse building, updates and exit
operations have their own fee bounds to discharge.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen

variable {I : BlockInstance}

/-- Uniform per-action real upper bound for the trim and solver
components, allowing the chosen retry length. -/
noncomputable def coreActionBudget (R q L ε : ℝ) (overlap hCost c k : ℕ)
    (I : BlockInstance) : ℝ :=
  3120 * I.m * scaleBits R +
    solveCostConstant k * chosenRetries R c * ((hCost : ℝ) + 1) * (I.n + I.m) *
      ((overlap : ℝ) + 1) ^ 3 * (q + 1) * (L / Real.sqrt ε) * (scaleBits R : ℝ) ^ 6

/-- The maximum number of actions times the uniform core budget fits
the near-linear estimate with the logarithmic retry factor. -/
-- Sketch: The trim cost is dominated by the leading solver size factor.
-- The retry length contributes one power, and the action limit contributes two.
theorem total_core_budget {f0 : Fin I.m → ℝ} {L ε R q : ℝ}
    (hR : 2 ≤ R) (hq : 0 ≤ q) (hL : 1 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (overlap hCost c k : ℕ) :
    (actionLimit (chosenSchedule I f0 L R) : ℝ) *
        coreActionBudget R q L ε overlap hCost c k I ≤
      4000 * (3120 + solveCostConstant k * (c + 15)) *
        ((hCost : ℝ) + 1) * (I.n + I.m) * ((overlap : ℝ) + 1) ^ 3 *
        (q + 1) * (L / Real.sqrt ε) * (scaleBits R : ℝ) ^ 9 := by
  let b : ℝ := scaleBits R
  let size : ℝ := (I.n : ℝ) + I.m
  let o : ℝ := (overlap : ℝ) + 1
  let H := L / Real.sqrt ε
  let Z := ((hCost : ℝ) + 1) * size * o ^ 3 * (q + 1) * H * b ^ 7
  have hb : 1 ≤ b := by
    change 1 ≤ (scaleBits R : ℝ)
    exact_mod_cast (show 1 ≤ scaleBits R from scaleBits_pos hR)
  have ho : 1 ≤ o := by unfold o; linarith [Nat.cast_nonneg (α := ℝ) overlap]
  have hH : 1 ≤ H := by
    unfold H
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hε0), one_mul]
    exact (Real.sqrt_le_one.mpr hε1).trans hL
  have hsize0 : 0 ≤ size := by unfold size; positivity
  have hZ : (I.m : ℝ) * b ≤ Z := calc
    _ ≤ size * b := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      unfold size
      linarith [Nat.cast_nonneg (α := ℝ) I.n]
    _ ≤ size * b ^ 7 := by
      apply mul_le_mul_of_nonneg_left _ hsize0
      simpa using pow_le_pow_right₀ hb (show 1 ≤ 7 by decide)
    _ ≤ 1 * size * o ^ 3 * (q + 1) * H * b ^ 7 := by
      have ho3 := one_le_pow₀ ho (n := 3)
      calc
        size * b ^ 7 ≤ size * o ^ 3 * b ^ 7 := by
          simpa using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ho3 hsize0) (by positivity : 0 ≤ b ^ 7)
        _ ≤ size * o ^ 3 * (q + 1) * b ^ 7 := by
          have hh := mul_le_mul_of_nonneg_left (show 1 ≤ q + 1 by linarith)
            (show 0 ≤ size * o ^ 3 by positivity)
          simpa using mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ b ^ 7)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left hH (show 0 ≤ size * o ^ 3 * (q + 1) by positivity)
          simpa using mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ b ^ 7)
    _ ≤ Z := by
      unfold Z
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) hCost]
  have hbudget : coreActionBudget R q L ε overlap hCost c k I ≤
      (3120 + solveCostConstant k * (c + 15)) * Z := by
    have ht := mul_le_mul_of_nonneg_left hZ (by norm_num : (0 : ℝ) ≤ 3120)
    unfold coreActionBudget chosenRetries
    push_cast
    change 3120 * I.m * b + solveCostConstant k * ((c + 15) * b) *
      ((hCost : ℝ) + 1) * size * o ^ 3 * (q + 1) * H * b ^ 6 ≤ _
    calc
      _ ≤ 3120 * Z + solveCostConstant k * (c + 15) * Z := by
        have heq : solveCostConstant k * ((c + 15) * b) * ((hCost : ℝ) + 1) *
            size * o ^ 3 * (q + 1) * H * b ^ 6 = solveCostConstant k * (c + 15) * Z := by
          unfold Z
          ring
        rw [heq]
        linarith only [ht]
      _ = _ := by ring
  have hbudget0 : 0 ≤ coreActionBudget R q L ε overlap hCost c k I := by
    unfold coreActionBudget solveCostConstant iterationConstant
    have : 0 ≤ L := by linarith
    positivity
  calc
    _ ≤ 4000 * b ^ 2 * ((3120 + solveCostConstant k * (c + 15)) * Z) :=
      mul_le_mul (actionLimit_logSquare hR) hbudget hbudget0 (by positivity)
    _ = _ := by unfold Z size o H b; ring

end BlockFlow.Ipm.Driver
