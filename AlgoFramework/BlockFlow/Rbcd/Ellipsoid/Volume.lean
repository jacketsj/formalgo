import BlockFlow.Rbcd.Ellipsoid.CentralScalar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Exact central-cut volume factor

Paper §5.2: the parallel radius occurs once and the perpendicular
radius in each remaining dimension. Their product is at most
exp(-1/(2(d+1))). The proof uses log x ≤ x-1 separately on the
positive parallel radius and the squared perpendicular radius. -/
namespace BlockFlow.Rbcd.Ellipsoid

noncomputable def volumeFactor (n : ℕ) : ℝ :=
  parallel n * perpendicular n ^ (n - 1)

-- Sketch: The parallel factor equals 1−1/(d+1).
theorem log_parallel {d : ℝ} (hd : 2 ≤ d) :
    Real.log (parallel d) ≤ -1 / (d + 1) := by
  have hp : 0 < parallel d := by unfold parallel; positivity
  have h := Real.log_le_sub_one_of_pos hp
  refine h.trans (le_of_eq ?_)
  unfold parallel
  have hn : d + 1 ≠ 0 := by linarith
  field_simp
  ring

-- Sketch: Apply log x ≤ x−1 to the squared perpendicular
-- radius. Taking its logarithm doubles the original logarithm.
theorem log_perpendicular {d : ℝ} (hd : 2 ≤ d) :
    Real.log (perpendicular d) ≤ 1 / (2 * (d ^ 2 - 1)) := by
  have hp : 0 < perpendicular d := by
    unfold perpendicular
    exact div_pos (by linarith) (Real.sqrt_pos.mpr (by nlinarith))
  have h := Real.log_le_sub_one_of_pos (sq_pos_of_pos hp)
  rw [Real.log_pow, perpendicular_sq hd] at h
  have he : d ^ 2 / (d ^ 2 - 1) - 1 = 1 / (d ^ 2 - 1) := by
    have hn : d ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  rw [he] at h
  norm_num at h
  rw [mul_comm, div_mul_eq_div_div, one_div]
  linarith

-- Sketch: The perpendicular estimate is counted n−1 times.
-- Their sum with the parallel estimate is exactly −1/(2(n+1)).
theorem log_volumeFactor {n : ℕ} (hn : 2 ≤ n) :
    Real.log (volumeFactor n) ≤ -1 / (2 * ((n:ℝ) + 1)) := by
  have hd : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < parallel (n:ℝ) := by unfold parallel; positivity
  have hb : 0 < perpendicular (n:ℝ) := by
    unfold perpendicular
    exact div_pos (by linarith) (Real.sqrt_pos.mpr (by nlinarith))
  unfold volumeFactor
  rw [Real.log_mul ha.ne' (pow_ne_zero _ hb.ne'), Real.log_pow]
  have hcast : ((n - 1:ℕ):ℝ) = (n:ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  have h₁ := log_parallel hd
  have h₂ := mul_le_mul_of_nonneg_left (log_perpendicular hd) (by linarith : 0 ≤ (n:ℝ) - 1)
  calc
    _ ≤ -1 / ((n:ℝ) + 1) + ((n:ℝ) - 1) * (1 / (2 * ((n:ℝ) ^ 2 - 1))) := by linarith
    _ = _ := by
      have hd₁ : (n:ℝ) + 1 ≠ 0 := by linarith
      have hd₂ : (n:ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp
      ring

-- Sketch: Exponentiate the logarithmic estimate. Both factors
-- are positive, including in the minimal dimension two.
theorem volume_progress {n : ℕ} (hn : 2 ≤ n) :
    volumeFactor n ≤ Real.exp (-1 / (2 * ((n:ℝ) + 1))) := by
  have hd : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < volumeFactor n := by
    unfold volumeFactor parallel perpendicular
    exact mul_pos (div_pos (by linarith) (by linarith))
      (pow_pos (div_pos (by linarith) (Real.sqrt_pos.mpr (by nlinarith))) _)
  calc
    _ = Real.exp (Real.log (volumeFactor n)) := (Real.exp_log hp).symm
    _ ≤ _ := Real.exp_le_exp.mpr (log_volumeFactor hn)

end BlockFlow.Rbcd.Ellipsoid
