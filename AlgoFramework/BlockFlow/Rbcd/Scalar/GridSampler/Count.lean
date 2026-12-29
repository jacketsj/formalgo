import BlockFlow.Rbcd.Scalar.GridSampler.Error

/-! The two-level count law with rounded static weights and a rounded-up
normalization cap. Truncation may remove zeroed entries but cannot
create a new incidence. Both levels therefore retain the same row
support bound used by the original sampler. -/

namespace BlockFlow.Rbcd.SaddleSystem.SamplingMagnitudes
open BlockFlow Finset
variable {S : SaddleSystem}

private theorem ratio_error {w w' B B' e e' : ℝ} (hB : 1 ≤ B) (hBB : B ≤ B')
    (hBerr : B' - B ≤ e') (hw : 0 ≤ w') (hww : w' ≤ w) (hwB : w ≤ B)
    (hwe : w - w' ≤ e) : |w'/B' - w/B| ≤ e + e' := by
  have hB0 : 0 < B := by linarith
  have hB'0 : 0 < B' := hB0.trans_le hBB
  have hr' : 0 ≤ w'/B' := div_nonneg hw hB'0.le
  have hr1 : w'/B' ≤ 1 := (div_le_one hB'0).2 (hww.trans (hwB.trans hBB))
  have hdiff : w/B - w'/B' = (w-w')/B + (w'/B') * (B'-B)/B := by
    field_simp; ring
  have hdiff0 : 0 ≤ w/B - w'/B' := by
    rw [hdiff]
    positivity
  rw [abs_of_nonpos (by linarith : w'/B' - w/B ≤ 0), neg_sub, hdiff]
  have hterm : (w'/B') * (B'-B) ≤ B'-B := mul_le_of_le_one_left (by linarith) hr1
  calc
    _ ≤ (w-w') + (w'/B') * (B'-B) := add_le_add
      (div_le_self (by linarith) hB) (div_le_self (by positivity) hB)
    _ ≤ _ := by linarith

/-- Selection count against the actual unrounded option weights. The
first term is exactly the original discretization error; the second
is independent of the draw resolution after division by D². -/
theorem count_error (a : SamplingMagnitudes S) {B B' e e' : ℝ} (hB : 1 ≤ B) (hBB : B ≤ B')
    (hBerr : B' - B ≤ e') (r : Fin S.N → ℝ) (v : Fin S.p → ℝ)
    (htot : S.totalRate r v ≤ B) {D L : ℕ}
    (hL : ∀ i, (univ.filter fun j => S.mBlock i j ≠ 0).card ≤ L)
    (hwe : ∀ k, S.optWeight r v k - a.system.optWeight r v k ≤ e) (k : Fin (S.p+S.q)) :
    |((univ.filter fun x : Fin D × Fin D => a.system.sel2 B' D r v x = some k).card : ℝ) -
        (D : ℝ)^2 * S.optWeight r v k / B| ≤ (D+1)*(L+2) + (D : ℝ)^2*(e+e') := by
  classical
  have hB'0 : 0 < B' := by linarith
  have htot' := (a.totalRate_le r v).trans (htot.trans hBB)
  have hc := a.system.sel2_count hB'0 r v htot' (D := D) (L := L)
    (fun i => (a.support_le i).trans (hL i)) k
  have hwB : S.optWeight r v k ≤ B := by
    refine (single_le_sum (f := S.optWeight r v) (fun l _ => optWeight_nonneg_gen S r v l)
      (mem_univ k)).trans ?_
    rw [sum_optWeight_gen]
    exact htot
  have hrat := ratio_error hB hBB hBerr (optWeight_nonneg_gen a.system r v k)
    (a.optWeight_le r v k) hwB (hwe k)
  let mid := (D : ℝ)^2 * a.system.optWeight r v k / B'
  have hmid : |mid - (D : ℝ)^2 * S.optWeight r v k / B| ≤ (D : ℝ)^2*(e+e') := by
    unfold mid
    rw [show (D : ℝ)^2 * a.system.optWeight r v k / B' - (D : ℝ)^2 * S.optWeight r v k / B =
      (D : ℝ)^2 * (a.system.optWeight r v k / B' - S.optWeight r v k / B) by ring,
      abs_mul,abs_of_nonneg (sq_nonneg (D : ℝ))]
    exact mul_le_mul_of_nonneg_left hrat (sq_nonneg _)
  exact (abs_sub_le _ mid _).trans (add_le_add hc hmid)

end BlockFlow.Rbcd.SaddleSystem.SamplingMagnitudes
