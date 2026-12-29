import BlockFlow.Rbcd.Scalar.GridSampler.Data
import BlockFlow.Rbcd.General.Helpers

/-! Uniform rate error from rounded static magnitudes, evaluated on the
same decoded primal/price state. The exact column and leaf sums are
conceptual sums; their finite provider maintains the integer numerators. -/

namespace BlockFlow.Rbcd.SaddleSystem.SamplingMagnitudes
open BlockFlow Finset
variable {S : SaddleSystem}

private theorem sum_error {ι : Type} [Fintype ι] (t : Finset ι) (f g : ι → ℝ) {e M : ℝ}
    (he : 0 ≤ e) (hM : (Fintype.card ι : ℝ) ≤ M)
    (h : ∀ i ∈ t, f i - g i ≤ e) : (∑ i ∈ t, f i) - (∑ i ∈ t, g i) ≤ M * e := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _ ∈ t, e := sum_le_sum h
    _ = (t.card : ℝ) * e := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((show (t.card : ℝ) ≤ Fintype.card ι by exact_mod_cast card_le_univ t).trans hM) he

theorem mBlock_error (a : SamplingMagnitudes S) {e M : ℝ} (he : 0 ≤ e)
    (ha : a.Accurate e) (hN : (S.N : ℝ) ≤ M) (i : Fin S.q) (j : Fin S.p) :
    S.mBlock i j - a.system.mBlock i j ≤ M * e := by
  unfold SaddleSystem.mBlock
  change (∑ c with S.blk c = i, |S.M c j|) - ∑ c with S.blk c = i, |a.matrix c j| ≤ _
  exact sum_error _ _ _ he (by simpa using hN) fun c _ => by
    rw [abs_of_nonneg (a.matrix_nonneg c j)]
    exact ha.matrix c j

private theorem bCoef_bound {r : Fin S.N → ℝ} {M : ℝ} (hM : 1 ≤ M) (hN : (S.N : ℝ) ≤ M)
    (hr : ∀ c, |r c| ≤ M) (i : Fin S.q) : S.bCoef r i ≤ 2 * M ^ 2 := by
  unfold SaddleSystem.bCoef
  let t := univ.filter (fun c => S.blk c = i)
  have hc : (t.card : ℝ) ≤ M := by
    have h' : t.card ≤ S.N := by simpa using card_le_univ t
    exact (show (t.card : ℝ) ≤ S.N by exact_mod_cast h').trans hN
  have hsum : ∑ c ∈ t, |r c| ≤ M * M := calc
    _ ≤ ∑ _ ∈ t, M := sum_le_sum fun c _ => hr c
    _ = (t.card : ℝ) * M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by linarith)
  change t.card + (∑ c ∈ t, |r c|) ≤ _
  nlinarith

/-- A uniform absolute rate error, irrespective of block size. The
bound charges all coordinates even when only a few are nonzero. -/
theorem optWeight_error (a : SamplingMagnitudes S) {e M : ℝ} (he : 0 ≤ e) (hM : 1 ≤ M)
    (ha : a.Accurate e) (hN : (S.N : ℝ) ≤ M) (hp : (S.p : ℝ) ≤ M) (hq : (S.q : ℝ) ≤ M)
    {r : Fin S.N → ℝ} {v : Fin S.p → ℝ} (hr : ∀ c, |r c| ≤ M) (hv : ∀ j, |v j| ≤ M)
    (k : Fin (S.p + S.q)) : S.optWeight r v k - a.system.optWeight r v k ≤ 1024 * M ^ 4 * e := by
  have hM0 : 0 ≤ M := by linarith
  have hM2 : 1 ≤ M^2 := one_le_pow₀ hM
  have hM4 : 1 ≤ M^4 := one_le_pow₀ hM
  have hm14 : M ≤ M^4 := by simpa using pow_le_pow_right₀ hM (show 1 ≤ 4 by decide)
  have hm34 : M^3 ≤ M^4 := pow_le_pow_right₀ hM (by decide)
  have he4 : e ≤ M^4*e := by nlinarith
  have hme4 : M*e ≤ M^4*e := mul_le_mul_of_nonneg_right hm14 he
  have hm3e4 : M^3*e ≤ M^4*e := mul_le_mul_of_nonneg_right hm34 he
  refine Fin.addCases (motive := fun k => S.optWeight r v k - a.system.optWeight r v k ≤
    1024 * M ^ 4 * e) ?_ ?_ k
  · intro j
    have hprod (i : Fin S.q) : S.mBlock i j * S.bCoef r i - a.system.mBlock i j * S.bCoef r i ≤
        2*M^3*e := by
      rw [← sub_mul]
      calc
        _ ≤ (M*e) * (2*M^2) := mul_le_mul (a.mBlock_error he ha hN i j)
          (bCoef_bound hM hN hr i) (bCoef_nonneg_gen S r i) (by positivity)
        _ = _ := by ring
    have hsum : (∑ i, S.mBlock i j * S.bCoef r i) - (∑ i, a.system.mBlock i j * S.bCoef r i) ≤
        2*M^4*e := (sum_error univ _ _ (by positivity : 0 ≤ 2*M^3*e) (by simpa using hq)
          (fun i _ => hprod i)).trans_eq (by ring)
    rw [a.optWeight_price]
    simp only [SaddleSystem.optWeight,Fin.addCases_left]
    unfold SaddleSystem.priceRate
    change 200 * (S.aCoef v j + |S.g j| + ∑ i, S.mBlock i j * S.bCoef r i) -
      200 * (S.aCoef v j + |a.offset j| + ∑ i, a.system.mBlock i j * S.bCoef r i) ≤ _
    rw [abs_of_nonneg (a.offset_nonneg j)]
    linarith [ha.offset j,hsum,mul_nonneg (pow_nonneg hM0 4) he]
  · intro i
    have hprod (j : Fin S.p) : S.mBlock i j * S.aCoef v j - a.system.mBlock i j * S.aCoef v j ≤
        2*M^2*e := by
      rw [← sub_mul]
      calc
        _ ≤ (M*e) * (2*M) := mul_le_mul (a.mBlock_error he ha hN i j)
          (by unfold SaddleSystem.aCoef; linarith [hv j]) (aCoef_nonneg_gen S v j) (by positivity)
        _ = _ := by ring
    have hsum : (∑ j, S.mBlock i j * S.aCoef v j) - (∑ j, a.system.mBlock i j * S.aCoef v j) ≤
        2*M^3*e := (sum_error univ _ _ (by positivity : 0 ≤ 2*M^2*e) (by simpa using hp)
          (fun j _ => hprod j)).trans_eq (by ring)
    have hf : (∑ c with S.blk c=i, |S.F 0 c|) - ∑ c with S.blk c=i, |a.primal c| ≤ M*e :=
      sum_error _ _ _ he (by simpa using hN) fun c _ => by
        rw [abs_of_nonneg (a.primal_nonneg c)]; exact ha.primal c
    rw [a.optWeight_block]
    simp only [SaddleSystem.optWeight,Fin.addCases_right]
    unfold SaddleSystem.blockRate
    change 200 * (S.bCoef r i + ∑ c with S.blk c=i, |S.F 0 c| + ∑ j, S.mBlock i j * S.aCoef v j) -
      200 * (S.bCoef r i + ∑ c with S.blk c=i, |a.primal c| +
        ∑ j, a.system.mBlock i j * S.aCoef v j) ≤ _
    linarith [mul_nonneg (pow_nonneg hM0 4) he]

end BlockFlow.Rbcd.SaddleSystem.SamplingMagnitudes
