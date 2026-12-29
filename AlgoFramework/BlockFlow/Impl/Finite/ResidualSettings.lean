import BlockFlow.Impl.Finite.ResidualGap
import BlockFlow.Ipm.Driver.BlockGridSettings
import BlockFlow.Ipm.Driver.ScalarAccuracySize

/-!
# Public grid precision for the outward residual checker

The existing fine block grid also pays for independent final residual
evaluation. The denominator guard uses the scalar solution margin.
The residual slack has an inverse-polynomial lower bound
B^(-11k-496), far larger than the residual numerical error on the
already chosen working grid.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim

variable {S : SaddleSystem}

theorem residualSlack_lower (a : ScalarData S) {B U ss Bmin Bmax η : ℝ} {k : Nat}
    (hB : 2 ≤ B) (hU : 1 ≤ U) (hUB : U ≤ B^(k+20))
    (hs0 : 0 ≤ ss) (hs : ss ≤ B^(k+2)) (hh : a.h ≤ 15)
    (hmin : 1/B^(k+10) ≤ Bmin) (hmax : 0 ≤ Bmax) (hmaxB : Bmax ≤ B^87)
    (hη : 1/B^(5*k+201) ≤ η) :
    1/B^(11*k+496) ≤ residualSlack a U ss Bmin Bmax η := by
  let LF := a.lipschitz U ss Bmin Bmax
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hLF := (scalar_regularity_sizes a hB hU hUB hs0 hs hmin hmax hmaxB hh).2
  have hLF0 : 0 ≤ LF := by
    unfold LF ScalarData.lipschitz
    exact div_nonneg (mul_nonneg hmax a.h_pos.le) (sq_nonneg _)
  have htwo : (2 : ℝ) ≤ B^(6*k+293) :=
    hB.trans (by simpa using pow_le_pow_right₀ hB1 (show 1 ≤ 6*k+293 by omega))
  have hs' := hs.trans (pow_le_pow_right₀ hB1 (show k+2 ≤ 6*k+293 by omega))
  have hden : 2+LF+ss ≤ B^(6*k+295) := calc
    _ ≤ B^(6*k+293)*3 := by linarith only [htwo,hLF,hs']
    _ ≤ B^(6*k+293)*B^2 := mul_le_mul_of_nonneg_left
      (constant_le_power hB (by norm_num)) (by positivity)
    _ = _ := by rw [← pow_add]
  unfold residualSlack
  rw [show 11*k+496=(5*k+201)+(6*k+295) by omega]
  exact div_ge_inv_power hB0 (by linarith) hη hden

/-- No extra grid refinement is required for the final outward check
beyond the existing block working grid. -/
theorem residualBudget_public (a : ScalarData S) {R U ss Bmin Bmax η : ℝ} {k n : Nat}
    (hR : 2 ≤ R) (hU : 1 ≤ U) (hUB : U ≤ dyadicScale R^(k+20))
    (hdim : (S.N : ℝ)+S.p ≤ U) (hs0 : 0 ≤ ss) (hs : ss ≤ dyadicScale R^(k+2))
    (hhlo : 1/dyadicScale R^85 ≤ a.h) (hhhi : a.h ≤ 15)
    (hb : a.Bounds Bmin Bmax)
    (hmin : 1/dyadicScale R^(k+10) ≤ Bmin) (hmax : Bmax ≤ dyadicScale R^87)
    (hη : 1/dyadicScale R^(5*k+201) ≤ η) (hgrid : blockGridMin R k ≤ n) :
    ResidualBudget a n U (ScalarData.margin U ss Bmin Bmax) η
      (residualSlack a U ss Bmin Bmax η) (blockMagnitude R k) := by
  let B := dyadicScale R
  let M := blockMagnitude R k
  let θ := ScalarData.margin U ss Bmin Bmax
  let τ := residualSlack a U ss Bmin Bmax η
  let q := blockGridError R k
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hM : 1 ≤ M := blockMagnitude_ge hR k
  have hMpos : 0 < M := by linarith
  have hn : 0 < n := (gridAt_pos R _).trans_le hgrid
  have hq : 0 ≤ q := by unfold q blockGridError; positivity
  have hunit : 1/(n : ℝ) ≤ q := blockGridError_of_scale hR hgrid
  have hUM : U ≤ M := hUB.trans (pow_le_pow_right₀ hB1 (by omega))
  have hcut : cutoff U ≤ M := ((a.responseBound_cover _).trans (a.responseBound_le_priceBound _)).trans
    ((scalar_priceBound_power a hB hU hUB hdim hhlo).trans (pow_le_pow_right₀ hB1 (by omega)))
  have hMargin := scalar_margin_lower hB hU hUB hs0 hs hmin hb.max_nonneg hmax
  have hθ : 1/M ≤ θ := (inv_power_le_of_le hB (show 3*k+100 ≤ 4*k+100 by omega)).trans hMargin
  have hτ := residualSlack_lower a hB hU hUB hs0 hs hhhi hmin hb.max_nonneg hmax hη
  have hdenError : M*(1/(n : ℝ)) ≤ θ/8 := by
    have hh : M*(1/(n : ℝ)) ≤ M*q := mul_le_mul_of_nonneg_left hunit hMpos.le
    have hsmall := (blockGrid_budget hR k).2.2.2.2
    change 4096*M^5*q ≤ 1/4 at hsmall
    have hp : M^2*q ≤ M^5*q :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by decide)) hq
    have hmul : 8*M*(M*q) ≤ 1 := by nlinarith
    have he : M*q ≤ (1/M)/8 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
      apply (le_div_iff₀ hMpos).mpr
      nlinarith
    exact hh.trans (he.trans (div_le_div_of_nonneg_right hθ (by norm_num)))
  have hResidualError : residualError M n ≤ τ/2 := by
    have hconst : (200 : ℝ) ≤ B^8 := constant_le_power hB (by norm_num)
    have hmult : 200*M^4 ≤ B^(16*k+408) := calc
      _ ≤ B^8*M^4 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hMpos.le _)
      _ = _ := by
        unfold M blockMagnitude B
        rw [← pow_mul,← pow_add]
        congr 1
        omega
    have herr : 200*M^4*(1/(n : ℝ)) ≤ 1/B^(11*k+496) := calc
      _ ≤ B^(16*k+408)*q := mul_le_mul hmult hunit (by positivity) (by positivity)
      _ = 1/B^(90*k+2878) := by
        unfold q blockGridError
        change B^(16*k+408)*(1/B^(106*k+3286))=1/B^(90*k+2878)
        rw [mul_one_div,show 106*k+3286=(16*k+408)+(90*k+2878) by omega,
          pow_add B (16*k+408) (90*k+2878), ← div_div, div_self (pow_ne_zero _ hB0.ne')]
      _ ≤ _ := inv_power_le_of_le hB (by omega)
    unfold residualError
    linarith [herr,hτ]
  have hηpos : 0 < η := (by positivity : 0 < 1/B^(5*k+201)).trans_le hη
  have hLF : 0 ≤ a.lipschitz U ss Bmin Bmax := a.lipschitz_nonneg hb
  have hτpos : 0 < τ := (by positivity : 0 < 1/B^(11*k+496)).trans_le hτ
  have hτle : τ ≤ η := by
    unfold τ residualSlack
    apply div_le_self hηpos.le
    linarith
  refine ⟨hn,hM,?_,?_,hcut,?_,hθ,hdenError,hResidualError,hτpos,hτle⟩
  · exact (show (S.N : ℝ) ≤ U by linarith [Nat.cast_nonneg (α := ℝ) S.p]).trans hUM
  · exact (show (S.p : ℝ) ≤ U by linarith [Nat.cast_nonneg (α := ℝ) S.N]).trans hUM
  · intro c
    rw [abs_of_pos (a.B_pos c)]
    exact (hb.upper c).trans (hmax.trans (pow_le_pow_right₀ hB1 (by omega)))

end BlockFlow.Impl.Finite
