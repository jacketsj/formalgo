import BlockFlow.Ipm.Nonlinear.Cap.SelectionBudget
import BlockFlow.Rbcd.Scalar.GridSampler.Data

/-! # Work charged for expensive draws under rounded sampler weights -/
namespace BlockFlow.Ipm.Nonlinear.Cap.Stored
open Engine Engine.Independent Engine.Stochastic BlockFlow.Rbcd SaddleSystem
open BlockFlow.Rbcd.Budget BlockFlow.Ipm.Nonlinear.Refine Finset

variable {S : SaddleSystem} {rs r : Fin S.N → ℝ} {vs v : Fin S.p → ℝ}
  {U s k Y radius LF η ζ ε : ℝ} {Lc D K : ℕ} [NeZero D]

-- Sketch: selection_count applied to the sampling system. Its block
-- rates are at most the original rates, and a larger cap only reduces
-- the continuous mass. Use alphabet_ge_width for the last discrete draw.
theorem rounded_charge (hu : Initial S rs vs U) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (b : TrialBudget S U s k Y radius LF η ζ ε Lc D K)
    (mag : SamplingMagnitudes S) {B : ℝ} (hB : rate U (s*k) ≤ B)
    (hlive : (∑ c, |r c|) + ∑ j, |v j| < cutoff U) :
    ∑ g : Fin D × Fin D, ((Law.uniform (Fin D × Fin D)).mass g : ℝ) *
      ((if IsBlock S (mag.system.sel2 B D r v g) then 1 else 0 : ℕ) : ℝ) ≤ 2 / k := by
  classical
  by_cases hq : 0 < S.q
  · have hk0 : 0 < k := zero_lt_one.trans_le hk
    have hs0 : 0 ≤ s := zero_le_one.trans hs
    have hU : 0 ≤ U := zero_le_one.trans hu.one_le
    have hB0 : 0 < B := zero_lt_one.trans_le
      ((rate_ge_one hu.one_le (mul_nonneg hs0 hk0.le)).trans hB)
    have hD : k ≤ (D:ℝ) := alphabet_ge_width hu hs hk hq b
    have hD0 : 0 < (D:ℝ) := hk0.trans_le hD
    have hsum : ∑ i, mag.system.blockRate r v i ≤ 52400*U :=
      (sum_le_sum fun i _ => mag.blockRate_le r v i).trans (sum_blockRate_budget hu hlive)
    have hscale : (∑ i,mag.system.blockRate r v i)*k ≤ B := calc
      _ ≤ (52400*U)*k := mul_le_mul_of_nonneg_right hsum hk0.le
      _ ≤ rate U (s*k) := by
        unfold rate
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg hk0.le hU),
          mul_nonneg hU hk0.le,hU]
      _ ≤ B := hB
    have hmass : (∑ i,mag.system.blockRate r v i)/B ≤ 1/k := by
      rw [div_le_div_iff₀ hB0 hk0,one_mul]
      exact hscale
    have hcount := selection_count mag.system hB0 D r v
    have hsame (o : Option (Fin (S.p+S.q))) : IsBlock mag.system o ↔ IsBlock S o := by
      cases o <;> rfl
    simp_rw [hsame] at hcount
    simp only [SaddleSystem.uniform_mass_gen,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,← mul_sum,
      Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    calc
      _ ≤ (1/((D:ℝ)*D))*(((D:ℝ)*(∑ i,mag.system.blockRate r v i)/B+1)*D) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = (∑ i,mag.system.blockRate r v i)/B + 1/D := by field_simp <;> ring
      _ ≤ 1/k + 1/k := add_le_add hmass (one_div_le_one_div_of_le hk0 hD)
      _ = 2/k := by ring
  · have hq0 : S.q=0 := by omega
    have hz : ∀ o : Option (Fin (S.p+S.q)), ¬ IsBlock S o := by
      intro o
      cases o with
      | none => simp [IsBlock]
      | some l =>
        have hl := l.isLt
        simp only [IsBlock]
        omega
    simp only [hz,if_false,Nat.cast_zero,mul_zero,Finset.sum_const_zero]
    positivity

end BlockFlow.Ipm.Nonlinear.Cap.Stored
