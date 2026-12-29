import BlockFlow.Ipm.Nonlinear.Execution.Regularizer.Trace
import BlockFlow.Rbcd.OneStep
import BlockFlow.Rbcd.BlockSolver.Residual

/-! # Regularizer magnitude bounds independent of the cut-quality event

A live iteration bounds its input coordinates by the norm cutoff.
A successful local response is bounded by its prescribed search ball.
The price update after such a step can overshoot that norm cutoff.
The larger forward exponent allowance accommodates precisely this
possibility during the terminal residual check. -/

namespace BlockFlow.Ipm.Nonlinear.Execution.Regularizer

open Gen Rbcd SaddleSystem Finset

theorem small_H {f : Nat} {x : ℝ} (hx : |x| + 1 ≤ (exponentCap f : ℝ)) :
    Supported f (.H x) := by
  have h : (exponentCap f : ℝ) ≤ (2 : ℝ)^exponentCap f := by
    exact_mod_cast (Nat.lt_two_pow_self (n := exponentCap f)).le
  exact hx.trans h

-- Sketch: The inverse sends the integer endpoint of each magnitude
-- interval to its corresponding power-of-two endpoint. Monotonicity
-- bounds the entire signed interval, including both endpoints.
theorem inverse_magnitude {f : Nat} {x : ℝ} (hx : Supported f (.Hinv x)) :
    Supported f (.H (Hinv x)) := by
  change |x| ≤ (exponentCap f : ℝ) at hx
  change |Hinv x| + 1 ≤ (2 : ℝ)^exponentCap f
  let j := exponentCap f
  have he : Hinv (j:ℝ) = (2 : ℝ)^j-1 := by
    rw [← H_on_powers j,Hinv_H]
  have hneg : Hinv (-(j:ℝ)) = -((2 : ℝ)^j-1) := by
    rw [BregGrid.Hinv_odd,he]
  have hb := abs_le.mp hx
  have hlo := Hinv_strictMono.monotone hb.1
  have hhi := Hinv_strictMono.monotone hb.2
  change Hinv (-(j:ℝ)) ≤ Hinv x at hlo
  change Hinv x ≤ Hinv (j:ℝ) at hhi
  rw [hneg] at hlo
  rw [he] at hhi
  have ha := abs_le.mpr ⟨hlo,hhi⟩
  change |Hinv x| + 1 ≤ (2 : ℝ)^j
  linarith

variable {S : SaddleSystem}

/-- The narrow box allows a common bound before the stopped tick. -/
def Narrow (C : ℝ) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) : Prop :=
  (∀ c, |r c| ≤ C) ∧ ∀ j, |v j| ≤ C

/-- A possibly overshooting state can still evaluate all terminal H
queries at the chosen public exponent cutoff. -/
def Wide (f : Nat) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) : Prop :=
  (∀ c, Supported f (.H (r c))) ∧ ∀ j, Supported f (.H (v j))

theorem narrow_wide {f : Nat} {C : ℝ} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (h : Narrow C r v) (hC : C + 1 ≤ (exponentCap f : ℝ)) : Wide f r v :=
  ⟨fun c => small_H (by linarith [h.1 c]),fun j => small_H (by linarith [h.2 j])⟩

theorem norm_narrow {C : ℝ} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (h : (∑ c, |r c|) + (∑ j, |v j|) ≤ C) : Narrow C r v := by
  constructor
  · intro c
    have hc : |r c| ≤ ∑ c, |r c| :=
      single_le_sum (f := fun c => |r c|) (fun _ _ => abs_nonneg _) (mem_univ c)
    exact hc.trans (by linarith [show 0 ≤ ∑ j, |v j| by positivity])
  · intro j
    have hj : |v j| ≤ ∑ j, |v j| :=
      single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    exact hj.trans (by linarith [show 0 ≤ ∑ c, |r c| by positivity])

-- Sketch: The exact price prediction changes H by at most 1/100.
theorem prediction_arg {f : Nat} {C : ℝ} {r : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (h : Narrow C r v) (hC : C + 1 ≤ (exponentCap f : ℝ)) (j : Fin S.p) :
    Supported f (.Hinv (H (v j) - S.priceResidual r v j/S.priceRate r v j)) := by
  have hc := (S.predict_close r v j).1
  unfold predict at hc
  rw [H_Hinv] at hc
  change |H (v j)-S.priceResidual r v j/S.priceRate r v j| ≤ _
  have ht := abs_add_le (H (v j)-S.priceResidual r v j/S.priceRate r v j-H (v j)) (H (v j))
  rw [sub_add_cancel] at ht
  exact ht.trans (by linarith [abs_H_le_abs (v j),h.2 j])

-- Sketch: The column mass is at most one. A nonempty block has
-- rate at least one; an empty block has no changed coordinate.
theorem block_arg {f : Nat} {C R : ℝ} {r w : Fin S.N → ℝ} {v : Fin S.p → ℝ}
    (h : Narrow C r v) (hR : 0 ≤ R) (hC : C + (R + C) + 1 ≤ (exponentCap f : ℝ))
    (hC0 : 0 ≤ C) (i : Fin S.q) (hw : ∀ c, |w c| ≤ R)
    (hoff : ∀ c, S.blk c ≠ i → w c = r c) (j : Fin S.p) :
    Supported f (.Hinv (H (v j) - (∑ c, S.M c j*(w c-r c))/S.blockRate r v i)) := by
  have hm : |∑ c, S.M c j*(w c-r c)| ≤ R+C := calc
    _ ≤ ∑ c, |S.M c j*(w c-r c)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, |S.M c j| *(R+C) := sum_le_sum (fun c _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub_le _ 0 _).trans
        (by simpa using add_le_add (hw c) (h.1 c))) (abs_nonneg _))
    _ = (∑ c, |S.M c j|)*(R+C) := (sum_mul _ _ _).symm
    _ ≤ 1*(R+C) := mul_le_mul_of_nonneg_right (S.col_sum j) (by positivity)
    _ = _ := one_mul _
  have hd : |(∑ c, S.M c j*(w c-r c))/S.blockRate r v i| ≤ R+C := by
    by_cases hi : ∃ c, S.blk c = i
    · obtain ⟨c,hc⟩ := hi
      have hrate := BlockSolver.rate_ge_one S i r v (⟨c,hc⟩ : BlockSolver.Fiber S i)
      rw [abs_div,abs_of_nonneg (zero_le_one.trans hrate)]
      exact (div_le_self (abs_nonneg _) hrate).trans hm
    · have hz : (∑ c, S.M c j*(w c-r c)) = 0 := sum_eq_zero fun c _ => by
        rw [hoff c (fun hc=>hi ⟨c,hc⟩),sub_self,mul_zero]
      simp [hz,show 0 ≤ R+C by positivity]
  change |H (v j) - _| ≤ _
  exact (abs_sub_le _ 0 _).trans (by
    simp only [sub_zero,zero_sub,abs_neg]
    linarith [abs_H_le_abs (v j),h.2 j])

end BlockFlow.Ipm.Nonlinear.Execution.Regularizer
