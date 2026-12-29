import BlockFlow.Ipm.GridTrim.Contract
import BlockFlow.Ipm.GridTrim.ScaleBounds

/-! Sufficient coordinate-wise rounding assumptions at the polynomial
scale B. The represented load is rounded upward, while the original
coefficient and flow numerators may have two-sided errors. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl Finset

variable {I : BlockInstance} {L : Nat}

/-- The finite input representation needed by the word trim. No arithmetic
combination of these coordinates is supplied as an input field. -/
structure Rounded (I : BlockInstance) (X : I.Coord → ℝ)
    (x : IpmIn Nat I.n I.m I.J L I.K) (S : Nat) : Prop where
  members : Members I x.members
  coeff : ∀ e, |point S (x.coeff e) - I.coeff e| ≤ 1 / (S : ℝ)
  flow : ∀ e, |point S (x.flow e) - I.flowOf X e| ≤ 1 / (S : ℝ)
  loadLower : ∀ j, I.loadOf X j ≤ point S (x.load j)
  loadError : ∀ j, point S (x.load j) ≤ I.loadOf X j + 1 / (S : ℝ)

/-- Coefficient and flow rounding and the grid multiplication together
establish the row accuracy premise of the trim theorem. -/
theorem agreement_of_bounds {X : I.Coord → ℝ}
    {x : IpmIn Nat I.n I.m I.J L I.K} {S : Nat} {B : ℝ}
    (hB : 2 ≤ B) (hS : 0 < S) (hscale : (S : ℝ) = B ^ 52)
    (hX : I.Pos X) (hc : ∀ e, I.coeff e ≤ B)
    (hf : ∀ e, I.flowOf X e ≤ B ^ 10) (hz : ∀ j, 1 / B ^ 25 ≤ I.loadOf X j)
    (hr : Rounded I X x S) :
    Agreement I X x S (fun _ => B ^ 12 / B ^ 52) (fun _ => B ^ 12) := by
  refine ⟨hr.members, hr.loadLower, ?_, ?_⟩
  · intro j
    have h := hr.loadError j
    rw [hscale] at h
    linarith [grid_load_error B hB, hz j]
  · intro j e _
    have hcoeff := (I.coeff_pos e).le
    have hflow : 0 ≤ I.flowOf X e := (hX (.inl e)).le
    have hBpos : 0 ≤ B := by linarith
    have hq : 0 ≤ 1 / B ^ 52 := by positivity
    have he := FixedGridFraction.product_error S hS (x.coeff e, x.flow e)
      (hr.coeff e) (hr.flow e)
    rw [abs_of_nonneg hcoeff, abs_of_nonneg hflow, hscale] at he
    have he' : |point S (FixedGridFraction.product S (x.coeff e, x.flow e)) -
        I.coeff e * I.flowOf X e| ≤ B ^ 12 / B ^ 52 := by
      apply he.trans
      calc
        _ ≤ 1 / B ^ 52 + (1 / B ^ 52) * (1 / B ^ 52) + B * (1 / B ^ 52) + (1 / B ^ 52) * B ^ 10 :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc e) hq))
            (mul_le_mul_of_nonneg_left (hf e) hq)
        _ ≤ _ := grid_product_error B hB
    have hp : I.coeff e * I.flowOf X e ≤ B ^ 11 := by
      rw [show B ^ 11 = B * B ^ 10 by ring]
      exact mul_le_mul (hc e) (hf e) hflow hBpos
    refine ⟨mul_nonneg hcoeff hflow, he', ?_⟩
    have hp' := (abs_le.mp he').2
    linarith [grid_product_cap B hB]

/-- The coordinate and load bounds and a sufficient exact-field bisection
budget yield all three independent precision inequalities. Three additional
halvings reduce the remaining width contribution by a factor eight. -/
theorem accuracy_of_bounds {X : I.Coord → ℝ} {S nb : Nat} {B : ℝ}
    (hB : 2 ≤ B) (hS : 0 < S) (hscale : (S : ℝ) = B ^ 52)
    (hX : I.Pos X) (hm : (I.m : ℝ) ≤ B)
    (hz : ∀ j, 1 / B ^ 25 ≤ I.loadOf X j)
    (hP : ∀ j, I.P (I.flowOf X) j ≤ B ^ 12)
    (hnb : ∀ j, I.P (I.flowOf X) j ^ 2 * (I.groupSize j / I.loadOf X j) / 2 ^ nb ≤
      I.loadOf X j) :
    Accuracy I X S (nb + 3) (fun _ => B ^ 12 / B ^ 52) (fun _ => B ^ 12) := by
  have hBpos : 0 ≤ B := by linarith
  refine ⟨hS, ?_, ?_, ?_⟩
  · intro j
    have hk : I.groupSize j ≤ I.m := by
      unfold BlockInstance.groupSize
      simpa using card_le_univ (s := univ.filter (fun e : Fin I.m => I.group e = j))
    have hk' : (I.groupSize j : ℝ) ≤ B :=
      (show (I.groupSize j : ℝ) ≤ I.m by exact_mod_cast hk).trans hm
    rw [hscale]
    have he : 0 ≤ B ^ 12 / B ^ 52 + (1 + B ^ 12) / B ^ 52 := by positivity
    exact (mul_le_mul_of_nonneg_right hk' he).trans
      ((grid_sum_error B hB).trans (div_le_div_of_nonneg_right (hz j) (by norm_num)))
  · intro j
    have hp : 0 ≤ I.P (I.flowOf X) j := by
      unfold BlockInstance.P
      exact sum_nonneg fun e _ => mul_nonneg (I.coeff_pos e).le (hX (.inl e)).le
    have hsquare : I.P (I.flowOf X) j ^ 2 ≤ B ^ 24 := by
      rw [show B ^ 24 = (B ^ 12) ^ 2 by ring]
      exact pow_le_pow_left₀ hp (hP j) 2
    rw [hscale]
    exact (div_le_div_of_nonneg_right hsquare (pow_nonneg hBpos _)).trans
      ((grid_spacing B hB).trans (div_le_div_of_nonneg_right (hz j) (by norm_num)))
  · intro j
    rw [pow_add, div_mul_eq_div_div, show (2:ℝ) ^ 3 = 8 by norm_num]
    exact div_le_div_of_nonneg_right (hnb j) (by norm_num)

end BlockFlow.Ipm.GridTrim
