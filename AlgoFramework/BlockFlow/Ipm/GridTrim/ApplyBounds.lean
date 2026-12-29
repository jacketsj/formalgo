import BlockFlow.Ipm.GridTrim.Active
import Engine.FixedGridTrimApply

/-! The coefficient-relative error of the one-quotient trim update fits
an inverse-polynomial error budget, even for the largest admissible
multipliers. The same active state facts control exact trimmed-point
positivity and the rounded flow numerators. -/

namespace BlockFlow.Ipm.GridTrim

open Engine Engine.GridBracket BlockFlow.Impl BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop BlockFlow.Ipm.Driver

variable {I : BlockInstance} {C : Nat}

/-- Per-edge application of the multiplier numerator from the edge's
actual group. The coefficient and flow are the original input words. -/
def flowIndices (x : IpmIn Nat I.n I.m I.J C I.K) (S : Nat) (lam : Fin I.J → Nat) :
    Fin I.m → Nat := fun e => FixedGridTrim.Apply.index S (lam (x.group e)) (x.coeff e,x.flow e)

private theorem apply_error_cap (B : ℝ) (hB : 2 ≤ B) :
    1 / B ^ 52 + 1 / B ^ 52 + B ^ 11 * (1 / B ^ 52) ≤ 1 / B ^ 40 := by
  have hBpos : 0 < B := by linarith
  have hB11 : 2 ≤ B ^ 11 := calc
    _ ≤ B := hB
    _ ≤ _ := by simpa using pow_le_pow_right₀ (show 1 ≤ B by linarith) (show 1 ≤ (11:Nat) by decide)
  calc
    _ = (2 + B ^ 11) / B ^ 52 := by ring
    _ ≤ 2 * B ^ 11 / B ^ 52 := div_le_div_of_nonneg_right (by linarith) (pow_nonneg hBpos.le _)
    _ ≤ B * B ^ 11 / B ^ 52 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (pow_nonneg hBpos.le _)) (pow_nonneg hBpos.le _)
    _ = _ := by field_simp

theorem apply_error_half (B : ℝ) (hB : 2 ≤ B) : 1 / B ^ 40 ≤ (1 / B ^ 25) / 2 := by
  have hBpos : 0 < B := by linarith
  have hB15 : 2 ≤ B ^ 15 := calc
    _ ≤ B := hB
    _ ≤ _ := by simpa using pow_le_pow_right₀ (show 1 ≤ B by linarith) (show 1 ≤ (15:Nat) by decide)
  have hpow : 2 * B ^ 25 ≤ B ^ 40 := calc
    _ ≤ B ^ 15 * B ^ 25 := mul_le_mul_of_nonneg_right hB15 (pow_nonneg hBpos.le _)
    _ = _ := by ring
  rw [show (1 / B ^ 25) / 2 = 1 / (2 * B ^ 25) by ring]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hpow

/-- Applying a valid grid multiplier to rounded input flow and coefficient
coordinates preserves positivity and decreases the represented flow. The
absolute and relative approximation bounds concern the exact mathematical
trim of the active state under the same decoded multipliers. -/
theorem active_apply_bounds {f0 : Fin I.m → ℝ} {L ε δ R : ℝ}
    (hf0 : I.StrictlyFeasible f0) (hcurv : CurvatureBound L I.totalCost)
    (hm : 1 ≤ (I.m : ℝ)) (h : DataBounds I f0 L ε δ R)
    {p : Phase} {r : Nat} {s : IpmState I}
    (hs : ActiveInv (chosenSchedule I f0 L R) (costGrad I.totalCost) ε p r s)
    {x : IpmIn Nat I.n I.m I.J C I.K} (hr : Rounded I s.X x (gridScale R))
    (hg : x.group = I.group) (lam : Fin I.J → Nat)
    (hlam : TrimOK s (fun j => point (gridScale R) (lam j))) (e : Fin I.m) :
    let t := (trimState s (fun j => point (gridScale R) (lam j))).X (.inl e)
    let q := flowIndices x (gridScale R) lam e
    |point (gridScale R) q - t| ≤ 1 / (dyadicScale R) ^ 40 ∧
      |point (gridScale R) q - t| ≤ (1 / (dyadicScale R) ^ 15) * t ∧
      0 < q ∧ q ≤ x.flow e := by
  let B := dyadicScale R
  let S := gridScale R
  let t := (trimState s (fun j => point S (lam j))).X (.inl e)
  let q := flowIndices x S lam e
  have hB := h.mono (le_dyadicScale R)
  have hBpos : 0 < B := by linarith [hB.two_le]
  have hx := active_point_bounds hf0 hcurv hm h hs
  have htx := trimmed_point_bounds hf0 hcurv hm h hs hlam (.inl e)
  change 1 / B ^ 25 ≤ t ∧ t ≤ B ^ 10 at htx
  have ha := I.coeff_pos e
  have hf : 0 ≤ I.flowOf s.X e := (hs.ipm.2.1 (.inl e)).le
  have hrati : I.flowOf s.X e / I.coeff e ≤ B ^ 11 := by
    rw [div_eq_mul_inv, show B ^ 11 = B ^ 10 * B by ring]
    exact mul_le_mul (hx (.inl e)).2 (hB.inv_coeff_le e)
      (inv_nonneg.mpr ha.le) (pow_nonneg hBpos.le _)
  have he := FixedGridTrim.Apply.apply_error S (lam (I.group e)) (gridScale_pos R)
    (x.coeff e,x.flow e) ha hf (hr.coeff e) (hr.flow e)
  have hq : q = FixedGridTrim.Apply.index S (lam (I.group e)) (x.coeff e,x.flow e) := by
    simp only [q, flowIndices, hg]
  change |point S (FixedGridTrim.Apply.index S (lam (I.group e)) (x.coeff e,x.flow e)) - t| ≤
    _ at he
  rw [← hq, gridScale_cast] at he
  have herror : |point S q - t| ≤ 1 / B ^ 40 := by
    apply he.trans
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hrati (by positivity))).trans
      (apply_error_cap B hB.two_le)
  have hrelative : 1 / B ^ 40 ≤ (1 / B ^ 15) * t := calc
    _ = (1 / B ^ 15) * (1 / B ^ 25) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left htx.1 (by positivity)
  refine ⟨herror, herror.trans hrelative, ?_, ?_⟩
  · change 0 < q
    have htpos : 0 < 1 / B ^ 25 := by positivity
    have hpos : 0 < point S q := by
      linarith [(abs_le.mp herror).1, htx.1, apply_error_half B hB.two_le]
    by_contra! hn
    have heq : q = 0 := by omega
    simp [point,heq] at hpos
  · change q ≤ x.flow e
    rw [hq]
    exact FixedGridTrim.Apply.index_le _ _ _

end BlockFlow.Ipm.GridTrim
