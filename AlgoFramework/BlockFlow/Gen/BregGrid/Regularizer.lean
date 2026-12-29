import BlockFlow.Gen.BregCompute
import Engine.FixedGridDyadic

/-! The finite dyadic grid evaluator implements the actual BlockFlow
regularizer. These semantic laws use real analysis only in proofs.
Execution takes signed natural parts and an explicit common denominator. -/

namespace BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Dyadic Engine.GridBracket BregCompute

/-- The public Bregman estimates imply nonexpansiveness of H. -/
theorem H_lipschitz (x y : ℝ) : |H x - H y| ≤ |x - y| := by
  have hsum : D1 x y + D1 y x = (H x - H y) * (x - y) := by unfold D1; ring
  have hb := add_le_add (D1_upper x y) (D1_upper y x)
  have hs : |(H x - H y) * (x - y)| ≤ (x - y) ^ 2 := by
    rw [← hsum, abs_of_nonneg (add_nonneg (D1_nonneg x y) (D1_nonneg y x))]
    nlinarith
  rw [abs_mul, ← sq_abs, pow_two] at hs
  by_cases h : x = y
  · simp [h]
  · have hp : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr h)
    exact le_of_mul_le_mul_right hs hp

/-- The exact mathematical H branch agrees with the grid level,
including its shared endpoints. -/
theorem H_affine {x : ℝ} (j : Nat) (hx : 0 ≤ x)
    (hlo : (2 : ℝ) ^ j ≤ x + 1) (hhi : x + 1 ≤ (2 : ℝ) ^ (j + 1)) :
    H x = (x + 1) / (2 : ℝ) ^ j + (j : ℝ) - 1 := by
  have hh : |x| + 1 ≤ twoPow ℝ (j + 1) := by simpa [twoPow, abs_of_nonneg hx] using hhi
  rw [← evalH_eq_H (j + 1) x hh,
    evalH_formula (j + 1) x j (Nat.le_succ _) (by simpa [twoPow, abs_of_nonneg hx] using hlo) hh]
  simp [hFormula, hPositive, hx, twoPow]
  ring

/-- The inverse branch agrees with the integer level, even at a
shared breakpoint. -/
theorem Hinv_affine {y : ℝ} (j : Nat) (hy : 0 ≤ y)
    (hlo : (j : ℝ) ≤ y) (hhi : y ≤ (j : ℝ) + 1) :
    Hinv y = (2 : ℝ) ^ j * (y + 1 - (j : ℝ)) - 1 := by
  have hh : |y| ≤ ((j + 1 : Nat) : ℝ) := by simpa [abs_of_nonneg hy] using hhi
  rw [← evalHinv_eq_Hinv (j + 1) y hh,
    evalHinv_formula (j + 1) y j (Nat.le_succ _) hh
      (by simpa [abs_of_nonneg hy] using hlo) (by simpa [abs_of_nonneg hy] using hhi)]
  simp [invFormula, invPositive, hy, twoPow]
  ring

theorem Hinv_odd (y : ℝ) : Hinv (-y) = -Hinv y := by
  apply H_strictMono.injective
  rw [H_Hinv, H_neg, H_Hinv]

private theorem value_nonneg_of_sign (S : Nat) {p : Parts} (h : p.2 ≤ p.1) :
    0 ≤ value S p := by
  unfold value raw
  apply div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (Nat.cast_nonneg _)

private theorem value_nonpos_of_sign (S : Nat) {p : Parts} (h : ¬ p.2 ≤ p.1) :
    value S p ≤ 0 := by
  unfold value raw
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast Nat.le_of_not_ge h))
    (Nat.cast_nonneg _)

/-- Forward evaluation on any represented value is accurate within a
single grid unit. The forward power cap is automatically large enough. -/
theorem forward_error {S : Nat} (hS : 0 < S) (p : Parts) :
    |value S (forward S p) - H (value S p)| < 1 / (S : ℝ) := by
  let n := magnitude (Engine.FixedGrid.normalize p)
  have he := forwardMagnitude_error hS n
  have hn : point S n = |value S p| := point_normalized_magnitude S p
  obtain ⟨hlo, hhi⟩ := level_point_bounds hS n
  have hf := H_affine (level S n) (point_nonneg S n) hlo hhi
  rw [← hf] at he
  change |value S (signed p (forwardMagnitude S n)) - H (value S p)| < _
  rw [value_signed]
  by_cases h : p.2 ≤ p.1
  · rw [if_pos h]
    have hv : point S n = value S p := hn.trans (abs_of_nonneg (value_nonneg_of_sign S h))
    simpa [hv] using he
  · rw [if_neg h]
    have hv : point S n = -value S p := hn.trans (abs_of_nonpos (value_nonpos_of_sign S h))
    rw [hv, H_neg] at he
    rw [show -point S (forwardMagnitude S n) - H (value S p) =
      -(point S (forwardMagnitude S n) - -H (value S p)) by ring, abs_neg]
    exact he

/-- Forward evaluation of a perturbed input adds at most its absolute
representation error to the one grid unit of arithmetic error. -/
theorem forward_approx {S : Nat} (hS : 0 < S) {p : Parts} {x e : ℝ}
    (h : |value S p - x| ≤ e) :
    |value S (forward S p) - H x| ≤ 1 / (S : ℝ) + e :=
  (abs_sub_le _ (H (value S p)) _).trans
    (add_le_add (forward_error hS p).le ((H_lipschitz _ _).trans h))

/-- No extra rounding is needed for inverse evaluation of a represented
argument when the supplied cap contains its branch power. -/
theorem inverse_exact {S cap : Nat} (hS : 0 < S) (p : Parts)
    (hcap : 2 ^ inverseLevel S (magnitude (Engine.FixedGrid.normalize p)) ≤ cap) :
    value S (inverse S cap p) = Hinv (value S p) := by
  let n := magnitude (Engine.FixedGrid.normalize p)
  have he := inverseMagnitude_exact hS n hcap
  have hn : point S n = |value S p| := point_normalized_magnitude S p
  obtain ⟨hlo, hhi⟩ := inverseLevel_point_bounds hS n
  have hf := Hinv_affine (inverseLevel S n) (point_nonneg S n) hlo hhi
  rw [← hf] at he
  change value S (signed p (inverseMagnitude S cap n)) = Hinv (value S p)
  rw [value_signed]
  by_cases h : p.2 ≤ p.1
  · rw [if_pos h]
    have hv : point S n = value S p := hn.trans (abs_of_nonneg (value_nonneg_of_sign S h))
    simpa [hv] using he
  · rw [if_neg h]
    have hv : point S n = -value S p := hn.trans (abs_of_nonpos (value_nonpos_of_sign S h))
    rw [he, hv, Hinv_odd, neg_neg]

/-- The required inverse branch power never exceeds one plus the magnitude
of the actual inverse output. This exposes a polynomial cap whenever a
bound on the exact price response is available. -/
theorem inverse_power_bound {S : Nat} (hS : 0 < S) (p : Parts) :
    ((2 ^ inverseLevel S (magnitude (Engine.FixedGrid.normalize p)) : Nat) : ℝ) ≤
      1 + |Hinv (value S p)| := by
  let n := magnitude (Engine.FixedGrid.normalize p)
  let j := inverseLevel S n
  have hn : point S n = |value S p| := point_normalized_magnitude S p
  obtain ⟨hlo, hhi⟩ := inverseLevel_point_bounds hS n
  have hf := Hinv_affine j (point_nonneg S n) hlo hhi
  have hge : (2 : ℝ) ^ j ≤ 1 + Hinv (point S n) := by
    rw [hf]
    have hp : 0 ≤ (2 : ℝ) ^ j := by positivity
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hlo)]
  push_cast
  change (2 : ℝ) ^ j ≤ _
  apply hge.trans
  rw [hn]
  by_cases h : 0 ≤ value S p
  · rw [abs_of_nonneg h]
    linarith [le_abs_self (Hinv (value S p))]
  · rw [abs_of_nonpos (le_of_not_ge h), Hinv_odd]
    linarith [neg_le_abs (Hinv (value S p))]

/-- A small exponent error amplifies by at most the existing inverse
perturbation factor. A cap based on the unperturbed inverse magnitude
is sufficient for the perturbed evaluation. -/
theorem inverse_approx {S cap : Nat} (hS : 0 < S) {p : Parts} {y e : ℝ}
    (h : |value S p - H y| ≤ e) (he : e ≤ 1 / 4)
    (hcap : 2 * (1 + |y|) ≤ (cap : ℝ)) :
    |value S (inverse S cap p) - y| ≤ 2 * (1 + |y|) * e := by
  have hp := Hinv_perturb y (value S p - H y) (h.trans he)
  rw [show H y + (value S p - H y) = value S p by ring] at hp
  have herr := hp.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hbound : 1 + |Hinv (value S p)| ≤ 2 * (1 + |y|) := by
    have ht := abs_sub_abs_le_abs_sub (Hinv (value S p)) y
    have hsmall := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * (1 + |y|) by positivity)
    linarith [abs_nonneg y]
  have hc := (inverse_power_bound hS p).trans (hbound.trans hcap)
  rw [inverse_exact hS p (by exact_mod_cast hc)]
  exact herr

end BlockFlow.Gen.BregGrid
