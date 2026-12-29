import Engine.FixedGridPrice
import Engine.FixedGridDotError

/-! Real interpretation of the exact rate and residual numerators. The
only arithmetic rounding in either exponent formula after evaluating H
is the final quotient. The rate's returned grid representation likewise
uses one quotient, independently of the number of sparse entries. -/

namespace Engine.FixedGrid.Price

private theorem raw_scaled {S : Nat} (hS : 0 < S) (p : Parts) : raw p = (S : ℝ) * value S p := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  unfold value
  field_simp

private theorem mag_scaled {S : Nat} (hS : 0 < S) (p : Parts) :
    (magnitude (normalize p) : ℝ) = (S : ℝ) * |value S p| := by
  rw [magnitude_eq_abs _ (normalize_canonical p),raw_normalize,raw_scaled hS p,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg S)]

/-- Truncate a ratio of two squared - grid signed numerators. -/
theorem scaled_ratio_error {S : Nat} (hS : 0 < S) (N D : Parts) {n d : ℝ}
    (hN : raw N = (S : ℝ) ^ 2 * n) (hD : raw D = (S : ℝ) ^ 2 * d) :
    |value S (div S N D) - n / d| < 1 / (S : ℝ) := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  have he : value S N / value S D = n / d := by
    unfold value
    rw [hN,hD]
    by_cases hd : d = 0
    · simp [hd]
    · field_simp
  simpa only [he] using div_error S hS N D

noncomputable def rateValue (h : Header) (z : Dot.Totals) : ℝ :=
  200 * (1 + |value h.1 h.2.1| + |value h.1 h.2.2.1| + Dot.weightValue h.1 z)

theorem rateValue_ge (h : Header) (z : Dot.Totals) : 200 ≤ rateValue h z := by
  unfold rateValue Dot.weightValue
  linarith [abs_nonneg (value h.1 h.2.1),abs_nonneg (value h.1 h.2.2.1),
    show 0 ≤ (z.2 : ℝ) / (h.1 : ℝ) ^ 2 by positivity]

theorem rateRaw_real (h : Header) (z : Dot.Totals) (hS : 0 < h.1) :
    (rateRaw h z : ℝ) = (h.1 : ℝ) ^ 2 * rateValue h z := by
  have hs : (h.1 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  unfold rateRaw rateValue Dot.weightValue
  push_cast
  rw [mag_scaled hS,mag_scaled hS]
  field_simp

theorem rate_error (p : Prepared) (hS : 0 < p.1.1) :
    |value p.1.1 (rate p) - rateValue p.1 p.2.1| < 1 / (p.1.1 : ℝ) := by
  let S := p.1.1
  let q := rateRaw p.1 p.2.1
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have h := natDiv_error q S hS
  have hq : (q : ℝ) = (S : ℝ) ^ 2 * rateValue p.1 p.2.1 := rateRaw_real _ _ hS
  have he : value S (rate p) - rateValue p.1 p.2.1 =
      ((↑(q / S : Nat) : ℝ) - (q : ℝ) / S) / S := by
    change value S (q / S,0) - _ = _
    unfold value raw
    simp only [Nat.cast_zero,sub_zero]
    rw [hq]
    field_simp
  rw [he,abs_div,abs_of_pos hs]
  exact div_lt_div_of_pos_right h hs

noncomputable def predNumValue (p : Prepared) : ℝ :=
  value p.1.1 p.1.2.2.1 + Dot.dotValue p.1.1 p.2.1 +
    value p.1.1 p.1.2.2.2 * value p.1.1 p.2.2

noncomputable def rhsNumValue (p : Prepared) : ℝ :=
  Dot.dotValue p.1.1 p.2.1 - value p.1.1 p.1.2.2.2 * value p.1.1 p.2.2

theorem predictionNumerator_real (p : Prepared) (hS : 0 < p.1.1) :
    raw (predictionNumerator p) = (p.1.1 : ℝ) ^ 2 * predNumValue p := by
  have hs : (p.1.1 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  unfold predictionNumerator predNumValue Dot.dotValue
  rw [raw_add,raw_add,raw_scale,raw_rawMul,raw_scaled hS p.1.2.2.1,
    raw_scaled hS p.1.2.2.2,raw_scaled hS p.2.2]
  field_simp

theorem rhsNumerator_real (p : Prepared) (hS : 0 < p.1.1) :
    raw (rhsNumerator p) = (p.1.1 : ℝ) ^ 2 * rhsNumValue p := by
  have hs : (p.1.1 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  unfold rhsNumerator rhsNumValue Dot.dotValue
  rw [raw_sub,raw_rawMul,raw_scaled hS p.1.2.2.2,raw_scaled hS p.2.2]
  field_simp

theorem predictionExponent_error (p : Prepared) (hS : 0 < p.1.1) :
    |value p.1.1 (predictionExponent p) -
      (value p.1.1 p.2.2 - predNumValue p / rateValue p.1 p.2.1)| < 1 / (p.1.1 : ℝ) := by
  have h := scaled_ratio_error hS (predictionNumerator p) (rateRaw p.1 p.2.1,0)
    (predictionNumerator_real p hS) (by simpa [raw] using rateRaw_real p.1 p.2.1 hS)
  unfold predictionExponent
  rw [value_sub,show value p.1.1 p.2.2 - value p.1.1
    (div p.1.1 (predictionNumerator p) (rateRaw p.1 p.2.1,0)) -
    (value p.1.1 p.2.2 - predNumValue p / rateValue p.1 p.2.1) =
      -(value p.1.1 (div p.1.1 (predictionNumerator p) (rateRaw p.1 p.2.1,0)) -
        predNumValue p / rateValue p.1 p.2.1) by ring,abs_neg]
  exact h

theorem rhsExponent_error (p : Prepared) (hS : 0 < p.1.1) :
    |value p.1.1 (rhsExponent p) -
      (value p.1.1 p.2.2 + rhsNumValue p / rateValue p.1 p.2.1)| < 1 / (p.1.1 : ℝ) := by
  have h := scaled_ratio_error hS (rhsNumerator p) (rateRaw p.1 p.2.1,0)
    (rhsNumerator_real p hS) (by simpa [raw] using rateRaw_real p.1 p.2.1 hS)
  unfold rhsExponent
  rw [value_add,show value p.1.1 p.2.2 + value p.1.1
    (div p.1.1 (rhsNumerator p) (rateRaw p.1 p.2.1,0)) -
    (value p.1.1 p.2.2 + rhsNumValue p / rateValue p.1 p.2.1) =
      value p.1.1 (div p.1.1 (rhsNumerator p) (rateRaw p.1 p.2.1,0)) -
        rhsNumValue p / rateValue p.1 p.2.1 by ring]
  exact h

theorem correctionExponent_error (x : CorrectionInput) (hS : 0 < x.1) :
    |value x.1 (correctionExponent x) - (value x.1 (Dyadic.forward x.1 x.2.2.1) -
      value x.1 x.2.2.2.1 * (value x.1 x.2.2.2.2.2.1 - value x.1 x.2.2.2.2.1) /
        value x.1 x.2.2.2.2.2.2)| < 1 / (x.1 : ℝ) := by
  let N := rawMul x.2.2.2.1 (sub x.2.2.2.2.2.1 x.2.2.2.2.1)
  let D := scale x.1 x.2.2.2.2.2.2
  let n := value x.1 x.2.2.2.1 * (value x.1 x.2.2.2.2.2.1 - value x.1 x.2.2.2.2.1)
  let d := value x.1 x.2.2.2.2.2.2
  have hN : raw N = (x.1 : ℝ) ^ 2 * n := by
    unfold N n
    rw [raw_rawMul,raw_sub,raw_scaled hS x.2.2.2.1,raw_scaled hS x.2.2.2.2.2.1,
      raw_scaled hS x.2.2.2.2.1]
    ring
  have hD : raw D = (x.1 : ℝ) ^ 2 * d := by
    unfold D d
    rw [raw_scale,raw_scaled hS x.2.2.2.2.2.2]
    ring
  have h := scaled_ratio_error hS N D hN hD
  change |value x.1 (sub (Dyadic.forward x.1 x.2.2.1) (div x.1 N D)) -
    (value x.1 (Dyadic.forward x.1 x.2.2.1) - n / d)| < _
  rw [value_sub,show value x.1 (Dyadic.forward x.1 x.2.2.1) - value x.1 (div x.1 N D) -
    (value x.1 (Dyadic.forward x.1 x.2.2.1) - n / d) = -(value x.1 (div x.1 N D) - n / d) by ring,
    abs_neg]
  exact h

end Engine.FixedGrid.Price
