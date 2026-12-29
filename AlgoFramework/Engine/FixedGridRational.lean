import Engine.FixedGridError

/-! Evaluate the rational part `(A - B/(1+h*t))/R` of a scalar
barrier equation on signed fixed-grid data. Exact integer arithmetic
forms the numerator and denominator; only the final quotient rounds.
This avoids an intermediate rounding at the open barrier. -/

namespace Engine.FixedGrid

/-- The exact unscaled numerator of the inner denominator `1 + h*t`.
Its real interpretation is multiplied by `S^2`. -/
def affineDenom (S : Nat) (h t : Parts) : Parts :=
  add (S * S, 0) (rawMul h t)

theorem raw_affineDenom (S : Nat) (h t : Parts) :
    raw (affineDenom S h t) = (S : ℝ) ^ 2 + raw h * raw t := by
  rw [affineDenom, raw_add, raw_rawMul]
  simp [raw, Nat.cast_mul, pow_two]

theorem raw_affineDenom_value {S : Nat} (hS : 0 < S) (h t : Parts) :
    raw (affineDenom S h t) = (S : ℝ) ^ 2 * (1 + value S h * value S t) := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  rw [raw_affineDenom]
  unfold value
  field_simp

/-- Exact scaled rational quotient. The word compiler only sees natural
arithmetic, signed parts normalization, and natural floor division. -/
def barrierFraction (S : Nat) (A B R h t : Parts) : Parts :=
  let d := affineDenom S h t
  div S (sub (rawMul A d) (scale (S * S) B)) (rawMul R d)

theorem barrierFraction_canonical (S : Nat) (A B R h t : Parts) :
    canonical (barrierFraction S A B R h t) := div_canonical _ _ _

/-- The quotient rounds only once, even when the encoded inner
denominator is small. Its mathematical interpretation is conditional
on positive grid size and nonzero encoded denominators. -/
theorem barrierFraction_error {S : Nat} (hS : 0 < S) (A B R h t : Parts)
    (hR : value S R ≠ 0) (hd : 1 + value S h * value S t ≠ 0) :
    |value S (barrierFraction S A B R h t) -
      (value S A - value S B / (1 + value S h * value S t)) / value S R| < 1 / (S : ℝ) := by
  let d := affineDenom S h t
  let N := sub (rawMul A d) (scale (S * S) B)
  let D := rawMul R d
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  have hraw (p : Parts) : raw p = (S : ℝ) * value S p := by unfold value; field_simp
  have hN : raw N = (S : ℝ) ^ 3 *
      (value S A * (1 + value S h * value S t) - value S B) := by
    change raw (sub (rawMul A d) (scale (S * S) B)) = _
    rw [raw_sub, raw_rawMul, raw_scale, show raw d = _ from raw_affineDenom_value hS h t,
      hraw A, hraw B, Nat.cast_mul]
    ring
  have hD : raw D = (S : ℝ) ^ 3 * (value S R * (1 + value S h * value S t)) := by
    change raw (rawMul R d) = _
    rw [raw_rawMul, show raw d = _ from raw_affineDenom_value hS h t, hraw R]
    ring
  have hratio : value S N / value S D =
      (value S A - value S B / (1 + value S h * value S t)) / value S R := by
    change (raw N / (S : ℝ)) / (raw D / (S : ℝ)) = _
    rw [hN,hD]
    field_simp
  have he := div_error S hS N D
  rw [hratio] at he
  exact he

end Engine.FixedGrid
