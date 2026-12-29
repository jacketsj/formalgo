import BlockFlow.Gen.Dyadic
import BlockFlow.Gen.Bisection

/-! # Public logarithmic search schedule

Halving an interval of width at most four times the upper root
bound until its width is at most lower/(4p) gives the relative
endpoint spacing required by the clipped-cost argument.
-/
namespace BlockFlow.Applications.Scaling.Search

open Gen

noncomputable def steps (p : ℕ) (lower upper : ℝ) : ℕ :=
  scaleBits (16 * (p : ℝ) * upper / lower)

theorem width_bound {p : ℕ} {lower upper : ℝ}
    (hp : 1 ≤ p) (hl : 0 < lower) (_hu : lower ≤ upper) :
    (4 * upper - lower / 2) / (2 : ℝ) ^ steps p lower upper ≤
      lower / (4 * (p : ℝ)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have ht := le_dyadicScale (16 * (p : ℝ) * upper / lower)
  change 16 * (p : ℝ) * upper / lower ≤ (2 : ℝ) ^ steps p lower upper at ht
  rw [div_le_iff₀ hl] at ht
  have hden : 0 < (2 : ℝ) ^ steps p lower upper := by positivity
  rw [div_le_iff₀ hden,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 4 * (p : ℝ))]
  nlinarith only [ht,mul_nonneg hl.le hp'.le]

-- Sketch: Each scale input is bounded by a fixed power of R.
-- The dyadic domination allows the exponent itself as a
-- sufficient bound on the number of doublings.
theorem steps_le {p k : ℕ} {lower upper R : ℝ}
    (hR : 2 ≤ R) (hl : 0 < lower) (hu : 0 ≤ upper)
    (hp : (p : ℝ) ≤ R ^ k) (hupper : upper ≤ R ^ k)
    (hlower : 1 / R ^ k ≤ lower) :
    steps p lower upper ≤ 4 + 3 * k * scaleBits R := by
  have hB : 0 < dyadicScale R := by unfold dyadicScale; positivity
  have hR0 : 0 < R := by linarith
  have hb : R ^ k ≤ dyadicScale R ^ k :=
    pow_le_pow_left₀ hR0.le (le_dyadicScale R) k
  have hinv : 1 / lower ≤ R ^ k := by
    rw [div_le_iff₀ hl]
    have hh := (div_le_iff₀ (pow_pos hR0 k)).mp hlower
    rwa [mul_comm] at hh
  have hprod : 16 * (p : ℝ) * upper / lower ≤ 16 * (dyadicScale R ^ k)^3 := by
    rw [div_eq_mul_inv]
    have hmul := mul_le_mul (hp.trans hb) (hupper.trans hb) hu (by positivity)
    have hll : lower⁻¹ ≤ dyadicScale R ^ k := by simpa using hinv.trans hb
    have hmul' := mul_le_mul hmul hll (inv_nonneg.mpr hl.le) (by positivity)
    calc
      _ = 16 * ((p : ℝ) * upper * lower⁻¹) := by ring
      _ ≤ 16 * ((dyadicScale R ^ k) * (dyadicScale R ^ k) * (dyadicScale R ^ k)) :=
        mul_le_mul_of_nonneg_left hmul' (by norm_num)
      _ = _ := by ring
  have hpow : 16 * (dyadicScale R ^ k)^3 = (2 : ℝ) ^ (4 + 3 * k * scaleBits R) := by
    rw [← pow_mul,dyadicScale_pow,pow_add]
    rw [Nat.mul_comm k 3]
    norm_num
  unfold steps scaleBits
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  apply Nat.ceil_le.mpr
  exact hprod.trans_eq (hpow.trans (by norm_cast))

end BlockFlow.Applications.Scaling.Search
