import Engine.FixedGridRound
import Engine.FixedGridDyadic
import Engine.NatFractionPlan

/-! Exact finite encoding of a signed rational onto the fixed grid.
Cancellation precedes scaling, so the quotient only traverses the
magnitude of the signed value. Mathematical equality includes noncanonical
signed input and the totalized zero divisor. -/

namespace Engine.FixedGrid
open Engine.Library

abbrev RatioInput := Nat × Parts × Nat

def ratioDividend (x : RatioInput) : Nat := x.1 * magnitude (normalize x.2.1)

theorem ofRatio_eq_signed (S : Nat) (p : Parts) (d : Nat) :
    ofRatio S p d = Dyadic.signed p ((S * magnitude (normalize p)) / d) := by
  by_cases h : p.2 ≤ p.1
  · simp [ofRatio, trunc, scale, normalize, magnitude, Dyadic.signed, h,
      Nat.sub_eq_zero_of_le h]
  · have h' : p.1 ≤ p.2 := by omega
    simp [ofRatio, trunc, scale, normalize, magnitude, Dyadic.signed, h,
      Nat.sub_eq_zero_of_le h']

/-- The integer ratio conversion implements the mathematical
toward-zero encoding, even when the input grid or divisor is zero. -/
theorem ofRatio_eq_truncateReal (S : Nat) (p : Parts) (d : Nat) :
    ofRatio S p d = truncateReal S (raw p / (d : ℝ)) := by
  by_cases hd : d = 0
  · simp [hd, ofRatio, truncateReal, trunc]
  have hdR : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero hd)
  have hm : (magnitude (normalize p) : ℝ) = |raw p| := by
    rw [magnitude_eq_abs _ (normalize_canonical p), raw_normalize]
  have hq : (S * magnitude (normalize p)) / d =
      ⌊(S : ℝ) * |raw p / (d : ℝ)|⌋₊ := by
    rw [abs_div, abs_of_pos hdR, ← hm]
    exact NatFraction.scaleFloor_model S (magnitude (normalize p), d)
  rw [ofRatio_eq_signed, hq]
  unfold truncateReal Dyadic.signed
  have hsign : p.2 ≤ p.1 ↔ 0 ≤ raw p / (d : ℝ) := by
    rw [le_div_iff₀ hdR, zero_mul, raw, sub_nonneg]
    exact_mod_cast Iff.rfl
  exact if_congr hsign rfl rfl

theorem scaleCeil_eq_ceilReal (S : Nat) (p : NatFraction.Parts) :
    NatFraction.scaleCeil S p = ceilReal S (NatFraction.model p) :=
  NatFraction.scaleCeil_model S p

/-- A single quotient traversal, retaining only the signed input for the
final sign selection. The quotient itself uses bounded doubling and
subtraction, with no primitive division action. -/
def ofRatioPlan : Algorithm (fun x : RatioInput => ofRatio x.1 x.2.1 x.2.2) :=
  (((quotient.first Parts).prepare (fun x => ((ratioDividend x, x.2.2), x.2.1))).map
    (fun z => Dyadic.signed z.2 z.1)).congr
    (fun x => (ofRatio_eq_signed x.1 x.2.1 x.2.2).symm)

def ofRatioWork (x : RatioInput) : Nat := 4 * (ratioDividend x).log2 + 8

theorem ofRatioPlan_cost (x : RatioInput) : ofRatioPlan.cost x ≤ ofRatioWork x := by
  have h := quotient_cost_le (ratioDividend x) x.2.2
  change 1 + quotient.cost (ratioDividend x, x.2.2) + 1 ≤ _
  unfold ofRatioWork
  omega

/-- A separate width for the scale and the original signed numerator
bounds every normalized and scaled magnitude used by the conversion. -/
theorem ratioDividend_le_bits {x : RatioInput} {s n : Nat}
    (hs : x.1 ≤ 2 ^ s) (hn : magnitude x.2.1 ≤ 2 ^ n) :
    ratioDividend x ≤ 2 ^ (s + n) := by
  rw [ratioDividend, Nat.pow_add]
  exact Nat.mul_le_mul hs ((normalize_magnitude _).trans hn)

theorem ofRatio_work_le_bits {x : RatioInput} {s n : Nat}
    (hs : x.1 ≤ 2 ^ s) (hn : magnitude x.2.1 ≤ 2 ^ n) :
    ofRatioWork x ≤ 4 * (s + n) + 8 := by
  have h := Nat.log_mono_right (b := 2) (ratioDividend_le_bits hs hn)
  rw [← Nat.log2_eq_log_two, ← Nat.log2_eq_log_two, Nat.log2_two_pow] at h
  unfold ofRatioWork
  omega

theorem ofRatio_magnitude_le_bits {x : RatioInput} {s n : Nat}
    (hs : x.1 ≤ 2 ^ s) (hn : magnitude x.2.1 ≤ 2 ^ n) :
    magnitude (ofRatio x.1 x.2.1 x.2.2) ≤ 2 ^ (s + n) := by
  apply (trunc_magnitude _ _).trans
  rw [scale_magnitude]
  exact ratioDividend_le_bits hs hn

end Engine.FixedGrid
