import Engine.FixedGridPriceError
import Engine.FixedGridPriceCached

/-! Sampler leaf weights on the squared grid. The cached price rate
is already an exact natural numerator. Singleton block base leaves and
column leaves use the same denominator, so selecting with one integer
cap never divides or rounds individual weights. -/

namespace Engine.FixedGrid.Price

/-- Singleton block leaf containing the base part of the block rate. -/
def blockLeaf (S : Nat) (r F0 : Parts) : Nat :=
  200 * (S * (S + magnitude (normalize r) + magnitude (normalize F0)))

/-- Column leaf, given the exact sum of absolute rounded coefficients
in numerator units on the original grid. -/
def columnLeaf (S : Nat) (v : Parts) (colTotal : Nat) : Nat :=
  200 * ((S + magnitude (normalize v)) * colTotal)

/-- Exact decoder of a squared-grid natural numerator. -/
noncomputable def leafValue (S w : Nat) : ℝ := (w : ℝ) / (S : ℝ)^2

theorem blockLeaf_value {S : Nat} (hS : 0 < S) (r F0 : Parts) :
    leafValue S (blockLeaf S r F0) = 200 * (1 + |value S r| + |value S F0|) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  unfold blockLeaf leafValue
  push_cast
  rw [magnitude_eq_abs _ (normalize_canonical _),magnitude_eq_abs _ (normalize_canonical _),
    raw_normalize,raw_normalize]
  unfold value
  simp only [abs_div,abs_of_pos hs]
  field_simp

theorem columnLeaf_value {S : Nat} (hS : 0 < S) (v : Parts) (col : Nat) :
    leafValue S (columnLeaf S v col) = 200 * (1 + |value S v|) * ((col : ℝ)/(S : ℝ)) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  unfold columnLeaf leafValue
  push_cast
  rw [magnitude_eq_abs _ (normalize_canonical _),raw_normalize]
  unfold value
  simp only [abs_div,abs_of_pos hs]
  field_simp

theorem priceLeaf_value (h : Header) (z : Dot.Totals) (hS : 0 < h.1) :
    leafValue h.1 (rateRaw h z) = rateValue h z := by
  unfold leafValue
  rw [rateRaw_real h z hS]
  have hs : (h.1 : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  field_simp

end Engine.FixedGrid.Price
