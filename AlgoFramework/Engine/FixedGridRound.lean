import Engine.FixedGridError

/-! Mathematical boundary encodings for fixed-grid data. Signed static
coefficients truncate toward zero, preserving sparsity and all absolute
column-sum upper bounds. An outward-rounded nonnegative normalization
cap uses a ceiling. The definitions are representation choices for real
inputs; actual rational encoders can implement the same laws. -/

namespace Engine.FixedGrid

noncomputable def truncateReal (S : Nat) (x : ℝ) : Parts :=
  if 0 ≤ x then (⌊(S : ℝ)*|x|⌋₊,0) else (0,⌊(S : ℝ)*|x|⌋₊)

theorem truncateReal_canonical (S : Nat) (x : ℝ) : canonical (truncateReal S x) := by
  unfold truncateReal canonical
  split <;> simp

theorem truncateReal_magnitude (S : Nat) (x : ℝ) :
    magnitude (truncateReal S x) = ⌊(S : ℝ)*|x|⌋₊ := by
  unfold truncateReal magnitude
  split <;> simp

theorem truncateReal_abs (S : Nat) (x : ℝ) :
    |value S (truncateReal S x)| = (⌊(S : ℝ)*|x|⌋₊ : Nat) / (S : ℝ) := by
  unfold value
  rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ S from Nat.cast_nonneg _),← magnitude_eq_abs _ (truncateReal_canonical S x),
    truncateReal_magnitude]

/-- The magnitude shrinks, and the signed error is less than one grid
unit. This also covers exact zero and a sign-changing neighbourhood. -/
theorem truncateReal_bound {S : Nat} (hS : 0 < S) (x : ℝ) :
    |value S (truncateReal S x)| ≤ |x| ∧ |value S (truncateReal S x)-x| < 1/(S : ℝ) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hfloor : (⌊(S : ℝ)*|x|⌋₊ : ℝ) ≤ (S : ℝ)*|x| := Nat.floor_le (by positivity)
  have hlt := Nat.lt_floor_add_one ((S : ℝ)*|x|)
  have hle : (⌊(S : ℝ)*|x|⌋₊ : ℝ)/(S : ℝ) ≤ |x| := (div_le_iff₀ hs).2 (by linarith)
  have herr : |x| - (⌊(S : ℝ)*|x|⌋₊ : ℝ)/(S : ℝ) < 1/(S : ℝ) := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hs]
    linarith
  refine ⟨by rw [truncateReal_abs]; exact hle,?_⟩
  unfold truncateReal value raw
  by_cases hx : 0 ≤ x
  · rw [if_pos hx]
    simp only [Nat.cast_zero,sub_zero]
    rw [abs_of_nonneg hx] at hle herr ⊢
    rw [abs_of_nonpos (sub_nonpos.mpr hle),neg_sub]
    exact herr
  · rw [if_neg hx]
    simp only [Nat.cast_zero,zero_sub,neg_div]
    rw [abs_of_neg (lt_of_not_ge hx)] at hle herr ⊢
    rw [abs_of_nonneg (by linarith : 0 ≤ -((⌊(S : ℝ)*(-x)⌋₊ : ℝ)/(S : ℝ))-x)]
    linarith

/-- Integer numerator for a nonnegative cap, rounded outwards. -/
noncomputable def ceilReal (S : Nat) (x : ℝ) : Nat := ⌈(S : ℝ)*x⌉₊

theorem ceilReal_bound {S : Nat} (hS : 0 < S) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (ceilReal S x : ℝ)/(S : ℝ) ∧ (ceilReal S x : ℝ)/(S : ℝ)-x < 1/(S : ℝ) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hceil := Nat.le_ceil ((S : ℝ)*x)
  have hlt := Nat.ceil_lt_add_one (show 0 ≤ (S : ℝ)*x by positivity)
  unfold ceilReal
  refine ⟨(le_div_iff₀ hs).2 (by linarith),?_⟩
  rw [sub_lt_iff_lt_add]
  -- Multiplication by the positive denominator cancels the outward unit.
  apply (div_lt_iff₀ hs).2
  calc
    _ < (S : ℝ)*x+1 := hlt
    _ = _ := by field_simp; ring

end Engine.FixedGrid
