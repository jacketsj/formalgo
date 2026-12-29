import Engine.FixedGrid

/-! Quantization laws for the finite fixed-grid representation. These
theorems are about the mathematical real interpretation of exact natural
computations. They do not identify rounded division with exact real
division. -/

namespace Engine.FixedGrid

/-- The exact remainder controls the rounding of natural division. -/
theorem natDiv_remainder (n d : Nat) (hd : 0 < d) :
    (n : ℝ) / d - (↑(n / d : Nat) : ℝ) = (↑(n % d : Nat) : ℝ) / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (↑(n % d : Nat) : ℝ) + (d : ℝ) * (↑(n / d : Nat) : ℝ) = n := by
    exact_mod_cast Nat.mod_add_div n d
  field_simp
  linarith

theorem natDiv_error (n d : Nat) (hd : 0 < d) :
    |(↑(n / d : Nat) : ℝ) - (n : ℝ) / d| < 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [abs_sub_comm, natDiv_remainder n d hd, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hdR.le)]
  apply (div_lt_one hdR).mpr
  exact_mod_cast Nat.mod_lt n hd

/-- Signed truncation has an absolute error of less than one numerator
unit. For a negative numerator it rounds toward zero, just as for a
positive numerator. -/
theorem trunc_error (p : Parts) (d : Nat) (hp : canonical p) (hd : 0 < d) :
    |raw (trunc d p) - raw p / (d : ℝ)| < 1 := by
  rcases hp with hp | hp
  · simp only [raw, trunc, hp, Nat.zero_div, Nat.cast_zero, zero_sub, neg_div]
    rw [show -(↑(p.2 / d : Nat) : ℝ) - -((p.2 : ℝ) / d) =
      -((↑(p.2 / d : Nat) : ℝ) - (p.2 : ℝ) / d) by ring, abs_neg]
    exact natDiv_error p.2 d hd
  · simpa [raw, trunc, hp] using natDiv_error p.1 d hd

private theorem scale_error (u v : ℝ) (S : Nat) (hS : 0 < S) (h : |u - v| < 1) :
    |u / (S : ℝ) - v / (S : ℝ)| < 1 / (S : ℝ) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  rw [← sub_div, abs_div, abs_of_pos hs]
  exact div_lt_div_of_pos_right h hs

/-- Multiplying two represented values and rounding back to the common
grid incurs less than one grid unit of error. -/
theorem mul_error (S : Nat) (hS : 0 < S) (p q : Parts) :
    |value S (mul S p q) - value S p * value S q| < 1 / (S : ℝ) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have h := trunc_error (rawMul p q) S (normalize_canonical _) hS
  rw [raw_rawMul] at h
  have he : value S p * value S q = (raw p * raw q / (S : ℝ)) / (S : ℝ) := by
    unfold value
    ring
  rw [he]
  exact scale_error _ _ S hS h

/-- Division by a represented zero has exactly the field's totalized
zero result. This statement is independent of the grid resolution. -/
theorem raw_div_zero (S : Nat) (p q : Parts) (h : raw q = 0) : raw (div S p q) = 0 := by
  have hb : magnitude (normalize q) = 0 := by
    have he := magnitude_eq_abs (normalize q) (normalize_canonical q)
    rw [raw_normalize, h, abs_zero] at he
    exact_mod_cast he
  simp [div, trunc, raw, negate, hb]

/-- Before decoding the output grid, division approximates the scaled
real quotient to within one numerator unit. -/
theorem raw_div_error (S : Nat) (p q : Parts) :
    |raw (div S p q) - (S : ℝ) * raw p / raw q| < 1 := by
  by_cases hz : raw q = 0
  · simp [raw_div_zero S p q hz, hz]
  let a := normalize p
  let b := normalize q
  have ha : canonical a := normalize_canonical p
  have hb : canonical b := normalize_canonical q
  have hm : (magnitude b : ℝ) = |raw q| := by
    rw [magnitude_eq_abs b hb, show raw b = raw q from raw_normalize q]
  have hpos : 0 < magnitude b := by
    have hh : (0 : ℝ) < magnitude b := hm ▸ abs_pos.mpr hz
    exact_mod_cast hh
  have htr := trunc_error (scale S a) (magnitude b) (scale_canonical S a ha) hpos
  have ha' : raw a = raw p := raw_normalize p
  rw [raw_scale, ha'] at htr
  by_cases hbzero : b.2 = 0
  · have hq : (magnitude b : ℝ) = raw q := by
      rw [← show raw b = raw q from raw_normalize q]
      simp [raw, magnitude, hbzero]
    have hdiv : div S p q = trunc (magnitude b) (scale S a) := by
      change (if b.2 = 0 then _ else _) = _
      rw [if_pos hbzero]
    rw [hdiv, ← hq]
    exact htr
  · have hbpos : b.1 = 0 := hb.resolve_right hbzero
    have hq : (magnitude b : ℝ) = -raw q := by
      rw [← show raw b = raw q from raw_normalize q]
      simp [magnitude, raw, hbpos]
    have hdiv : div S p q = negate (trunc (magnitude b) (scale S a)) := by
      change (if b.2 = 0 then _ else _) = _
      rw [if_neg hbzero]
    rw [hdiv, raw_negate, ← neg_neg (raw q), ← hq, div_neg]
    rw [show -raw (trunc (magnitude b) (scale S a)) - -((S : ℝ) * raw p / magnitude b) =
      -(raw (trunc (magnitude b) (scale S a)) - (S : ℝ) * raw p / magnitude b) by ring,
      abs_neg]
    exact htr

/-- The fixed-grid quotient has an absolute error of less than one grid
unit relative to exact division of the represented inputs. -/
theorem div_error (S : Nat) (hS : 0 < S) (p q : Parts) :
    |value S (div S p q) - value S p / value S q| < 1 / (S : ℝ) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have he : value S p / value S q = ((S : ℝ) * raw p / raw q) / S := by
    unfold value
    by_cases hq : raw q = 0
    · simp [hq]
    · field_simp
  rw [he]
  exact scale_error _ _ S hS (raw_div_error S p q)

/-- Rational constant conversion to the grid also has the same uniform
error, including total division by zero. -/
theorem ofRatio_error (S : Nat) (hS : 0 < S) (p : Parts) (d : Nat) :
    |value S (ofRatio S p d) - raw p / (d : ℝ)| < 1 / (S : ℝ) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  by_cases hd : d = 0
  · subst d
    simpa [ofRatio, trunc, value, raw] using hS
  · have h := trunc_error (scale S (normalize p)) d
      (scale_canonical S _ (normalize_canonical p)) (Nat.pos_of_ne_zero hd)
    rw [raw_scale, raw_normalize] at h
    have he : raw p / (d : ℝ) = ((S : ℝ) * raw p / d) / S := by
      field_simp
    rw [he]
    exact scale_error _ _ S hS h

end Engine.FixedGrid
