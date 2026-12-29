import BlockFlow.Gen.DenominatorProduct

/-!
# Rational grid and magnitude certificates

Shared denominator bounds control sparse accumulations. Each step
adds its term's magnitude allowance while the denominator stays
fixed. Products combine grids and magnitudes independently.
-/

namespace BlockFlow.Gen

/-- A signed amount on a shared denominator with an absolute bound. -/
def GridBound (D M : ℕ) (a : ℚ) : Prop := Denom D a ∧ |a| ≤ M

namespace GridBound

variable {D E M N : ℕ} {a b : ℚ}

-- Sketch: Integer zero belongs to every denominator grid.
theorem zero (D M : ℕ) : GridBound D M 0 :=
  ⟨Denom.zero D, by simp⟩

-- Sketch: One belongs to every denominator with magnitude one.
theorem one (D : ℕ) : GridBound D 1 1 :=
  ⟨Denom.one D, by norm_num⟩

-- Sketch: Widen both the denominator grid and magnitude bound.
theorem mono (h : GridBound D M a) (hd : D ∣ E) (hm : M ≤ N) : GridBound E N a :=
  ⟨h.1.mono hd, h.2.trans (by exact_mod_cast hm)⟩

-- Sketch: Same-grid addition uses the triangle inequality and
-- the common denominator, so the grid does not grow.
theorem add (ha : GridBound D M a) (hb : GridBound D N b) : GridBound D (M+N) (a+b) := by
  refine ⟨ha.1.add hb.1, (abs_add_le _ _).trans ?_⟩
  rw [Nat.cast_add]
  exact add_le_add ha.2 hb.2

-- Sketch: The magnitude does not change under negation.
theorem neg (ha : GridBound D M a) : GridBound D M (-a) :=
  ⟨ha.1.neg, by simpa only [abs_neg] using ha.2⟩

-- Sketch: Subtraction is a same-grid sum with a negated operand.
theorem sub (ha : GridBound D M a) (hb : GridBound D N b) : GridBound D (M+N) (a-b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

-- Sketch: Products multiply denominator and magnitude bounds.
theorem mul (ha : GridBound D M a) (hb : GridBound E N b) :
    GridBound (D*E) (M*N) (a*b) := by
  refine ⟨ha.1.mul hb.1, ?_⟩
  rw [abs_mul, Nat.cast_mul]
  exact mul_le_mul ha.2 hb.2 (abs_nonneg _) (Nat.cast_nonneg _)

-- Sketch: The reciprocal denominator is the numerator magnitude.
-- The reciprocal magnitude is at most the original common grid.
theorem inv (ha : GridBound D M a) (hD : 0 < D) :
    GridBound (a⁻¹).den D a⁻¹ := by
  refine ⟨dvd_rfl, ?_⟩
  by_cases hz : a = 0
  · simp [hz]
  · have hn : a.num ≠ 0 := by
      intro hn
      exact hz (Rat.num_eq_zero.mp hn)
    have hn' : (1 : ℚ) ≤ |(a.num : ℚ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show (1 : ℤ) ≤ |a.num| by have hpos := abs_pos.mpr hn; omega)
    rw [← a.num_div_den, inv_div, abs_div, abs_of_nonneg (show (0 : ℚ) ≤ a.den by positivity)]
    exact (div_le_self (Nat.cast_nonneg _) hn').trans
      (by exact_mod_cast ha.1.den_le hD)

-- Sketch: The common grid and magnitude give a stored field width.
theorem width (ha : GridBound D M a) (hD : 0 < D) {k l : ℕ}
    (hd : D ≤ 2 ^ k) (hm : M ≤ 2 ^ l) : RatWidth (k+l+1) a :=
  ha.1.width hD ha.2 hd hm

end GridBound
end BlockFlow.Gen
