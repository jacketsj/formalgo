import Engine.FixedGridError

/-! Error propagation from approximate scalar inputs. Grid operations
first compute exactly on natural cells; their interpretation may differ
both from the exact operation on the represented values and from the
operation on the mathematical values represented with error. -/

namespace Engine.FixedGrid

/-- An error enclosure for a represented real value. This relation is
separate from the exact value of the finite representation. -/
def Approx (S : Nat) (p : Parts) (x err : ℝ) : Prop := |value S p - x| ≤ err

namespace Approx

variable {S : Nat} {p q : Parts} {x y ex ey : ℝ}

theorem error_nonneg (h : Approx S p x ex) : 0 ≤ ex :=
  (abs_nonneg _).trans h

theorem weaken (h : Approx S p x ex) {e : ℝ} (he : ex ≤ e) : Approx S p x e :=
  h.trans he

theorem add (hp : Approx S p x ex) (hq : Approx S q y ey) :
    Approx S (FixedGrid.add p q) (x + y) (ex + ey) := by
  unfold Approx
  rw [value_add, show value S p + value S q - (x + y) =
    (value S p - x) + (value S q - y) by ring]
  exact (abs_add_le _ _).trans (add_le_add hp hq)

theorem sub (hp : Approx S p x ex) (hq : Approx S q y ey) :
    Approx S (FixedGrid.sub p q) (x - y) (ex + ey) := by
  unfold Approx
  rw [value_sub, show value S p - value S q - (x - y) =
    (value S p - x) - (value S q - y) by ring]
  have h := abs_add_le (value S p - x) (-(value S q - y))
  rw [← sub_eq_add_neg, abs_neg] at h
  exact h.trans (add_le_add hp hq)

/-- Multiplicative input errors propagate with the two magnitudes and their
cross term, plus the grid operation's own one-unit quantization error. -/
theorem mul (hS : 0 < S) (hp : Approx S p x ex) (hq : Approx S q y ey) :
    Approx S (FixedGrid.mul S p q) (x * y)
      (1 / (S : ℝ) + ex * ey + |x| * ey + ex * |y|) := by
  have hx := hp.error_nonneg
  have hxy : |value S p * value S q - x * y| ≤ ex * ey + |x| * ey + ex * |y| := by
    rw [show value S p * value S q - x * y =
      (value S p - x) * (value S q - y) + x * (value S q - y) + (value S p - x) * y by ring]
    calc
      _ ≤ |(value S p - x) * (value S q - y) + x * (value S q - y)| + |(value S p - x) * y| :=
        abs_add_le _ _
      _ ≤ |(value S p - x) * (value S q - y)| + |x * (value S q - y)| + |(value S p - x) * y| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_mul]
        exact add_le_add (add_le_add (mul_le_mul hp hq (abs_nonneg _) hx)
          (mul_le_mul_of_nonneg_left hq (abs_nonneg _)))
          (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
  unfold Approx
  have h := abs_sub_le (value S (FixedGrid.mul S p q)) (value S p * value S q) (x * y)
  have h' := add_le_add (mul_error S hS p q).le hxy
  linarith

/-- A mathematical denominator margin ensures one for the represented
denominator as long as the input error is sufficiently small. -/
theorem denominator_margin (hq : Approx S q y ey) {D : ℝ}
    (hy : D ≤ |y|) (he : ey ≤ D / 2) :
    D / 2 ≤ |value S q| := by
  have h := abs_add_le (y - value S q) (value S q)
  rw [sub_add_cancel, abs_sub_comm y (value S q)] at h
  change |value S q - y| ≤ ey at hq
  linarith

private theorem quotient_perturbation (hp : Approx S p x ex) (hq : Approx S q y ey)
    {D D' : ℝ} (hD : 0 < D) (hD' : 0 < D') (hy : D ≤ |y|)
    (hy' : D' ≤ |value S q|) :
    |value S p / value S q - x / y| ≤ ex / D' + |x| * ey / (D * D') := by
  have hny : y ≠ 0 := by
    intro h
    simp [h] at hy
    linarith
  have hny' : value S q ≠ 0 := by
    intro h
    simp [h] at hy'
    linarith
  have h₁ : |value S p - x| / |value S q| ≤ ex / D' :=
    (div_le_div_of_nonneg_right hp (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left hp.error_nonneg hD' hy')
  have hmul : D * D' ≤ |y| * |value S q| := mul_le_mul hy hy' hD'.le (abs_nonneg _)
  have h₂ : |x| * |y - value S q| / (|y| * |value S q|) ≤ |x| * ey / (D * D') := by
    rw [abs_sub_comm y (value S q)]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hq.error_nonneg)
        (mul_pos hD hD') hmul)
  rw [show value S p / value S q - x / y =
    (value S p - x) / value S q + x * (y - value S q) / (y * value S q) by
      field_simp; ring]
  exact (abs_add_le _ _).trans (by simpa only [abs_div, abs_mul] using add_le_add h₁ h₂)

/-- With a nonzero denominator margin, approximate division has an
explicit bound including the input errors and one grid unit. -/
theorem div (hS : 0 < S) (hp : Approx S p x ex) (hq : Approx S q y ey)
    {D : ℝ} (hD : 0 < D) (hy : D ≤ |y|) (he : ey ≤ D / 2) :
    Approx S (FixedGrid.div S p q) (x / y)
      (1 / (S : ℝ) + ex / (D / 2) + |x| * ey / (D * (D / 2))) := by
  have h := quotient_perturbation hp hq hD (by linarith : 0 < D / 2) hy
    (denominator_margin hq hy he)
  unfold Approx
  have ht := abs_sub_le (value S (FixedGrid.div S p q)) (value S p / value S q) (x / y)
  linarith [(div_error S hS p q).le]

/-- A comparison is certified when the two error enclosures are separated.
Overlapping enclosures give no exact ordering guarantee. -/
theorem le_of_separated (hp : Approx S p x ex) (hq : Approx S q y ey)
    (h : value S p + ex ≤ value S q - ey) : x ≤ y := by
  have ha := (abs_le.mp hp).1
  have hb := (abs_le.mp hq).2
  linarith

theorem lt_of_separated (hp : Approx S p x ex) (hq : Approx S q y ey)
    (h : value S p + ex < value S q - ey) : x < y := by
  have ha := (abs_le.mp hp).1
  have hb := (abs_le.mp hq).2
  linarith

end Approx
end Engine.FixedGrid
