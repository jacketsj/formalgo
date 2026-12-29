import Engine.Grid
import Engine.FinitePairing
import Mathlib.Tactic.Positivity

/-! Nonnegative rational numbers represented by natural numerators at a
positive natural scale. Quotient rounding and comparisons use only natural
arithmetic, while enclosure statements hold in any linearly ordered field. -/

namespace Engine.Grid

/-- Round the numerator of `a / b` down at scale `k`. -/
def lowerNumerator (a b k : Nat) : Nat := (a * k) / b

/-- Round the numerator of `a / b` up at scale `k`. -/
def upperNumerator (a b k : Nat) : Nat := roundUp (a * k) b

theorem le_lowerNumerator_iff {a b k n : Nat} (hb : 0 < b) :
    n ≤ lowerNumerator a b k ↔ n * b ≤ a * k :=
  Nat.le_div_iff_mul_le hb

theorem upperNumerator_le_iff {a b k n : Nat} (hb : 0 < b) :
    upperNumerator a b k ≤ n ↔ a * k ≤ n * b :=
  roundUp_le_iff hb

theorem lowerNumerator_mul_le (a b k : Nat) :
    lowerNumerator a b k * b ≤ a * k :=
  Nat.div_mul_le_self _ _

theorem le_upperNumerator_mul (a b k : Nat) (hb : 0 < b) :
    a * k ≤ upperNumerator a b k * b :=
  le_roundUp_mul _ _ hb

theorem div_le_roundUp (a b : Nat) (hb : 0 < b) : a / b ≤ roundUp a b :=
  Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self a b).trans (le_roundUp_mul a b hb)) hb

theorem roundUp_le_div_add_one (a b : Nat) (hb : 0 < b) :
    roundUp a b ≤ a / b + 1 := by
  apply (roundUp_le_iff hb).2
  exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self _))

theorem lowerNumerator_le_upperNumerator (a b k : Nat) (hb : 0 < b) :
    lowerNumerator a b k ≤ upperNumerator a b k :=
  div_le_roundUp _ _ hb

theorem upperNumerator_le_lowerNumerator_add_one (a b k : Nat) (hb : 0 < b) :
    upperNumerator a b k ≤ lowerNumerator a b k + 1 :=
  roundUp_le_div_add_one _ _ hb

/-- Interpret a natural numerator on a rational grid. -/
def gridValue {R : Type*} [Field R] (n k : Nat) : R := (n : R) / (k : R)

theorem gridValue_add {R : Type*} [Field R] (a b k : Nat) :
    (gridValue (a + b) k : R) = gridValue a k + gridValue b k := by
  simp [gridValue, Nat.cast_add, add_div]

theorem gridValue_mul {R : Type*} [Field R] (a b k d : Nat) :
    (gridValue a k : R) * gridValue b d = gridValue (a * b) (k * d) := by
  simp [gridValue, div_mul_div_comm]

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem gridValue_nonneg (n k : Nat) : 0 ≤ (gridValue n k : R) := by
  unfold gridValue
  positivity

/-- Comparisons between two positive grids reduce to natural cross
multiplication. -/
theorem gridValue_le_iff {a b k d : Nat} (hk : 0 < k) (hd : 0 < d) :
    (gridValue a k : R) ≤ gridValue b d ↔ a * d ≤ b * k := by
  rw [gridValue, gridValue, div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hd)]
  exact_mod_cast Iff.rfl

theorem gridValue_lt_iff {a b k d : Nat} (hk : 0 < k) (hd : 0 < d) :
    (gridValue a k : R) < gridValue b d ↔ a * d < b * k := by
  rw [gridValue, gridValue, div_lt_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hd)]
  exact_mod_cast Iff.rfl

/-- On one positive grid, value order agrees with numerator order. -/
theorem gridValue_le_gridValue_iff {l u k : Nat} (hk : 0 < k) :
    (gridValue l k : R) ≤ gridValue u k ↔ l ≤ u := by
  rw [gridValue_le_iff hk hk]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h hk, Nat.mul_le_mul_right k⟩

/-- A value is bounded by both endpoints at a common grid scale. -/
def Encloses (k l u : Nat) (x : R) : Prop :=
  gridValue l k ≤ x ∧ x ≤ gridValue u k

theorem lowerNumerator_enclosure (a b k : Nat) (hb : 0 < b) (hk : 0 < k) :
    (gridValue (lowerNumerator a b k) k : R) ≤ gridValue a b :=
  (gridValue_le_iff hk hb).2 (lowerNumerator_mul_le _ _ _)

theorem upperNumerator_enclosure (a b k : Nat) (hb : 0 < b) (hk : 0 < k) :
    (gridValue a b : R) ≤ gridValue (upperNumerator a b k) k :=
  (gridValue_le_iff hb hk).2 (le_upperNumerator_mul _ _ _ hb)

theorem ratio_encloses (a b k : Nat) (hb : 0 < b) (hk : 0 < k) :
    Encloses k (lowerNumerator a b k) (upperNumerator a b k) (gridValue a b : R) :=
  ⟨lowerNumerator_enclosure _ _ _ hb hk, upperNumerator_enclosure _ _ _ hb hk⟩

/-- The rounded-down value is less than one grid unit below the ratio. -/
theorem lowerNumerator_error_lt (a b k : Nat) (hb : 0 < b) (hk : 0 < k) :
    (gridValue a b : R) < gridValue (lowerNumerator a b k) k + gridValue 1 k := by
  rw [← gridValue_add, gridValue_lt_iff hb hk]
  exact (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self (lowerNumerator a b k))

/-- The rounded-up value is less than one grid unit above the ratio. -/
theorem upperNumerator_error_lt (a b k : Nat) (hb : 0 < b) (hk : 0 < k) :
    (gridValue (upperNumerator a b k) k : R) < gridValue a b + gridValue 1 k := by
  have h := roundUp_mul_lt (a * k) b hb
  have hcast : (upperNumerator a b k : R) * b < (a : R) * k + b := by
    exact_mod_cast h
  have hb' : 0 < (b : R) := Nat.cast_pos.mpr hb
  have hk' : 0 < (k : R) := Nat.cast_pos.mpr hk
  rw [gridValue, gridValue, gridValue, Nat.cast_one, div_add_div _ _ (ne_of_gt hb') (ne_of_gt hk'),
    div_lt_div_iff₀ hk' (mul_pos hb' hk')]
  simpa [mul_assoc, mul_left_comm, mul_comm, add_mul] using
    mul_lt_mul_of_pos_right hcast hk'

theorem gridValue_gap_le {l u k : Nat} (hk : 0 < k) (h : u ≤ l + 1) :
    (gridValue u k : R) - gridValue l k ≤ gridValue 1 k := by
  apply sub_le_iff_le_add.mpr
  rw [add_comm, ← gridValue_add]
  exact (gridValue_le_gridValue_iff hk).2 h

/-- The enclosing endpoints are separated by at most one grid unit. -/
theorem ratio_gap_le (a b k : Nat) (hb : 0 < b) (hk : 0 < k) :
    (gridValue (upperNumerator a b k) k : R) -
      gridValue (lowerNumerator a b k) k ≤ gridValue 1 k :=
  gridValue_gap_le hk (upperNumerator_le_lowerNumerator_add_one _ _ _ hb)

/-- A quotient of a numerator on scale `k` can be rounded without first
forming the product of numerator and scale. -/
theorem quotient_encloses (a b k : Nat) (hb : 0 < b) (hk : 0 < k) :
    Encloses k (a / b) (roundUp a b) (gridValue a (k * b) : R) := by
  have hkb := Nat.mul_pos hk hb
  constructor
  · apply (gridValue_le_iff hk hkb).2
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_right k (Nat.div_mul_le_self a b)
  · apply (gridValue_le_iff hkb hk).2
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_right k (le_roundUp_mul a b hb)

/-- A rounded quotient has endpoint separation at most one grid unit. -/
theorem quotient_gap_le (a b k : Nat) (hb : 0 < b) (hk : 0 < k) :
    (gridValue (roundUp a b) k : R) - gridValue (a / b) k ≤ gridValue 1 k :=
  gridValue_gap_le hk (roundUp_le_div_add_one a b hb)

omit [IsStrictOrderedRing R] in
theorem Encloses.refl (n k : Nat) : Encloses k n n (gridValue n k : R) :=
  ⟨le_rfl, le_rfl⟩

theorem Encloses.nonneg {k l u : Nat} {x : R} (h : Encloses k l u x) : 0 ≤ x :=
  (gridValue_nonneg l k).trans h.1

theorem Encloses.ordered {k l u : Nat} {x : R} (hk : 0 < k)
    (h : Encloses k l u x) : l ≤ u :=
  (gridValue_le_gridValue_iff hk).1 (h.1.trans h.2)

/-- Rescaling an enclosing interval preserves its enclosure. -/
theorem Encloses.rescale {k d l u : Nat} {x : R} (hk : 0 < k) (hd : 0 < d)
    (h : Encloses k l u x) :
    Encloses d (lowerNumerator l k d) (upperNumerator u k d) x :=
  ⟨(lowerNumerator_enclosure l k d hk hd).trans h.1,
    h.2.trans (upperNumerator_enclosure u k d hk hd)⟩

/-- A product of intervals on scales `k` and `d`, rounded back to scale
`k`. -/
theorem Encloses.mul {k d l₁ u₁ l₂ u₂ : Nat} {x y : R} (hk : 0 < k) (hd : 0 < d)
    (hx : Encloses k l₁ u₁ x) (hy : Encloses d l₂ u₂ y) :
    Encloses k ((l₁ * l₂) / d) (roundUp (u₁ * u₂) d) (x * y) := by
  have hl := (quotient_encloses (R := R) (l₁ * l₂) d k hd hk).1
  have hu := (quotient_encloses (R := R) (u₁ * u₂) d k hd hk).2
  rw [← gridValue_mul] at hl hu
  exact ⟨hl.trans (mul_le_mul hx.1 hy.1 (gridValue_nonneg _ _) hx.nonneg),
    (mul_le_mul hx.2 hy.2 hy.nonneg (gridValue_nonneg _ _)).trans hu⟩

theorem Encloses.add {k l₁ u₁ l₂ u₂ : Nat} {x y : R}
    (hx : Encloses k l₁ u₁ x) (hy : Encloses k l₂ u₂ y) :
    Encloses k (l₁ + l₂) (u₁ + u₂) (x + y) := by
  constructor
  · rw [gridValue_add]
    exact add_le_add hx.1 hy.1
  · rw [gridValue_add]
    exact add_le_add hx.2 hy.2

section Pairing

open FinitePairing
variable {ι : Type*} [Fintype ι]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Interpreting a pairing of natural numerators gives the pairing of their
values at the two scales. -/
theorem gridValue_pair (w v : ι → Nat) (d k : Nat) :
    (pair (fun i => gridValue (w i) d) (fun i => gridValue (v i) k) : R) =
      gridValue (pair w v) (k * d) := by
  simp only [pair, gridValue, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv,
    Finset.sum_mul, mul_inv_rev]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

/-- Compute a finite pairing with one outward rounding of the exact
natural sum of products. Both input families may be intervals. -/
theorem Encloses.pairing {d k : Nat} {wl wu l u : ι → Nat} {w x : ι → R}
    (hd : 0 < d) (hk : 0 < k) (hw : ∀ i, Encloses d (wl i) (wu i) (w i))
    (hx : ∀ i, Encloses k (l i) (u i) (x i)) :
    Encloses k (pair wl l / d) (roundUp (pair wu u) d) (pair w x) := by
  have hl := (quotient_encloses (R := R) (pair wl l) d k hd hk).1
  have hu := (quotient_encloses (R := R) (pair wu u) d k hd hk).2
  rw [← gridValue_pair] at hl hu
  constructor
  · apply hl.trans
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul (hw i).1 (hx i).1 (gridValue_nonneg _ _) (hw i).nonneg
  · apply le_trans _ hu
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul (hw i).2 (hx i).2 (hx i).nonneg (gridValue_nonneg _ _)

/-- Outward rounding of a finite weighted sum with nonnegative weights
represented exactly at scale `d`. -/
theorem Encloses.weightedSum {d k : Nat} (w : ι → Nat) {l u : ι → Nat}
    {x : ι → R} (hd : 0 < d) (hk : 0 < k)
    (hx : ∀ i, Encloses k (l i) (u i) (x i)) :
    Encloses k (pair w l / d) (roundUp (pair w u) d)
      (pair (fun i => gridValue (w i) d) x) :=
  Encloses.pairing hd hk (fun i => Encloses.refl (w i) d) hx

end Pairing
end OrderedField
end Engine.Grid
