import Engine.Factor
import Mathlib.Tactic.Ring

/-! Compounding relative error and normalizing nonnegative rational weights. -/

namespace Engine

open scoped BigOperators

namespace Factor

/-- If the total relative-error budget is at most one half, the compounded
factor is bounded by one plus twice that budget. -/
theorem pow_one_add_le {u : ℚ} (hu : 0 ≤ u) (n : ℕ)
    (hbudget : (n : ℚ) * u ≤ 1 / 2) :
    (1 + u) ^ n ≤ 1 + 2 * (n : ℚ) * u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hbudget ⊢
    have hn : (n : ℚ) * u ≤ 1 / 2 := by
      linarith
    have hcross := mul_le_mul_of_nonneg_right hn hu
    calc
      (1 + u) ^ (n + 1) = (1 + u) ^ n * (1 + u) := pow_succ _ _
      _ ≤ (1 + 2 * (n : ℚ) * u) * (1 + u) :=
        mul_le_mul_of_nonneg_right (ih hn) (by linarith)
      _ ≤ 1 + 2 * ((n : ℚ) + 1) * u := by
        nlinarith only [hcross]

/-- A function preserving the input factor followed by an approximate operation
multiplies the accumulated factor by the operation's factor. -/
theorem propagate {r k x y z : ℚ} {f : ℚ → ℚ}
    (h : Factor r x y)
    (hf : ∀ a b, Factor r a b → Factor r (f a) (f b))
    (hround : Factor k (f y) z) :
    Factor (r * k) (f x) z :=
  (hf x y h).trans hround

/-- A sequence of factor-preserving transformations with local factor `k`
at each step accumulates a factor of `k ^ n`. Only the first `n` steps
need satisfy the hypotheses. -/
theorem recurrence {k : ℚ} {x y : ℕ → ℚ} {f : ℕ → ℚ → ℚ}
    (n : ℕ) (hstart : Factor 1 (x 0) (y 0))
    (hf : ∀ i < n, ∀ r a b, Factor r a b → Factor r (f i a) (f i b))
    (hx : ∀ i < n, x (i + 1) = f i (x i))
    (hy : ∀ i < n, Factor k (f i (y i)) (y (i + 1))) :
    Factor (k ^ n) (x n) (y n) := by
  induction n with
  | zero => simpa using hstart
  | succ n ih =>
    have hprev := ih
      (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      (fun i hi => hx i (Nat.lt_succ_of_lt hi))
      (fun i hi => hy i (Nat.lt_succ_of_lt hi))
    rw [pow_succ, hx n (Nat.lt_succ_self n)]
    exact hprev.propagate (hf n (Nat.lt_succ_self n) _) (hy n (Nat.lt_succ_self n))

/-- The finite sequence bound with a uniform per-step relative error
and an explicit total error budget. -/
theorem recurrence_budget {u : ℚ} {x y : ℕ → ℚ} {f : ℕ → ℚ → ℚ}
    (n : ℕ) (hu : 0 ≤ u) (hbudget : (n : ℚ) * u ≤ 1 / 2)
    (hstart : Factor 1 (x 0) (y 0))
    (hf : ∀ i < n, ∀ r a b, Factor r a b → Factor r (f i a) (f i b))
    (hx : ∀ i < n, x (i + 1) = f i (x i))
    (hy : ∀ i < n, Factor (1 + u) (f i (y i)) (y (i + 1))) :
    Factor (1 + 2 * (n : ℚ) * u) (x n) (y n) :=
  (recurrence n hstart hf hx hy).weaken (pow_one_add_le hu n hbudget)

/-- Adding a nonnegative increment preserves the factor, so rounding after
each addition accumulates a factor of at most `k ^ n`. -/
theorem add_recurrence {k : ℚ} {x y : ℕ → ℚ} {a : ℕ → ℚ}
    (n : ℕ) (hstart : Factor 1 (x 0) (y 0))
    (ha : ∀ i < n, 0 ≤ a i)
    (hx : ∀ i < n, x (i + 1) = x i + a i)
    (hy : ∀ i < n, Factor k (y i + a i) (y (i + 1))) :
    Factor (k ^ n) (x n) (y n) :=
  recurrence (f := fun i v => v + a i) n hstart
    (fun i hi _ _ _ h => h.add (refl h.one_le (ha i hi))) hx hy

/-- A small uniform per-step error gives an explicit factor for the resulting
nonnegative sum after `n` operations. -/
theorem add_recurrence_budget {u : ℚ} {x y : ℕ → ℚ} {a : ℕ → ℚ}
    (n : ℕ) (hu : 0 ≤ u) (hbudget : (n : ℚ) * u ≤ 1 / 2)
    (hstart : Factor 1 (x 0) (y 0))
    (ha : ∀ i < n, 0 ≤ a i)
    (hx : ∀ i < n, x (i + 1) = x i + a i)
    (hy : ∀ i < n, Factor (1 + u) (y i + a i) (y (i + 1))) :
    Factor (1 + 2 * (n : ℚ) * u) (x n) (y n) :=
  (add_recurrence n hstart ha hx hy).weaken (pow_one_add_le hu n hbudget)

/-- The share of a nonnegative weight in a finite sum changes by at most
the square of the common factor. The field convention for zero sums applies. -/
theorem div_sum {ι : Type*} {k : ℚ} {s : Finset ι} {f g : ι → ℚ}
    {i : ι} (hi : i ∈ s)
    (h : ∀ j ∈ s, Factor k (f j) (g j)) :
    Factor (k ^ 2) (f i / (∑ j ∈ s, f j)) (g i / (∑ j ∈ s, g j)) := by
  simpa only [pow_two] using (h i hi).div (sum s (h i hi).one_le h)

/-- The share of the first of two nonnegative weights. -/
theorem div_add {k a b a' b' : ℚ} (ha : Factor k a a') (hb : Factor k b b') :
    Factor (k ^ 2) (a / (a + b)) (a' / (a' + b')) := by
  simpa only [pow_two] using ha.div (ha.add hb)

theorem div_sum_le_one {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    {i : ι} (hi : i ∈ s) (hf : ∀ j ∈ s, 0 ≤ f j) :
    f i / (∑ j ∈ s, f j) ≤ 1 := by
  have hsum : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg hf
  rcases hsum.eq_or_lt with heq | hpos
  · simp [← heq]
  · exact (div_le_one₀ hpos).mpr (Finset.single_le_sum hf hi)

theorem div_add_le_one {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / (a + b) ≤ 1 := by
  rcases (add_nonneg ha hb).eq_or_lt with heq | hpos
  · simp [← heq]
  · exact (div_le_one₀ hpos).mpr (le_add_of_nonneg_right hb)

/-- A factor of `k` on the weights gives an absolute error of at most
`k ^ 2 - 1` on the normalized weight. -/
theorem abs_sub_div_sum_le {ι : Type*} {k : ℚ} {s : Finset ι} {f g : ι → ℚ}
    {i : ι} (hi : i ∈ s)
    (h : ∀ j ∈ s, Factor k (f j) (g j)) :
    |f i / (∑ j ∈ s, f j) - g i / (∑ j ∈ s, g j)| ≤ k ^ 2 - 1 :=
  (div_sum hi h).abs_sub_le (div_sum_le_one hi (fun j hj => (h j hj).nonneg))

theorem abs_sub_div_add_le {k a b a' b' : ℚ} (ha : Factor k a a') (hb : Factor k b b') :
    |a / (a + b) - a' / (a' + b')| ≤ k ^ 2 - 1 :=
  (div_add ha hb).abs_sub_le (div_add_le_one ha.nonneg hb.nonneg)

/-- If the weights have accumulated a factor of `(1+u)^n`, the normalized
weight has an additive error of at most six times the total error budget. -/
theorem abs_sub_div_sum_le_budget {ι : Type*} {u : ℚ} {s : Finset ι} {f g : ι → ℚ}
    {i : ι} (hi : i ∈ s) (n : ℕ) (hu : 0 ≤ u)
    (hbudget : (n : ℚ) * u ≤ 1 / 2)
    (h : ∀ j ∈ s, Factor ((1 + u) ^ n) (f j) (g j)) :
    |f i / (∑ j ∈ s, f j) - g i / (∑ j ∈ s, g j)| ≤ 6 * (n : ℚ) * u := by
  have hrel := pow_one_add_le hu n hbudget
  have herr := abs_sub_div_sum_le hi (fun j hj => (h j hj).weaken hrel)
  have hprod := mul_le_mul_of_nonneg_right hbudget
    (mul_nonneg (Nat.cast_nonneg n) hu)
  nlinarith only [herr, hprod]

/-- The analogous additive error bound for a share of two weights. -/
theorem abs_sub_div_add_le_budget {u a b a' b' : ℚ} (n : ℕ) (hu : 0 ≤ u)
    (hbudget : (n : ℚ) * u ≤ 1 / 2)
    (ha : Factor ((1 + u) ^ n) a a') (hb : Factor ((1 + u) ^ n) b b') :
    |a / (a + b) - a' / (a' + b')| ≤ 6 * (n : ℚ) * u := by
  have hrel := pow_one_add_le hu n hbudget
  have herr := abs_sub_div_add_le (ha.weaken hrel) (hb.weaken hrel)
  have hprod := mul_le_mul_of_nonneg_right hbudget
    (mul_nonneg (Nat.cast_nonneg n) hu)
  nlinarith only [herr, hprod]

/-- A comparison to a threshold agrees when the exact value is separated from
that threshold by the additive error, with the inclusive boundary on the
accepting side. -/
theorem threshold_iff {p q t ε : ℚ} (h : |p - q| ≤ ε)
    (hmargin : t ≤ p - ε ∨ p + ε < t) : (t ≤ p ↔ t ≤ q) := by
  have hε := (abs_nonneg (p - q)).trans h
  obtain ⟨hl, hr⟩ := abs_le.mp h
  rcases hmargin with hle | hlt
  · have hp : t ≤ p := by linarith
    have hq : t ≤ q := by linarith
    simp [hp, hq]
  · have hp : ¬t ≤ p := by linarith
    have hq : ¬t ≤ q := by linarith
    simp [hp, hq]

end Factor
end Engine
