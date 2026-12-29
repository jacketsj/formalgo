import Mathlib

/-!
# The barrier ratio `j(t) = t + 1/t - 2` (paper §2)

The paper measures the relative closeness of a current point `X` to the center
`X*` coordinatewise through `j(X_i / X*_i)`, weighted by the multiplicities
`k_i`.  The total `Σ k_i j(X_i / X*_i)` is the "flow" part of the progress
measure `J` (paper §2).  This module provides:

* the scalar facts about `j` (`j ≥ 0`, `j = 0 ↔ t = 1`, invariance under `t ↦ 1/t`,
  the algebraic form `j(t) = (t-1)²/t`), and
* the key inequality `|1 - t| ≤ j(t) + √(j t)` (used in the proofs of Lemma 3.1
  and Lemma 3.3), and
* its consequences: relative coordinate bounds of the form
  `Σ k_i |1 - X_i/X*_i| ≤ Γ + √((Σ k_i) Γ)` from the hypothesis
  `Σ k_i j(X_i/X*_i) ≤ Γ`, together with the Cauchy–Schwarz forms these use.

Everything is real-valued and generic: `k_i` are arbitrary nonnegative weights
(the paper's multiplicities), and the coordinates `X, X*` are positive reals.
-/

namespace BlockFlow.Gen.Barrier

open scoped BigOperators

/-- The barrier ratio `j(t) = t + 1/t - 2` of paper §2.  Only meaningful for
`t > 0`; the theorems below carry that hypothesis. -/
noncomputable def j (t : ℝ) : ℝ := t + t⁻¹ - 2

/-- The algebraic form `j(t) = (t - 1)² / t`, the identity behind every bound. -/
theorem j_eq_sq_div {t : ℝ} (ht : t ≠ 0) : j t = (t - 1) ^ 2 / t := by
  unfold j
  field_simp [ht]
  ring

/-- `j` is nonnegative on the positive reals (paper §2: "Every term is nonnegative"). -/
-- Sketch: rw [j_eq_sq_div ht.ne']; positivity.
theorem j_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ j t := by
  rw [j_eq_sq_div (ne_of_gt ht)]
  exact div_nonneg (sq_nonneg (t - 1)) (le_of_lt ht)

/-- On the positive reals, `j` vanishes exactly at `t = 1`. -/
-- Sketch: rw [j_eq_sq_div ht.ne', div_eq_zero_iff]; (t-1)^2 = 0 ↔ t = 1 (`pow_eq_zero_iff`, sub_eq_zero); t ≠ 0.
theorem j_eq_zero_iff {t : ℝ} (ht : 0 < t) : j t = 0 ↔ t = 1 := by
  rw [j_eq_sq_div (ne_of_gt ht)]
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
    · exact (ne_of_gt ht h).elim
  · intro ht1
    left
    rw [ht1]
    norm_num

/-- `j` is invariant under the reciprocal `t ↦ 1/t`. -/
-- Sketch: unfold j; rw [inv_inv]; ring.
theorem j_inv {t : ℝ} (ht : t ≠ 0) : j t⁻¹ = j t := by
  unfold j
  field_simp [ht]
  ring

/-- `√(j t) = |1 - t| / √t` for `t > 0`. -/
-- Sketch: j t = (t-1)^2/t; `Real.sqrt_div'`/`Real.sqrt_div (sq_nonneg _)`, `Real.sqrt_sq_eq_abs`, |t-1| = |1-t| (`abs_sub_comm`).
theorem sqrt_j_eq_abs_div_sqrt {t : ℝ} (ht : 0 < t) :
    Real.sqrt (j t) = |1 - t| / Real.sqrt t := by
  rw [j_eq_sq_div (ne_of_gt ht)]
  rw [Real.sqrt_div (sq_nonneg (t - 1)) t]
  rw [Real.sqrt_sq_eq_abs]
  rw [abs_sub_comm]

/-- A ratio is controlled by its `j` value: `t ≤ j(t) + 2` for `t > 0`. -/
-- Sketch: j t + 2 = t + t⁻¹ ≥ t since t⁻¹ > 0.
theorem self_le_j_add_two {t : ℝ} (ht : 0 < t) : t ≤ j t + 2 := by
  unfold j
  nlinarith [inv_pos.mpr ht]

/-- The paper's key scalar inequality `|1 - t| ≤ j(t) + √(j t)` (used in the
proofs of Lemma 3.1 and Lemma 3.3). -/
-- Sketch: Let a = |1-t|. j t = a^2/t, √(j t) = a/√t. Case t ≥ 1: √t ≤ t... simpler: if t ≤ 1 then √t ≤ 1 so a/√t ≥ a. If t ≥ 1 then a = t - 1 and j t = (t-1)^2/t ≥ ... need a ≤ a^2/t + a/√t: divide by a>0: 1 ≤ a/t + 1/√t; with s = √t ≥ 1: (s^2-1)/s^2 + 1/s ≥ 1 ⇔ s^2 - 1 + s ≥ s^2 ⇔ s ≥ 1. Use nlinarith with s = √t, `Real.sq_sqrt`.
theorem abs_one_sub_le_j_add_sqrt_j {t : ℝ} (ht : 0 < t) :
    |1 - t| ≤ j t + Real.sqrt (j t) := by
  set u := Real.sqrt t with hu_def
  have hu : 0 < u := Real.sqrt_pos.mpr ht
  have hu2 : u ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  have habs : |1 - t| = |1 - u ^ 2| := by rw [hu2]
  have hsqrt : Real.sqrt (j t) = |1 - u ^ 2| / u := by
    rw [sqrt_j_eq_abs_div_sqrt ht, habs, hu_def]
  have hj : j t = |1 - u ^ 2| ^ 2 / u ^ 2 := by
    rw [j_eq_sq_div (ne_of_gt ht), ← hu2]
    rw [show |1 - u ^ 2| ^ 2 = (1 - u ^ 2) ^ 2 by rw [sq_abs]]
    ring
  have hkey : u ^ 2 ≤ |1 - u ^ 2| + u := by
    rcases le_total 1 (u ^ 2) with h1 | h1
    · have hu1 : 1 ≤ u := by nlinarith
      have hnonpos : 1 - u ^ 2 ≤ 0 := by linarith
      rw [abs_of_nonpos hnonpos]
      linarith
    · have hu1 : u ≤ 1 := by nlinarith
      have hnonneg : 0 ≤ 1 - u ^ 2 := by linarith
      rw [abs_of_nonneg hnonneg]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - u) (by linarith : 0 ≤ 2 * u + 1), hu]
  have ha : 0 ≤ |1 - u ^ 2| := abs_nonneg _
  have hprod : |1 - u ^ 2| * u ^ 2 ≤ |1 - u ^ 2| * (|1 - u ^ 2| + u) :=
    mul_le_mul_of_nonneg_left hkey ha
  have hu2pos : 0 < u ^ 2 := by positivity
  rw [hsqrt, habs, hj]
  field_simp
  nlinarith [hprod]

/-- Weighted Cauchy–Schwarz form used in Lemma 3.3:
`Σ k_i √(u_i) ≤ √(Σ k_i) · √(Σ k_i u_i)` for nonnegative weights `k` and
nonnegative `u`. -/
-- Sketch: Cauchy–Schwarz on vectors √k_i and √k_i·√u_i: `Real.sum_mul_le_sqrt_mul_sqrt` (Mathlib, Analysis/Real/Sqrt) with f i = √(k i), g i = √(k i) * √(u i); simplify squares with `Real.sq_sqrt`, `Real.sqrt_mul_self`.
theorem sum_mul_sqrt_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] {k u : ι → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hu : ∀ i, 0 ≤ u i) :
    ∑ i, k i * Real.sqrt (u i) ≤ Real.sqrt (∑ i, k i) * Real.sqrt (∑ i, k i * u i) := by
  have h := Real.sum_sqrt_mul_sqrt_le (s := Finset.univ) (f := k) (g := fun i => k i * u i)
    hk (fun i => mul_nonneg (hk i) (hu i))
  have hpoint : ∀ i, k i * Real.sqrt (u i) = Real.sqrt (k i) * Real.sqrt (k i * u i) := by
    intro i
    rw [Real.sqrt_mul (hk i) (u i)]
    rw [← mul_assoc (Real.sqrt (k i)) (Real.sqrt (k i)) (Real.sqrt (u i))]
    rw [Real.mul_self_sqrt (hk i)]
  calc
    ∑ i, k i * Real.sqrt (u i) = ∑ i, Real.sqrt (k i) * Real.sqrt (k i * u i) := by
      exact Finset.sum_congr rfl (fun i _ => hpoint i)
    _ ≤ Real.sqrt (∑ i, k i) * Real.sqrt (∑ i, k i * u i) := h

/-- Relative coordinate bound (forward direction).  From
`Σ k_i j(X_i / X*_i) ≤ Γ` we get `Σ k_i (X_i / X*_i) ≤ Γ + 2 Σ k_i`; see paper §2
("the terms j give ... polynomial upper bounds"). -/
-- Sketch: Termwise self_le_j_add_two times k i ≥ 0, sum: Σ k t ≤ Σ k j + 2Σ k ≤ Γ + 2Σk.
theorem sum_mul_ratio_le {ι : Type*} [Fintype ι] {k X Xs : ι → ℝ} {Γ : ℝ}
    (hk : ∀ i, 0 ≤ k i) (hX : ∀ i, 0 < X i) (hXs : ∀ i, 0 < Xs i)
    (hJ : ∑ i, k i * j (X i / Xs i) ≤ Γ) :
    ∑ i, k i * (X i / Xs i) ≤ Γ + 2 * ∑ i, k i := by
  calc
    ∑ i, k i * (X i / Xs i)
        ≤ ∑ i, k i * (j (X i / Xs i) + 2) := by
          exact Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (self_le_j_add_two (div_pos (hX i) (hXs i))) (hk i)
    _ = ∑ i, (k i * j (X i / Xs i) + k i * 2) := by
          exact Finset.sum_congr rfl (by intro i _; ring)
    _ = ∑ i, k i * j (X i / Xs i) + ∑ i, k i * 2 := by
          exact Finset.sum_add_distrib
    _ = ∑ i, k i * j (X i / Xs i) + 2 * ∑ i, k i := by
          rw [← Finset.sum_mul]
          ring
    _ ≤ Γ + 2 * ∑ i, k i := add_le_add hJ le_rfl

/-- Relative coordinate bound (forward direction).  From
`Σ k_i j(X_i / X*_i) ≤ Γ` we get `Σ k_i |1 - X_i / X*_i| ≤ Γ + √((Σ k_i) Γ)`,
the estimate used when summing `k_i |1 - X*_i / X_i|` in Lemma 3.3 (with the
ratio inverted; see `sum_mul_abs_one_sub_inv_le`). -/
-- Sketch: Termwise abs_one_sub_le_j_add_sqrt_j: Σ k|1-t| ≤ Σ k j + Σ k √j ≤ Γ + √(Σk)√(Σ k j) (sum_mul_sqrt_le_sqrt_mul_sqrt with u = j ≥ 0) ≤ Γ + √(Σk)√Γ = Γ + √((Σk)Γ) (`Real.sqrt_le_sqrt`, `Real.sqrt_mul`).
theorem sum_mul_abs_one_sub_le {ι : Type*} [Fintype ι] {k X Xs : ι → ℝ} {Γ : ℝ}
    (hk : ∀ i, 0 ≤ k i) (hX : ∀ i, 0 < X i) (hXs : ∀ i, 0 < Xs i)
    (hJ : ∑ i, k i * j (X i / Xs i) ≤ Γ) :
    ∑ i, k i * |1 - X i / Xs i| ≤ Γ + Real.sqrt ((∑ i, k i) * Γ) := by
  have hpoint : ∀ i, |1 - X i / Xs i| ≤ j (X i / Xs i) + Real.sqrt (j (X i / Xs i)) :=
    fun i => abs_one_sub_le_j_add_sqrt_j (div_pos (hX i) (hXs i))
  have hsq : ∑ i, k i * Real.sqrt (j (X i / Xs i)) ≤ Real.sqrt ((∑ i, k i) * Γ) := by
    calc
      ∑ i, k i * Real.sqrt (j (X i / Xs i))
          ≤ Real.sqrt (∑ i, k i) * Real.sqrt (∑ i, k i * j (X i / Xs i)) :=
            sum_mul_sqrt_le_sqrt_mul_sqrt hk (fun i => j_nonneg (div_pos (hX i) (hXs i)))
      _ = Real.sqrt ((∑ i, k i) * (∑ i, k i * j (X i / Xs i))) := by
            rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => hk i) (∑ i, k i * j (X i / Xs i))]
      _ ≤ Real.sqrt ((∑ i, k i) * Γ) := by
            apply Real.sqrt_le_sqrt
            exact mul_le_mul_of_nonneg_left hJ (Finset.sum_nonneg fun i _ => hk i)
  calc
    ∑ i, k i * |1 - X i / Xs i|
        ≤ ∑ i, k i * (j (X i / Xs i) + Real.sqrt (j (X i / Xs i))) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hk i)
    _ = ∑ i, (k i * j (X i / Xs i) + k i * Real.sqrt (j (X i / Xs i))) := by
          exact Finset.sum_congr rfl (by intro i _; ring)
    _ = ∑ i, k i * j (X i / Xs i) + ∑ i, k i * Real.sqrt (j (X i / Xs i)) := by
          exact Finset.sum_add_distrib
    _ ≤ Γ + Real.sqrt ((∑ i, k i) * Γ) := add_le_add hJ hsq

/-- Relative coordinate bound (inverse direction).  From
`Σ k_i j(X_i / X*_i) ≤ Γ` we get `Σ k_i |1 - X*_i / X_i| ≤ Γ + √((Σ k_i) Γ)`;
this is exactly the first estimate of Lemma 3.3, since
`|1 - X*_i / X_i| = |X_i - X*_i| / X_i`. -/
-- Sketch: Apply sum_mul_abs_one_sub_le to the ratios Xs/X: j(Xs i/X i) = j((X i/Xs i)⁻¹) = j(X i/Xs i) by j_inv and `inv_div`; i.e. call it with X and Xs swapped after rewriting the hypothesis.
theorem sum_mul_abs_one_sub_inv_le {ι : Type*} [Fintype ι] {k X Xs : ι → ℝ} {Γ : ℝ}
    (hk : ∀ i, 0 ≤ k i) (hX : ∀ i, 0 < X i) (hXs : ∀ i, 0 < Xs i)
    (hJ : ∑ i, k i * j (X i / Xs i) ≤ Γ) :
    ∑ i, k i * |1 - Xs i / X i| ≤ Γ + Real.sqrt ((∑ i, k i) * Γ) := by
  have hJ' : ∑ i, k i * j (Xs i / X i) ≤ Γ := by
    have hpoint : ∀ i, k i * j (Xs i / X i) = k i * j (X i / Xs i) := by
      intro i
      rw [← inv_div, j_inv (ne_of_gt (div_pos (hX i) (hXs i)))]
    rw [Finset.sum_congr rfl (fun i _ => hpoint i)]
    exact hJ
  exact sum_mul_abs_one_sub_le hk hXs hX hJ'

end BlockFlow.Gen.Barrier
