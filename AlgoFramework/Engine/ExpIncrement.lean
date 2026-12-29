import Engine.FiniteLaw
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Conditional exponential moment bound for two observations of one
draw. Their values may be correlated. -/

open scoped BigOperators

namespace Engine.Independent.Law

variable {Ω : Type*} [Fintype Ω]

theorem exp_increment_le_one (d : Law Ω) (X Y : Ω → ℝ)
    (hX : ∀ i, X i ∈ Set.Icc 0 1) (hY : ∀ i, Y i ∈ Set.Icc 0 1)
    (h : (∑ i, (d.mass i : ℝ) * X i) ≤ (∑ i, (d.mass i : ℝ) * Y i))
    (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    (∑ i, (d.mass i : ℝ) * Real.exp ((δ/2) * ((1-δ)*X i - Y i))) ≤ 1 := by
  have hcoef : 0 ≤ δ / 2 - δ ^ 2 / 4 := by
    nlinarith [mul_nonneg hδ₀ (sub_nonneg.mpr hδ₁)]
  have hpoint (i : Ω) :
      Real.exp ((δ / 2) * ((1 - δ) * X i - Y i)) ≤
        1 + (δ / 2 - δ ^ 2 / 4) * (X i - Y i) := by
    obtain ⟨hx₀, hx₁⟩ := hX i
    obtain ⟨hy₀, hy₁⟩ := hY i
    let a := (1 - δ) * X i
    have ha₀ : 0 ≤ a := mul_nonneg (sub_nonneg.mpr hδ₁) hx₀
    have haX : a ≤ X i := by
      dsimp [a]
      nlinarith [mul_nonneg hδ₀ hx₀]
    have ha₁ : a ≤ 1 := haX.trans hx₁
    have habs : |(δ / 2) * (a - Y i)| ≤ 1 := by
      apply abs_le.mpr
      constructor
      · have hdiff : -1 ≤ a - Y i := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ δ / 2 by positivity)
        linarith
      · have hdiff : a - Y i ≤ 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ δ / 2 by positivity)
        linarith
    have hsquare : (a - Y i) ^ 2 ≤ X i + Y i := by
      nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr ha₁),
        mul_nonneg hy₀ (sub_nonneg.mpr hy₁), mul_nonneg ha₀ hy₀]
    have hscaled : ((δ / 2) * (a - Y i)) ^ 2 ≤ δ ^ 2 / 4 * (X i + Y i) := by
      calc
        _ = (δ ^ 2 / 4) * (a - Y i) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsquare (by positivity)
    have hexp := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le habs)
    change Real.exp ((δ / 2) * (a - Y i)) ≤ _
    calc
      _ ≤ 1 + (δ / 2) * (a - Y i) + ((δ / 2) * (a - Y i)) ^ 2 := by linarith
      _ ≤ 1 + (δ / 2) * (a - Y i) + δ ^ 2 / 4 * (X i + Y i) := by linarith
      _ = _ := by dsimp [a]; ring
  have htotal : (∑ i, (d.mass i : ℝ)) = 1 := by exact_mod_cast d.total
  calc
    _ ≤ ∑ i, (d.mass i : ℝ) * (1 + (δ / 2 - δ ^ 2 / 4) * (X i - Y i)) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hpoint i) (by exact_mod_cast d.nonneg i)
    _ = 1 + (δ / 2 - δ ^ 2 / 4) *
        ((∑ i, (d.mass i : ℝ) * X i) - (∑ i, (d.mass i : ℝ) * Y i)) := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, htotal]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ 1 := by
      have hdiff : (∑ i, (d.mass i : ℝ) * X i) - (∑ i, (d.mass i : ℝ) * Y i) ≤ 0 :=
        sub_nonpos.mpr h
      linarith [mul_nonpos_of_nonneg_of_nonpos hcoef hdiff]

end Engine.Independent.Law
