import Engine.AdaptiveLaw
import Engine.ExpIncrement
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite-horizon drift and gain comparison for state-dependent draws. -/

namespace Engine.Independent.Law

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

/-- Values at outcomes of zero mass do not affect the order of means. -/
theorem mean_mono_on_support {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (d : Law Ω) {f g : Ω → R}
    (h : ∀ i, 0 < d.mass i → f i ≤ g i) : d.mean f ≤ d.mean g := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : 0 < d.mass i
  · exact mul_le_mul_of_nonneg_left (h i hi) (Rat.cast_nonneg.mpr (d.nonneg i))
  · have hz : d.mass i = 0 := le_antisymm (le_of_not_gt hi) (d.nonneg i)
    simp [hz]

/-- The exponential increment bound only needs hypotheses on positive-mass outcomes. -/
theorem exp_increment_le_one_on_support (d : Law Ω) (X Y : Ω → ℝ)
    (hX : ∀ i, 0 < d.mass i → X i ∈ Set.Icc 0 1)
    (hY : ∀ i, 0 < d.mass i → Y i ∈ Set.Icc 0 1)
    (h : d.mean X ≤ d.mean Y) (δ : ℝ) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    d.mean (fun i => Real.exp ((δ / 2) * ((1 - δ) * X i - Y i))) ≤ 1 := by
  let cut (f : Ω → ℝ) (i : Ω) := if 0 < d.mass i then f i else 0
  have cut_range (f : Ω → ℝ) (hf : ∀ i, 0 < d.mass i → f i ∈ Set.Icc 0 1) (i : Ω) :
      cut f i ∈ Set.Icc 0 1 := by
    by_cases hi : 0 < d.mass i
    · simpa [cut, hi] using hf i hi
    · simp [cut, hi]
  have cut_mean (f : Ω → ℝ) : d.mean (cut f) = d.mean f := by
    apply le_antisymm <;> apply d.mean_mono_on_support <;> intro i hi <;> simp [cut, hi]
  have hc : d.mean (cut X) ≤ d.mean (cut Y) := by rwa [cut_mean, cut_mean]
  calc
    _ ≤ d.mean (fun i => Real.exp ((δ / 2) * ((1 - δ) * cut X i - cut Y i))) := by
      apply d.mean_mono_on_support
      intro i hi
      simp [cut, hi]
    _ ≤ 1 := d.exp_increment_le_one _ _ (cut_range X hX) (cut_range Y hY) hc δ hδ h1

end Engine.Independent.Law

namespace Engine.Stochastic.Adaptive

open Engine.Independent
open scoped BigOperators

variable {Ω S : Type*} [Fintype Ω]

/-- A nonnegative potential with nonpositive conditional drift bounds the probability
of failure at any finite horizon. The invariant only needs to hold on possible draws. -/
theorem failure_of_drift (p : Adaptive Ω S) (inv : S → Prop) (φ : S → ℝ)
    (stable : ∀ s, inv s → ∀ a, 0 < (p.draw s).mass a → inv (p.step s a))
    (pos : ∀ s, inv s → 0 ≤ φ s)
    (drift : ∀ s, inv s → (p.draw s).mean (fun a => φ (p.step s a)) ≤ φ s)
    (B : ℝ) (hB : 0 < B) (n : Nat) (s : S) (hs : inv s)
    (P : S → Prop) (hP : ∀ t, inv t → ¬ P t → B ≤ φ t) :
    (p.failure n P s : ℝ) ≤ φ s / B := by
  induction n generalizing s with
  | zero =>
    rw [failure_zero]
    by_cases h : P s
    · simp [h, div_nonneg (pos s hs) hB.le]
    · simp only [Law.indicator_true h, Rat.cast_one]
      exact (le_div_iff₀ hB).2 (by simpa using hP s hs h)
  | succ n ih =>
    rw [failure_succ]
    calc
      _ = (p.draw s).mean (fun a => (p.failure n P (p.step s a) : ℝ)) := by
        simp only [Law.mean, Rat.cast_id, Rat.cast_sum, Rat.cast_mul]
      _ ≤ (p.draw s).mean (fun a => φ (p.step s a) / B) :=
        (p.draw s).mean_mono_on_support (fun a ha => ih (p.step s a) (stable s hs a ha))
      _ = (p.draw s).mean (fun a => φ (p.step s a)) / B := by
        simp only [Law.mean, Finset.sum_div, mul_div_assoc]
      _ ≤ φ s / B := div_le_div_of_nonneg_right (drift s hs) hB.le

/-- The change of an observable in one step. -/
def change (p : Adaptive Ω S) (f : S → ℝ) (s : S) (i : Ω) : ℝ :=
  f (p.step s i) - f s

/-- Two potentially correlated accumulating observables are compared by their
conditional means. Bounds on increments are needed on positive-mass draws. -/
structure Comparison (p : Adaptive Ω S) (inv : S → Prop) (x y : S → ℝ) : Prop where
  stable : ∀ s, inv s → ∀ i, 0 < (p.draw s).mass i → inv (p.step s i)
  left : ∀ s, inv s → ∀ i, 0 < (p.draw s).mass i → p.change x s i ∈ Set.Icc 0 1
  right : ∀ s, inv s → ∀ i, 0 < (p.draw s).mass i → p.change y s i ∈ Set.Icc 0 1
  mean : ∀ s, inv s → (p.draw s).mean (p.change x s) ≤ (p.draw s).mean (p.change y s)

namespace Comparison

variable {p : Adaptive Ω S} {inv : S → Prop} {x y : S → ℝ}

/-- Bound the probability that the discounted left gain exceeds the right gain
plus the tolerance at the given horizon. -/
theorem tail (c : Comparison p inv x y) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (a : ℝ) (n : Nat) {s : S} (hs : inv s) :
    (p.failure n (fun z => (1 - δ) * (x z - x s) ≤ y z - y s + a) s : ℝ) ≤
      Real.exp (-(δ / 2 * a)) := by
  let g (z : S) := δ / 2 * ((1 - δ) * (x z - x s) - (y z - y s))
  let φ (z : S) := Real.exp (g z)
  have drift (z : S) (hz : inv z) :
      (p.draw z).mean (fun i => φ (p.step z i)) ≤ φ z := by
    have h := (p.draw z).exp_increment_le_one_on_support _ _ (c.left z hz) (c.right z hz)
      (c.mean z hz) δ hδ h1
    have inc (i : Ω) :
        φ (p.step z i) =
          Real.exp (δ / 2 * ((1 - δ) * p.change x z i - p.change y z i)) * φ z := by
      unfold φ
      rw [← Real.exp_add]
      congr 1
      unfold g change
      ring
    simp only [Law.mean, inc, ← mul_assoc, ← Finset.sum_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h
  have value : φ s / Real.exp (δ / 2 * a) = Real.exp (-(δ / 2 * a)) := by
    simp [φ, g, Real.exp_neg]
  rw [← value]
  refine p.failure_of_drift inv φ c.stable (fun _ _ => (Real.exp_pos _).le)
    drift _ (Real.exp_pos _) n s hs _ ?_
  intro t _ ht
  have hgain : a ≤ (1 - δ) * (x t - x s) - (y t - y s) := by
    have hbad := le_of_lt (lt_of_not_ge ht)
    linarith
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgain (div_nonneg hδ (by norm_num)))

end Comparison
end Engine.Stochastic.Adaptive
