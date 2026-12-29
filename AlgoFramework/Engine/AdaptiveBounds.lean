import Engine.StoppedDrift
import Engine.ExpIncrement
import Engine.DrawSimulation
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Tail comparison of two accumulating quantities under arbitrary
adaptive updates. Each increment belongs to the unit interval. Only
their conditional means need to be ordered. A stopped state needs no
additional proof. -/

namespace Engine.Stochastic.Process

open Engine.Independent
open scoped BigOperators

variable {Ω S : Type*} [Fintype Ω]

/-- One observable of a process, measured as a difference at a transition. -/
def change (p : Process Ω S) (f : S → ℝ) (s : S) (i : Ω) : ℝ :=
  f (p.step s i) - f s

/-- A local comparison is sufficient for concentration at every horizon,
even when the observations depend on all earlier draws. -/
structure Comparison (p : Process Ω S) (d : Law Ω) (inv : S → Prop) (x y : S → ℝ) : Prop where
  stable : ∀ s, inv s → p.stop s = false → ∀ i, inv (p.step s i)
  left : ∀ s, inv s → p.stop s = false → ∀ i, p.change x s i ∈ Set.Icc 0 1
  right : ∀ s, inv s → p.stop s = false → ∀ i, p.change y s i ∈ Set.Icc 0 1
  mean : ∀ s, inv s → p.stop s = false →
    (∑ i, (d.mass i : ℝ) * p.change x s i) ≤ ∑ i, (d.mass i : ℝ) * p.change y s i

namespace Comparison

variable {p : Process Ω S} {d : Law Ω} {inv : S → Prop} {x y : S → ℝ}

/-- Compare gains from the initial state. The convention with a weak
inequality permits a direct bound on any larger failure threshold. -/
theorem tail (c : Comparison p d inv x y) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (a : ℝ) (n : Nat) {s : S} (hs : inv s) :
    (d.probability n (fun tape =>
      let z := p.run tape s
      y z - y s + a ≤ (1 - δ) * (x z - x s)) : ℝ) ≤ Real.exp (-(δ / 2 * a)) := by
  let g (z : S) := δ / 2 * ((1 - δ) * (x z - x s) - (y z - y s))
  let φ (z : S) := Real.exp (g z)
  have drift (z : S) (hz : inv z) (live : p.stop z = false) :
      (∑ i, (d.mass i : ℝ) * φ (p.step z i)) ≤ φ z := by
    have h := d.exp_increment_le_one _ _ (c.left z hz live) (c.right z hz live)
      (c.mean z hz live) δ hδ h1
    have inc (i : Ω) :
        φ (p.step z i) =
          Real.exp (δ / 2 * ((1 - δ) * p.change x z i - p.change y z i)) * φ z := by
      unfold φ
      rw [← Real.exp_add]
      congr 1
      unfold g change
      ring
    simp only [inc, ← mul_assoc, ← Finset.sum_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h
  have value : φ s / Real.exp (δ / 2 * a) = Real.exp (-(δ / 2 * a)) := by
    simp [φ, g, Real.exp_neg]
  rw [← value]
  refine p.probability_le_of_drift d inv φ c.stable (fun _ _ => (Real.exp_pos _).le)
    drift _ (Real.exp_pos _) n s hs _ ?_
  intro tape _ h
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_sub_iff_add_le.mpr ((add_comm ..).trans_le h)) (div_nonneg hδ (by norm_num)))

theorem likely (c : Comparison p d inv x y) {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (a : ℝ) {e : ℚ} (he : Real.exp (-(δ / 2 * a)) ≤ (e : ℝ))
    (n : Nat) {s : S} (hs : inv s) :
    d.Likely n e (fun tape =>
      let z := p.run tape s
      (1 - δ) * (x z - x s) < y z - y s + a) := by
  unfold Law.Likely
  simp only [not_lt]
  exact_mod_cast (c.tail hδ h1 a n hs).trans he

end Comparison
end Engine.Stochastic.Process
