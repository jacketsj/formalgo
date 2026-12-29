import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds for the logarithm of a finite sum and its change after an
update. Only positivity of the two totals is needed for the comparison
of logarithms; the updated terms may be zero. -/

namespace Engine.LogSum
open scoped BigOperators
variable {ι : Type*}

/-- A nonnegative sum dominates each of its positive terms. -/
theorem log_sum_lower (s : Finset ι) (w : ι → ℝ) (nonneg : ∀ i ∈ s, 0 ≤ w i)
    {i : ι} (hi : i ∈ s) (positive : 0 < w i) :
    Real.log (w i) ≤ Real.log (∑ j ∈ s, w j) :=
  Real.log_le_log positive (Finset.single_le_sum nonneg hi)

/-- An upper bound on every term bounds the logarithm of the total by
the logarithm of that bound plus the logarithm of the cardinality. -/
theorem log_sum_upper (s : Finset ι) (w : ι → ℝ) {M : ℝ}
    (positive : 0 < ∑ i ∈ s, w i) (hM : 0 < M) (upper : ∀ i ∈ s, w i ≤ M) :
    Real.log (∑ i ∈ s, w i) ≤ Real.log M + Real.log (s.card : ℝ) := by
  have hle : (∑ i ∈ s, w i) ≤ M * (s.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ s, M := Finset.sum_le_sum upper
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hcard : (s.card : ℝ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hle
    exact (not_lt_of_ge hle) positive
  calc
    _ ≤ Real.log (M * (s.card : ℝ)) := Real.log_le_log positive hle
    _ = _ := Real.log_mul hM.ne' hcard

theorem log_sum_exp_lower (s : Finset ι) (value : ι → ℝ) {i : ι} (hi : i ∈ s) :
    value i ≤ Real.log (∑ j ∈ s, Real.exp (value j)) := by
  calc
    value i = Real.log (Real.exp (value i)) := (Real.log_exp _).symm
    _ ≤ _ := log_sum_lower s _ (fun j _ => (Real.exp_pos (value j)).le) hi (Real.exp_pos _)

theorem log_sum_exp_upper (s : Finset ι) (value : ι → ℝ) (hs : s.Nonempty)
    {M : ℝ} (upper : ∀ i ∈ s, value i ≤ M) :
    Real.log (∑ i ∈ s, Real.exp (value i)) ≤ M + Real.log (s.card : ℝ) := by
  have hsum : 0 < ∑ i ∈ s, Real.exp (value i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  simpa only [Real.log_exp] using log_sum_upper s _ hsum (Real.exp_pos M)
    (fun i hi => Real.exp_le_exp.mpr (upper i hi))

/-- Changing any positive total is bounded by its total relative
change. Individual new terms need not be strictly positive. -/
theorem change_le (s : Finset ι) (old new : ι → ℝ)
    (hOld : 0 < ∑ i ∈ s, old i) (hNew : 0 < ∑ i ∈ s, new i) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, old i) ≤
      (∑ i ∈ s, (new i - old i)) / (∑ i ∈ s, old i) := by
  calc
    _ = Real.log ((∑ i ∈ s, new i) / (∑ i ∈ s, old i)) :=
      (Real.log_div hNew.ne' hOld.ne').symm
    _ ≤ (∑ i ∈ s, new i) / (∑ i ∈ s, old i) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hNew hOld)
    _ = _ := by rw [Finset.sum_sub_distrib, sub_div, div_self hOld.ne']

/-- A per-coordinate relative-change envelope bounds the logarithmic
change by its old-weighted average. The envelope may include negative
changes and may overestimate clipped new weights. -/
theorem update_le (s : Finset ι) (old new relative : ι → ℝ)
    (hOld : 0 < ∑ i ∈ s, old i) (hNew : 0 < ∑ i ∈ s, new i)
    (bound : ∀ i ∈ s, new i ≤ old i * (1 + relative i)) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, old i) ≤
      (∑ i ∈ s, old i * relative i) / (∑ i ∈ s, old i) := by
  apply (change_le s old new hOld hNew).trans
  apply div_le_div_of_nonneg_right _ hOld.le
  apply Finset.sum_le_sum
  intro i hi
  have h := bound i hi
  rw [mul_add, mul_one] at h
  linarith

theorem mul_change_le (s : Finset ι) (old ratio : ι → ℝ)
    (hOld : 0 < ∑ i ∈ s, old i) (hNew : 0 < ∑ i ∈ s, old i * ratio i) :
    Real.log (∑ i ∈ s, old i * ratio i) - Real.log (∑ i ∈ s, old i) ≤
      (∑ i ∈ s, old i * (ratio i - 1)) / (∑ i ∈ s, old i) :=
  update_le s old (fun i => old i * ratio i) (fun i => ratio i - 1) hOld hNew
    (fun i _ => by ring_nf; rfl)

/-- If each original weight is positive, write the change bound as a
sum of normalized old weights times actual per-term relative changes. -/
theorem relative_change_le (s : Finset ι) (old new : ι → ℝ)
    (positive : ∀ i ∈ s, 0 < old i)
    (hOld : 0 < ∑ i ∈ s, old i) (hNew : 0 < ∑ i ∈ s, new i) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, old i) ≤
      ∑ i ∈ s, (old i / (∑ j ∈ s, old j)) * (new i / old i - 1) := by
  have hb := update_le s old new (fun i => new i / old i - 1) hOld hNew
    (by
      intro i hi
      rw [show 1 + (new i / old i - 1) = new i / old i by ring, mul_comm,
        div_mul_cancel₀ _ (positive i hi).ne'])
  refine hb.trans_eq ?_
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- A small nonnegative exponential increment has an affine upper
bound with slope controlled by its maximum permitted size. -/
theorem exp_le_one_add_small {t ε : ℝ} (ht : 0 ≤ t) (hle : t ≤ ε) (hε : ε ≤ 1) :
    Real.exp t ≤ 1 + (1 + ε) * t := by
  have habs : |t| ≤ 1 := by rw [abs_of_nonneg ht]; exact hle.trans hε
  have herr := (le_abs_self (Real.exp t - 1 - t)).trans (Real.abs_exp_sub_one_sub_id_le habs)
  have hs : t ^ 2 ≤ ε * t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hle)]
  nlinarith

/-- The corresponding bound for a small nonpositive exponential
increment; its right side can be strictly below one. -/
theorem exp_neg_le_one_sub_small {t ε : ℝ} (ht : 0 ≤ t) (hle : t ≤ ε) (hε : ε ≤ 1) :
    Real.exp (-t) ≤ 1 - (1 - ε) * t := by
  have habs : |(-t)| ≤ 1 := by rw [abs_neg, abs_of_nonneg ht]; exact hle.trans hε
  have herr := (le_abs_self (Real.exp (-t) - 1 - (-t))).trans
    (Real.abs_exp_sub_one_sub_id_le habs)
  have hs : t ^ 2 ≤ ε * t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hle)]
  nlinarith

/-- Positive exponential increments bounded by ε increase the log-sum
by at most the corresponding affine weighted charge. -/
theorem log_sum_exp_increment_le (s : Finset ι) (w t : ι → ℝ) (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) {ε : ℝ} (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ ε)
    (hε : ε ≤ 1) :
    Real.log (∑ i ∈ s, w i * Real.exp (t i)) - Real.log (∑ i ∈ s, w i) ≤
      (1 + ε) * ((∑ i ∈ s, w i * t i) / (∑ i ∈ s, w i)) := by
  have hOld := Finset.sum_pos hw hs
  have hNew : 0 < ∑ i ∈ s, w i * Real.exp (t i) :=
    Finset.sum_pos (fun i hi => mul_pos (hw i hi) (Real.exp_pos _)) hs
  have hb := update_le s w (fun i => w i * Real.exp (t i)) (fun i => (1 + ε) * t i)
    hOld hNew (fun i hi => mul_le_mul_of_nonneg_left
      (exp_le_one_add_small (ht i hi).1 (ht i hi).2 hε) (hw i hi).le)
  refine hb.trans_eq ?_
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Negative exponential increments decrease the log-sum by at least
the corresponding affine weighted charge. -/
theorem log_sum_exp_decrement_le (s : Finset ι) (w t : ι → ℝ) (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) {ε : ℝ} (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ ε)
    (hε : ε ≤ 1) :
    Real.log (∑ i ∈ s, w i * Real.exp (-t i)) - Real.log (∑ i ∈ s, w i) ≤
      -(1 - ε) * ((∑ i ∈ s, w i * t i) / (∑ i ∈ s, w i)) := by
  have hOld := Finset.sum_pos hw hs
  have hNew : 0 < ∑ i ∈ s, w i * Real.exp (-t i) :=
    Finset.sum_pos (fun i hi => mul_pos (hw i hi) (Real.exp_pos _)) hs
  have hb := update_le s w (fun i => w i * Real.exp (-t i)) (fun i => -(1 - ε) * t i)
    hOld hNew (by
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi).le
      simpa only [neg_mul, sub_eq_add_neg] using exp_neg_le_one_sub_small (ht i hi).1
        (ht i hi).2 hε)
  refine hb.trans_eq ?_
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end Engine.LogSum
