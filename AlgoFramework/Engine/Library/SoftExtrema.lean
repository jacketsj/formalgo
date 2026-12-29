import Engine.Library.LogSum
import Engine.Library.Weights

/-! Smooth extrema on finite supports and bounds for their changes. -/

namespace Engine.SoftExtrema

open scoped BigOperators

variable {ι : Type*}

/-- The logarithmic approximation to the maximum. -/
noncomputable def smoothMax (s : Finset ι) (τ : ℝ) (x : ι → ℝ) : ℝ :=
  Real.log (∑ i ∈ s, Real.exp (τ * x i)) / τ

/-- The corresponding approximation to the minimum. -/
noncomputable def smoothMin (s : Finset ι) (τ : ℝ) (x : ι → ℝ) : ℝ :=
  -smoothMax s τ (fun i => -x i)

/-- The average of a statistic under the exponential weights of the original values. -/
noncomputable def mean (s : Finset ι) (τ : ℝ) (x d : ι → ℝ) : ℝ :=
  Weights.mean s (fun i => Real.exp (τ * x i)) d

@[simp] theorem smoothMax_zero (s : Finset ι) (τ : ℝ) :
    smoothMax s τ (fun _ => 0) = Real.log (s.card : ℝ) / τ := by
  simp [smoothMax]

@[simp] theorem smoothMin_zero (s : Finset ι) (τ : ℝ) :
    smoothMin s τ (fun _ => 0) = -(Real.log (s.card : ℝ) / τ) := by
  simp [smoothMin]

@[simp] theorem mean_zero (s : Finset ι) (τ : ℝ) (x : ι → ℝ) :
    mean s τ x (fun _ => 0) = 0 := by
  simp [mean, Weights.mean]

theorem le_smoothMax (s : Finset ι) {τ : ℝ} (x : ι → ℝ) (hτ : 0 < τ)
    {i : ι} (hi : i ∈ s) : x i ≤ smoothMax s τ x := by
  rw [smoothMax, le_div_iff₀ hτ, mul_comm (x i) τ]
  exact LogSum.log_sum_exp_lower s (fun j => τ * x j) hi

theorem smoothMax_le (s : Finset ι) {τ : ℝ} (x : ι → ℝ) (hs : s.Nonempty)
    (hτ : 0 < τ) {b : ℝ} (hb : ∀ i ∈ s, x i ≤ b) :
    smoothMax s τ x ≤ b + Real.log (s.card : ℝ) / τ := by
  unfold smoothMax
  calc
    _ ≤ (τ * b + Real.log (s.card : ℝ)) / τ :=
      div_le_div_of_nonneg_right
        (LogSum.log_sum_exp_upper s (fun i => τ * x i) hs
          (fun i hi => mul_le_mul_of_nonneg_left (hb i hi) hτ.le)) hτ.le
    _ = _ := by rw [add_div, mul_comm τ b, mul_div_cancel_right₀ _ hτ.ne']

theorem smoothMin_le (s : Finset ι) {τ : ℝ} (x : ι → ℝ) (hτ : 0 < τ)
    {i : ι} (hi : i ∈ s) : smoothMin s τ x ≤ x i := by
  simpa only [smoothMin, neg_neg] using
    neg_le_neg (le_smoothMax s (fun j => -x j) hτ hi)

theorem le_smoothMin (s : Finset ι) {τ : ℝ} (x : ι → ℝ) (hs : s.Nonempty)
    (hτ : 0 < τ) {b : ℝ} (hb : ∀ i ∈ s, b ≤ x i) :
    b - Real.log (s.card : ℝ) / τ ≤ smoothMin s τ x := by
  simpa only [smoothMin, neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using
    neg_le_neg (smoothMax_le s (fun j => -x j) hs hτ (fun i hi => neg_le_neg (hb i hi)))

/-- Enlarging a nonempty support increases the smooth maximum. -/
theorem smoothMax_mono {s t : Finset ι} {τ : ℝ} (x : ι → ℝ) (hs : s.Nonempty)
    (hst : s ⊆ t) (hτ : 0 < τ) :
    smoothMax s τ x ≤ smoothMax t τ x := by
  unfold smoothMax
  apply div_le_div_of_nonneg_right _ hτ.le
  exact Real.log_le_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) hs)
    (Finset.sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => (Real.exp_pos _).le))

/-- Restricting the support to a nonempty subset increases the smooth minimum. -/
theorem smoothMin_antitone {s t : Finset ι} {τ : ℝ} (x : ι → ℝ) (hs : s.Nonempty)
    (hst : s ⊆ t) (hτ : 0 < τ) :
    smoothMin t τ x ≤ smoothMin s τ x :=
  neg_le_neg (smoothMax_mono (fun i => -x i) hs hst hτ)

private theorem mean_scaled (s : Finset ι) (α τ : ℝ) (x d : ι → ℝ) :
    (∑ i ∈ s, Real.exp (α * x i) * (τ * d i)) / (∑ i ∈ s, Real.exp (α * x i)) =
      τ * mean s α x d := by
  rw [mean, Weights.mean, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Nonnegative increments bounded by one raise the smooth maximum by at most
the affine weighted charge. -/
theorem smoothMax_change_le (s : Finset ι) {τ : ℝ} (x d : ι → ℝ) (hs : s.Nonempty)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hd : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ 1) :
    smoothMax s τ (fun i => x i + d i) - smoothMax s τ x ≤
      (1 + τ) * mean s τ x d := by
  have h := LogSum.log_sum_exp_increment_le s (fun i => Real.exp (τ * x i))
    (fun i => τ * d i) hs (fun _ _ => Real.exp_pos _)
    (fun i hi => ⟨mul_nonneg hτ.le (hd i hi).1, mul_le_of_le_one_right hτ.le (hd i hi).2⟩)
    hτ1
  rw [mean_scaled] at h
  rw [smoothMax, smoothMax, ← sub_div, div_le_iff₀ hτ]
  simp only [mul_add, Real.exp_add]
  exact h.trans_eq (by ring)

/-- Nonnegative increments bounded by one raise the smooth minimum by at least
the affine weighted charge under the negative exponential weights. -/
theorem smoothMin_change_ge (s : Finset ι) {τ : ℝ} (x d : ι → ℝ) (hs : s.Nonempty)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hd : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ 1) :
    (1 - τ) * mean s (-τ) x d ≤
      smoothMin s τ (fun i => x i + d i) - smoothMin s τ x := by
  have h := LogSum.log_sum_exp_decrement_le s (fun i => Real.exp (-τ * x i))
    (fun i => τ * d i) hs (fun _ _ => Real.exp_pos _)
    (fun i hi => ⟨mul_nonneg hτ.le (hd i hi).1, mul_le_of_le_one_right hτ.le (hd i hi).2⟩)
    hτ1
  rw [mean_scaled] at h
  unfold smoothMin smoothMax
  rw [neg_sub_neg, ← sub_div, le_div_iff₀ hτ]
  simp only [mul_neg, mul_add, neg_add, Real.exp_add]
  simp only [neg_mul] at h
  have hneg := neg_le_neg h
  rw [neg_sub] at hneg
  calc
    _ = -(-((1 - τ) * (τ * mean s (-τ) x d))) := by ring
    _ ≤ _ := hneg

end Engine.SoftExtrema
