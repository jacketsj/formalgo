import Engine.Library.LogSum
import Mathlib.Tactic.FieldSimp

/-! Normalized finite statistics and logarithmic bounds for signed multiplicative updates. -/

namespace Engine.Weights

open scoped BigOperators

variable {ι κ : Type*}

/-- A normalized weighted average of a real-valued statistic. -/
noncomputable def mean (s : Finset ι) (w f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i * f i) / (∑ i ∈ s, w i)

/-- The normalized weight of one coordinate. -/
noncomputable def normalized (s : Finset ι) (w : ι → ℝ) (i : ι) : ℝ :=
  w i / (∑ j ∈ s, w j)

theorem normalized_nonneg (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {i : ι} (hi : i ∈ s) : 0 ≤ normalized s w i :=
  div_nonneg (hw i hi) (Finset.sum_nonneg hw)

@[simp] theorem sum_normalized (s : Finset ι) (w : ι → ℝ)
    (h : 0 < ∑ i ∈ s, w i) : ∑ i ∈ s, normalized s w i = 1 := by
  simp only [normalized, ← Finset.sum_div, div_self h.ne']

theorem mean_eq_sum_normalized (s : Finset ι) (w f : ι → ℝ) :
    mean s w f = ∑ i ∈ s, normalized s w i * f i := by
  rw [mean, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [normalized, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- A uniformly nonnegative change in the statistic preserves the order of means. -/
theorem mean_mono (s : Finset ι) (w f g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, f i ≤ g i) : mean s w f ≤ mean s w g := by
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg hw)
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hw i hi))

@[simp] theorem mean_const (s : Finset ι) (w : ι → ℝ) (c : ℝ)
    (ht : 0 < ∑ i ∈ s, w i) : mean s w (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ _ ht.ne']

theorem mean_add (s : Finset ι) (w f g : ι → ℝ) :
    mean s w (fun i => f i + g i) = mean s w f + mean s w g := by
  simp [mean, mul_add, Finset.sum_add_distrib, add_div]

/-- Pointwise bounds on a statistic also bound its weighted average. -/
theorem mean_bounds (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : 0 < ∑ i ∈ s, w i) {a b : ℝ} (hf : ∀ i ∈ s, a ≤ f i ∧ f i ≤ b) :
    a ≤ mean s w f ∧ mean s w f ≤ b := by
  constructor
  · rw [mean, le_div_iff₀ ht, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => by
      rw [mul_comm a]; exact mul_le_mul_of_nonneg_left (hf i hi).1 (hw i hi))
  · rw [mean, div_le_iff₀ ht, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => by
      rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (hf i hi).2 (hw i hi))

theorem mean_abs_le (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : 0 < ∑ i ∈ s, w i) {η : ℝ} (hf : ∀ i ∈ s, |f i| ≤ η) :
    |mean s w f| ≤ η :=
  abs_le.mpr (mean_bounds s w f hw ht (fun i hi => abs_le.mp (hf i hi)))

@[simp] theorem mean_neg (s : Finset ι) (w f : ι → ℝ) :
    mean s w (fun i => -f i) = -mean s w f := by
  simp [mean, Finset.sum_neg_distrib, neg_div]

/-- The total of simultaneous signed multiplicative updates is exactly the
old total times one plus the normalized mean of the signed changes. -/
theorem total_update (s : Finset ι) (w new δ : ι → ℝ) (ht : 0 < ∑ i ∈ s, w i)
    (update : ∀ i ∈ s, new i = w i * (1 + δ i)) :
    ∑ i ∈ s, new i = (∑ i ∈ s, w i) * (1 + mean s w δ) := by
  calc
    _ = ∑ i ∈ s, w i * (1 + δ i) := Finset.sum_congr rfl update
    _ = (∑ i ∈ s, w i) + ∑ i ∈ s, w i * δ i := by simp [mul_add, Finset.sum_add_distrib]
    _ = _ := by rw [mean, mul_add, mul_one, mul_div_cancel₀ _ ht.ne']

theorem total_update_sub (s : Finset ι) (w new δ : ι → ℝ) (ht : 0 < ∑ i ∈ s, w i)
    (update : ∀ i ∈ s, new i = w i * (1 - δ i)) :
    ∑ i ∈ s, new i = (∑ i ∈ s, w i) * (1 - mean s w δ) := by
  simpa only [mean_neg, sub_eq_add_neg] using
    total_update s w new (fun i => -δ i) ht
      (fun i hi => by simpa [sub_eq_add_neg] using update i hi)

/-- The elementary logarithmic sandwich on signed changes of magnitude at most one half. -/
theorem log_one_add_bounds {δ η : ℝ} (hδ : |δ| ≤ η) (hη : η ≤ 1 / 2) :
    δ - 2 * δ ^ 2 ≤ Real.log (1 + δ) ∧ Real.log (1 + δ) ≤ δ := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hδ
  have hpos : 0 < 1 + δ := by linarith
  constructor
  · calc
      _ ≤ δ / (1 + δ) := by
        apply (le_div_iff₀ hpos).2
        nlinarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ 1 + 2 * δ by linarith)]
      _ = 1 - (1 + δ)⁻¹ := by field_simp; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos hpos
  · linarith [Real.log_le_sub_one_of_pos hpos]

theorem log_one_sub_bounds {δ η : ℝ} (hδ : |δ| ≤ η) (hη : η ≤ 1 / 2) :
    -δ - 2 * δ ^ 2 ≤ Real.log (1 - δ) ∧ Real.log (1 - δ) ≤ -δ := by
  simpa only [abs_neg, neg_sq, sub_eq_add_neg] using
    log_one_add_bounds (δ := -δ) (by simpa only [abs_neg] using hδ) hη

/-- The logarithm of a positive total changes by the logarithm of its
normalized mean multiplier. -/
theorem log_total_update (s : Finset ι) (w new δ : ι → ℝ)
    (ht : 0 < ∑ i ∈ s, w i) (hnew : 0 < ∑ i ∈ s, new i)
    (update : ∀ i ∈ s, new i = w i * (1 + δ i)) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, w i) =
      Real.log (1 + mean s w δ) := by
  have he := total_update s w new δ ht update
  have hp : 0 < 1 + mean s w δ := by
    rw [he] at hnew
    exact pos_of_mul_pos_right hnew ht.le
  rw [he, Real.log_mul ht.ne' hp.ne']
  ring

/-- A one-sided relative-change envelope already gives a logarithmic upper
bound whenever both totals are positive, even without a small-change condition. -/
theorem log_total_update_le (s : Finset ι) (w new δ : ι → ℝ)
    (ht : 0 < ∑ i ∈ s, w i) (hnew : 0 < ∑ i ∈ s, new i)
    (update : ∀ i ∈ s, new i ≤ w i * (1 + δ i)) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, w i) ≤ mean s w δ :=
  LogSum.update_le s w new δ ht hnew update

/-- A one-sided decrease envelope gives the negative normalized mean as
an upper bound on the change in logarithmic total. -/
theorem log_total_update_sub_le (s : Finset ι) (w new δ : ι → ℝ)
    (ht : 0 < ∑ i ∈ s, w i) (hnew : 0 < ∑ i ∈ s, new i)
    (update : ∀ i ∈ s, new i ≤ w i * (1 - δ i)) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, w i) ≤ -mean s w δ := by
  simpa only [mean_neg, sub_eq_add_neg] using
    log_total_update_le s w new (fun i => -δ i) ht hnew
      (fun i hi => by simpa [sub_eq_add_neg] using update i hi)

/-- Small signed coordinate changes bound the aggregate logarithmic change
in terms of the normalized mean. -/
theorem log_total_update_bounds (s : Finset ι) (w new δ : ι → ℝ)
    (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i)
    {η : ℝ} (hη : η ≤ 1 / 2) (hδ : ∀ i ∈ s, |δ i| ≤ η)
    (update : ∀ i ∈ s, new i = w i * (1 + δ i)) :
    mean s w δ - 2 * (mean s w δ) ^ 2 ≤
      Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, w i) ∧
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, w i) ≤ mean s w δ := by
  have ht := Finset.sum_pos hw hs
  have hnew : 0 < ∑ i ∈ s, new i := Finset.sum_pos (fun i hi => by
    rw [update i hi]
    exact mul_pos (hw i hi) (by have := (abs_le.mp (hδ i hi)).1; linarith)) hs
  rw [log_total_update s w new δ ht hnew update]
  exact log_one_add_bounds (mean_abs_le s w δ (fun i hi => (hw i hi).le) ht hδ) hη

/-- The same logarithmic comparison accumulates over any finite family
of signed changes, including the empty family. -/
theorem log_prod_one_add_bounds (t : Finset κ) (δ : κ → ℝ) {η : ℝ}
    (hη : η ≤ 1 / 2) (hδ : ∀ j ∈ t, |δ j| ≤ η) :
    (∑ j ∈ t, (δ j - 2 * (δ j) ^ 2)) ≤ Real.log (∏ j ∈ t, (1 + δ j)) ∧
      Real.log (∏ j ∈ t, (1 + δ j)) ≤ ∑ j ∈ t, δ j := by
  rw [Real.log_prod (fun j hj => by have := (abs_le.mp (hδ j hj)).1; linarith)]
  exact ⟨Finset.sum_le_sum (fun j hj => (log_one_add_bounds (hδ j hj) hη).1),
    Finset.sum_le_sum (fun j hj => (log_one_add_bounds (hδ j hj) hη).2)⟩

/-- Multiplication by small signed factors is bounded by exponentials
of the accumulated linear and quadratic charges. -/
theorem prod_one_add_bounds (t : Finset κ) (δ : κ → ℝ) {η : ℝ}
    (hη : η ≤ 1 / 2) (hδ : ∀ j ∈ t, |δ j| ≤ η) :
    Real.exp (∑ j ∈ t, (δ j - 2 * (δ j) ^ 2)) ≤ ∏ j ∈ t, (1 + δ j) ∧
      (∏ j ∈ t, (1 + δ j)) ≤ Real.exp (∑ j ∈ t, δ j) := by
  have hp : 0 < ∏ j ∈ t, (1 + δ j) := Finset.prod_pos (fun j hj => by
    have := (abs_le.mp (hδ j hj)).1
    linarith)
  have h := log_prod_one_add_bounds t δ hη hδ
  exact ⟨(Real.le_log_iff_exp_le hp).mp h.1, (Real.log_le_iff_le_exp hp).mp h.2⟩

/-- An entire history of multiplicative updates compares each current
weight to its initial weight via the signed changes of previous rounds. -/
theorem weight_history_bounds (w δ : Nat → ℝ) (n : Nat) (h₀ : 0 < w 0)
    (update : ∀ j < n, w (j + 1) = w j * (1 + δ j)) {η : ℝ}
    (hη : η ≤ 1 / 2) (hδ : ∀ j < n, |δ j| ≤ η) :
    w 0 * Real.exp (∑ j ∈ Finset.range n, (δ j - 2 * (δ j) ^ 2)) ≤ w n ∧
      w n ≤ w 0 * Real.exp (∑ j ∈ Finset.range n, δ j) := by
  have hprod : ∀ k ≤ n, w k = w 0 * ∏ j ∈ Finset.range k, (1 + δ j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [update k (by omega), ih (by omega), Finset.prod_range_succ, mul_assoc]
  rw [hprod n le_rfl]
  have h := prod_one_add_bounds (Finset.range n) δ hη (fun j hj => hδ j (Finset.mem_range.mp hj))
  exact ⟨mul_le_mul_of_nonneg_left h.1 h₀.le, mul_le_mul_of_nonneg_left h.2 h₀.le⟩

/-- The decreasing-multiplier form of the same history comparison. -/
theorem weight_history_sub_bounds (w δ : Nat → ℝ) (n : Nat) (h₀ : 0 < w 0)
    (update : ∀ j < n, w (j + 1) = w j * (1 - δ j)) {η : ℝ}
    (hη : η ≤ 1 / 2) (hδ : ∀ j < n, |δ j| ≤ η) :
    w 0 * Real.exp (∑ j ∈ Finset.range n, (-δ j - 2 * (δ j) ^ 2)) ≤ w n ∧
      w n ≤ w 0 * Real.exp (-(∑ j ∈ Finset.range n, δ j)) := by
  simpa only [neg_sq, Finset.sum_neg_distrib] using
    weight_history_bounds w (fun j => -δ j) n h₀
      (fun j hj => by simpa [sub_eq_add_neg] using update j hj) hη
      (fun j hj => by simpa only [abs_neg] using hδ j hj)

end Engine.Weights
