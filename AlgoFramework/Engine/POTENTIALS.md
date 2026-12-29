# Real-valued estimates for a discrete process

Use `import Engine.WithEstimates`. This adds `Engine.LogSum` and
`Engine.Weights` and exposes their mathematical proofs. The weights
and potentials in a correctness proof may be real-valued regardless
of the representation of the update procedure. The following are
the available theorem statements, grouped by namespace.

## Engine.LogSum

```lean
variable {ι : Type*}

theorem log_sum_lower (s : Finset ι) (w : ι → ℝ) (nonneg : ∀ i ∈ s, 0 ≤ w i)
    {i : ι} (hi : i ∈ s) (positive : 0 < w i) :
    Real.log (w i) ≤ Real.log (∑ j ∈ s, w j)

theorem log_sum_upper (s : Finset ι) (w : ι → ℝ) {M : ℝ}
    (positive : 0 < ∑ i ∈ s, w i) (hM : 0 < M) (upper : ∀ i ∈ s, w i ≤ M) :
    Real.log (∑ i ∈ s, w i) ≤ Real.log M + Real.log (s.card : ℝ)

theorem log_sum_exp_lower (s : Finset ι) (value : ι → ℝ) {i : ι} (hi : i ∈ s) :
    value i ≤ Real.log (∑ j ∈ s, Real.exp (value j))

theorem log_sum_exp_upper (s : Finset ι) (value : ι → ℝ) (hs : s.Nonempty)
    {M : ℝ} (upper : ∀ i ∈ s, value i ≤ M) :
    Real.log (∑ i ∈ s, Real.exp (value i)) ≤ M + Real.log (s.card : ℝ)

theorem change_le (s : Finset ι) (old new : ι → ℝ)
    (hOld : 0 < ∑ i ∈ s, old i) (hNew : 0 < ∑ i ∈ s, new i) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, old i) ≤
      (∑ i ∈ s, (new i - old i)) / (∑ i ∈ s, old i)

theorem update_le (s : Finset ι) (old new relative : ι → ℝ)
    (hOld : 0 < ∑ i ∈ s, old i) (hNew : 0 < ∑ i ∈ s, new i)
    (bound : ∀ i ∈ s, new i ≤ old i * (1 + relative i)) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, old i) ≤
      (∑ i ∈ s, old i * relative i) / (∑ i ∈ s, old i)

theorem mul_change_le (s : Finset ι) (old ratio : ι → ℝ)
    (hOld : 0 < ∑ i ∈ s, old i) (hNew : 0 < ∑ i ∈ s, old i * ratio i) :
    Real.log (∑ i ∈ s, old i * ratio i) - Real.log (∑ i ∈ s, old i) ≤
      (∑ i ∈ s, old i * (ratio i - 1)) / (∑ i ∈ s, old i)

theorem relative_change_le (s : Finset ι) (old new : ι → ℝ)
    (positive : ∀ i ∈ s, 0 < old i)
    (hOld : 0 < ∑ i ∈ s, old i) (hNew : 0 < ∑ i ∈ s, new i) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, old i) ≤
      ∑ i ∈ s, (old i / (∑ j ∈ s, old j)) * (new i / old i - 1)

theorem exp_le_one_add_small {t ε : ℝ} (ht : 0 ≤ t) (hle : t ≤ ε) (hε : ε ≤ 1) :
    Real.exp t ≤ 1 + (1 + ε) * t

theorem exp_neg_le_one_sub_small {t ε : ℝ} (ht : 0 ≤ t) (hle : t ≤ ε) (hε : ε ≤ 1) :
    Real.exp (-t) ≤ 1 - (1 - ε) * t

theorem log_sum_exp_increment_le (s : Finset ι) (w t : ι → ℝ) (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) {ε : ℝ} (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ ε)
    (hε : ε ≤ 1) :
    Real.log (∑ i ∈ s, w i * Real.exp (t i)) - Real.log (∑ i ∈ s, w i) ≤
      (1 + ε) * ((∑ i ∈ s, w i * t i) / (∑ i ∈ s, w i))

theorem log_sum_exp_decrement_le (s : Finset ι) (w t : ι → ℝ) (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) {ε : ℝ} (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ ε)
    (hε : ε ≤ 1) :
    Real.log (∑ i ∈ s, w i * Real.exp (-t i)) - Real.log (∑ i ∈ s, w i) ≤
      -(1 - ε) * ((∑ i ∈ s, w i * t i) / (∑ i ∈ s, w i))
```

## Engine.Weights

```lean
variable {ι κ : Type*}

theorem normalized_nonneg (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {i : ι} (hi : i ∈ s) : 0 ≤ normalized s w i

@[simp] theorem sum_normalized (s : Finset ι) (w : ι → ℝ)
    (h : 0 < ∑ i ∈ s, w i) : ∑ i ∈ s, normalized s w i = 1

theorem mean_eq_sum_normalized (s : Finset ι) (w f : ι → ℝ) :
    mean s w f = ∑ i ∈ s, normalized s w i * f i

theorem mean_mono (s : Finset ι) (w f g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, f i ≤ g i) : mean s w f ≤ mean s w g

@[simp] theorem mean_const (s : Finset ι) (w : ι → ℝ) (c : ℝ)
    (ht : 0 < ∑ i ∈ s, w i) : mean s w (fun _ => c) = c

theorem mean_add (s : Finset ι) (w f g : ι → ℝ) :
    mean s w (fun i => f i + g i) = mean s w f + mean s w g

theorem mean_bounds (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : 0 < ∑ i ∈ s, w i) {a b : ℝ} (hf : ∀ i ∈ s, a ≤ f i ∧ f i ≤ b) :
    a ≤ mean s w f ∧ mean s w f ≤ b

theorem mean_abs_le (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : 0 < ∑ i ∈ s, w i) {η : ℝ} (hf : ∀ i ∈ s, |f i| ≤ η) :
    |mean s w f| ≤ η

@[simp] theorem mean_neg (s : Finset ι) (w f : ι → ℝ) :
    mean s w (fun i => -f i) = -mean s w f

theorem total_update (s : Finset ι) (w new δ : ι → ℝ) (ht : 0 < ∑ i ∈ s, w i)
    (update : ∀ i ∈ s, new i = w i * (1 + δ i)) :
    ∑ i ∈ s, new i = (∑ i ∈ s, w i) * (1 + mean s w δ)

theorem total_update_sub (s : Finset ι) (w new δ : ι → ℝ) (ht : 0 < ∑ i ∈ s, w i)
    (update : ∀ i ∈ s, new i = w i * (1 - δ i)) :
    ∑ i ∈ s, new i = (∑ i ∈ s, w i) * (1 - mean s w δ)

theorem log_one_add_bounds {δ η : ℝ} (hδ : |δ| ≤ η) (hη : η ≤ 1 / 2) :
    δ - 2 * δ ^ 2 ≤ Real.log (1 + δ) ∧ Real.log (1 + δ) ≤ δ

theorem log_one_sub_bounds {δ η : ℝ} (hδ : |δ| ≤ η) (hη : η ≤ 1 / 2) :
    -δ - 2 * δ ^ 2 ≤ Real.log (1 - δ) ∧ Real.log (1 - δ) ≤ -δ

theorem log_total_update (s : Finset ι) (w new δ : ι → ℝ)
    (ht : 0 < ∑ i ∈ s, w i) (hnew : 0 < ∑ i ∈ s, new i)
    (update : ∀ i ∈ s, new i = w i * (1 + δ i)) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, w i) =
      Real.log (1 + mean s w δ)

theorem log_total_update_le (s : Finset ι) (w new δ : ι → ℝ)
    (ht : 0 < ∑ i ∈ s, w i) (hnew : 0 < ∑ i ∈ s, new i)
    (update : ∀ i ∈ s, new i ≤ w i * (1 + δ i)) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, w i) ≤ mean s w δ

theorem log_total_update_sub_le (s : Finset ι) (w new δ : ι → ℝ)
    (ht : 0 < ∑ i ∈ s, w i) (hnew : 0 < ∑ i ∈ s, new i)
    (update : ∀ i ∈ s, new i ≤ w i * (1 - δ i)) :
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, w i) ≤ -mean s w δ

theorem log_total_update_bounds (s : Finset ι) (w new δ : ι → ℝ)
    (hs : s.Nonempty) (hw : ∀ i ∈ s, 0 < w i)
    {η : ℝ} (hη : η ≤ 1 / 2) (hδ : ∀ i ∈ s, |δ i| ≤ η)
    (update : ∀ i ∈ s, new i = w i * (1 + δ i)) :
    mean s w δ - 2 * (mean s w δ) ^ 2 ≤
      Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, w i) ∧
    Real.log (∑ i ∈ s, new i) - Real.log (∑ i ∈ s, w i) ≤ mean s w δ

theorem log_prod_one_add_bounds (t : Finset κ) (δ : κ → ℝ) {η : ℝ}
    (hη : η ≤ 1 / 2) (hδ : ∀ j ∈ t, |δ j| ≤ η) :
    (∑ j ∈ t, (δ j - 2 * (δ j) ^ 2)) ≤ Real.log (∏ j ∈ t, (1 + δ j)) ∧
      Real.log (∏ j ∈ t, (1 + δ j)) ≤ ∑ j ∈ t, δ j

theorem prod_one_add_bounds (t : Finset κ) (δ : κ → ℝ) {η : ℝ}
    (hη : η ≤ 1 / 2) (hδ : ∀ j ∈ t, |δ j| ≤ η) :
    Real.exp (∑ j ∈ t, (δ j - 2 * (δ j) ^ 2)) ≤ ∏ j ∈ t, (1 + δ j) ∧
      (∏ j ∈ t, (1 + δ j)) ≤ Real.exp (∑ j ∈ t, δ j)

theorem weight_history_bounds (w δ : Nat → ℝ) (n : Nat) (h₀ : 0 < w 0)
    (update : ∀ j < n, w (j + 1) = w j * (1 + δ j)) {η : ℝ}
    (hη : η ≤ 1 / 2) (hδ : ∀ j < n, |δ j| ≤ η) :
    w 0 * Real.exp (∑ j ∈ Finset.range n, (δ j - 2 * (δ j) ^ 2)) ≤ w n ∧
      w n ≤ w 0 * Real.exp (∑ j ∈ Finset.range n, δ j)

theorem weight_history_sub_bounds (w δ : Nat → ℝ) (n : Nat) (h₀ : 0 < w 0)
    (update : ∀ j < n, w (j + 1) = w j * (1 - δ j)) {η : ℝ}
    (hη : η ≤ 1 / 2) (hδ : ∀ j < n, |δ j| ≤ η) :
    w 0 * Real.exp (∑ j ∈ Finset.range n, (-δ j - 2 * (δ j) ^ 2)) ≤ w n ∧
      w n ≤ w 0 * Real.exp (-(∑ j ∈ Finset.range n, δ j))
```
