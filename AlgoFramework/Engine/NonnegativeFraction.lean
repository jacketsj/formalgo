import Mathlib.Tactic

/-! Mathematical facts about sums of p/(1 + λ p), for nonnegative data
and nonnegative parameters. These are independent of any representation
or arithmetic precision. -/

namespace Engine.NonnegativeFraction

noncomputable def term (p lam : ℝ) : ℝ := p / (1 + lam * p)

noncomputable def sum (ps : List ℝ) (lam : ℝ) : ℝ :=
  ps.foldr (fun p r => term p lam + r) 0

theorem sum_eq_map (ps : List ℝ) (lam : ℝ) :
    sum ps lam = (ps.map (fun p => term p lam)).sum := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    change term p lam + sum rest lam = term p lam + (rest.map (fun p => term p lam)).sum
    rw [ih]

theorem denom_pos {p lam : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ lam) :
    0 < 1 + lam * p := by nlinarith [mul_nonneg hl hp]

theorem denom_ge_one {p lam : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ lam) :
    1 ≤ 1 + lam * p := by linarith [mul_nonneg hl hp]

private theorem denom_product_ge_one {p q l u : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ l) (hu : 0 ≤ u) :
    1 ≤ (1 + l * p)*(1 + u * q) := by
  have h₁ := denom_ge_one hp hl
  have h₂ := denom_ge_one hq hu
  nlinarith [mul_nonneg (show 0 ≤ l * p from mul_nonneg hl hp)
    (show 0 ≤ u * q from mul_nonneg hu hq)]

/-- For a fixed nonnegative λ the fraction is 1-Lipschitz in its
nonnegative data value. -/
theorem term_data_lip {p q lam : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : 0 ≤ lam) :
    |term p lam - term q lam| ≤ |p - q| := by
  have hd₁ := denom_pos hp hl
  have hd₂ := denom_pos hq hl
  have he : term p lam - term q lam = (p - q)/((1+lam * p)*(1 + lam * q)) := by
    unfold term
    field_simp
    ring
  rw [he, abs_div, abs_of_pos (mul_pos hd₁ hd₂)]
  exact div_le_self (abs_nonneg _) (denom_product_ge_one hp hq hl hl)

/-- For a fixed nonnegative p, the fraction is p²-Lipschitz in its
nonnegative parameter. -/
theorem term_parameter_lip {p l u : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l) (hu : 0 ≤ u) :
    |term p l - term p u| ≤ p ^ 2 * |l - u| := by
  have hd₁ := denom_pos hp hl
  have hd₂ := denom_pos hp hu
  have he : term p l - term p u = (p ^ 2*(u - l))/((1 + l * p)*(1 + u * p)) := by
    unfold term
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_nonneg (sq_nonneg p),
    abs_sub_comm u l, abs_of_pos (mul_pos hd₁ hd₂)]
  exact div_le_self (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (denom_product_ge_one hp hp hl hu)

theorem term_le_inv {p lam : ℝ} (hp : 0 ≤ p) (hl : 0 < lam) :
    term p lam ≤ 1 / lam := by
  unfold term
  rw [div_le_div_iff₀ (denom_pos hp hl.le) hl]
  nlinarith

/-- Square of the total gives a convenient Lipschitz constant for the
whole fraction sum. -/
theorem sum_lipschitz (ps : List ℝ) (hps : ∀ p ∈ ps, 0 ≤ p)
    {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    |sum ps l - sum ps u| ≤ ps.sum ^ 2 * |l - u| := by
  induction ps with
  | nil => simp [sum]
  | cons p rest ih =>
    have hp : 0 ≤ p := hps p (List.mem_cons_self ..)
    have hr : ∀ q ∈ rest, 0 ≤ q := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hs : 0 ≤ rest.sum := List.sum_nonneg hr
    have hdiff : |sum rest l - sum rest u| ≤ rest.sum ^ 2 * |l - u| := ih hr
    have hp' := term_parameter_lip hp hl hu
    change |term p l + sum rest l - (term p u + sum rest u)| ≤ (p + rest.sum) ^ 2 * |l - u|
    rw [show term p l + sum rest l - (term p u + sum rest u) =
      (term p l - term p u) + (sum rest l - sum rest u) by ring]
    have he := (abs_add_le _ _).trans (add_le_add hp' hdiff)
    apply he.trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith [mul_nonneg hp hs]

theorem sum_le_count_inv (ps : List ℝ) (hps : ∀ p ∈ ps, 0 ≤ p)
    {lam : ℝ} (hl : 0 < lam) : sum ps lam ≤ (ps.length : ℝ) * (1 / lam) := by
  induction ps with
  | nil => simp [sum]
  | cons p rest ih =>
    change term p lam + sum rest lam ≤ (↑(rest.length + 1) : ℝ) * (1 / lam)
    have hp := term_le_inv (hps p (List.mem_cons_self ..)) hl
    have hr := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    push_cast
    linarith

/-- At λ equal to the number of summands divided by a positive load, the
whole sum is at most that load. Empty lists are covered directly. -/
theorem sum_at_cap (ps : List ℝ) (hps : ∀ p ∈ ps, 0 ≤ p) {z : ℝ} (hz : 0 < z) :
    sum ps ((ps.length : ℝ) / z) ≤ z := by
  by_cases h : ps.length = 0
  · have hnil := List.length_eq_zero_iff.mp h
    simp [hnil, sum, hz.le]
  · have hk : (0 : ℝ) < (ps.length : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hl := div_pos hk hz
    apply (sum_le_count_inv ps hps hl).trans
    have he : (ps.length : ℝ) * (1 / ((ps.length : ℝ) / z)) = z := by
      field_simp
    rw [he]

end Engine.NonnegativeFraction
