import Engine.LawComposition

/-! Normalized finite weights and their behavior under sums and products. -/

namespace Engine.Independent.Law

open scoped BigOperators

variable {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]

/-- A finite law is determined by its mass at each outcome. -/
theorem mass_ext {d e : Law Ω} (h : ∀ x, d.mass x = e.mass x) : d = e := by
  cases d with
  | mk dm dn dt =>
    cases e with
    | mk em en et =>
      have he : dm = em := funext h
      subst em
      rfl

theorem weight_sum_nonneg (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x) :
    0 ≤ ∑ x, w x :=
  Finset.sum_nonneg (fun x _ => hw x)

theorem weight_sum_pos_of_pos (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (x : Ω) (hx : 0 < w x) : 0 < ∑ y, w y := by
  exact Finset.sum_pos' (fun y _ => hw y) ⟨x, Finset.mem_univ x, hx⟩

/-- Nonnegative weights with total zero vanish at every outcome. -/
theorem weight_eq_zero_of_sum_eq_zero (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (ht : ∑ x, w x = 0) (x : Ω) : w x = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hw y)).mp ht x (Finset.mem_univ x)

/-- Evaluate a rational payoff by dividing its weighted sum by the total weight. -/
theorem ofWeights_mean (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (ht : 0 < ∑ x, w x) (f : Ω → ℚ) :
    (ofWeights w hw ht).mean f = (∑ x, f x * w x) / ∑ x, w x := by
  simp only [mean, Rat.cast_id, ofWeights_mass, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- Cancel a payoff against its unofWeights weight at each outcome. -/
theorem ofWeights_mean_of_mul_eq (w : Ω → ℚ) (hw : ∀ x, 0 ≤ w x)
    (ht : 0 < ∑ x, w x) (f g : Ω → ℚ) (h : ∀ x, f x * w x = g x) :
    (ofWeights w hw ht).mean f = (∑ x, g x) / ∑ x, w x := by
  rw [ofWeights_mean]
  simp only [h]

/-- The share of the total weight contributed by the first of two nonnegative totals. -/
theorem weight_share_mem_Icc (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < a + b) :
    a / (a + b) ∈ Set.Icc (0 : ℚ) 1 :=
  ⟨div_nonneg ha ht.le, (div_le_one ht).mpr (le_add_of_nonneg_right hb)⟩

/-- Normalizing added weights mixes the two laws in proportion to their totals. -/
theorem ofWeights_add (w v : Ω → ℚ)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (hwt : 0 < ∑ x, w x) (hvt : 0 < ∑ x, v x) :
    ofWeights (fun x => w x + v x) (fun x => add_nonneg (hw x) (hv x))
      (by rw [Finset.sum_add_distrib]; exact add_pos hwt hvt) =
    (ofWeights w hw hwt).mix (ofWeights v hv hvt)
      ((∑ x, w x) / ((∑ x, w x) + ∑ x, v x))
      (weight_share_mem_Icc _ _ hwt.le hvt.le (add_pos hwt hvt)) := by
  apply mass_ext
  intro x
  simp only [ofWeights_mass, mix_mass, Finset.sum_add_distrib]
  have htotal := add_pos hwt hvt
  field_simp [hwt.ne', hvt.ne', htotal.ne']
  ring

/-- A zero-total first branch contributes no mass to a sum of nonnegative weights. -/
theorem ofWeights_add_zero_left (w v : Ω → ℚ)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (hwt : ∑ x, w x = 0) (hvt : 0 < ∑ x, v x) :
    ofWeights (fun x => w x + v x) (fun x => add_nonneg (hw x) (hv x))
      (by rwa [Finset.sum_add_distrib, hwt, zero_add]) =
    ofWeights v hv hvt := by
  apply mass_ext
  intro x
  simp only [ofWeights_mass, Finset.sum_add_distrib, hwt,
    weight_eq_zero_of_sum_eq_zero w hw hwt x, zero_add]

/-- A zero-total second branch contributes no mass to a sum of nonnegative weights. -/
theorem ofWeights_add_zero_right (w v : Ω → ℚ)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ x, 0 ≤ v x)
    (hwt : 0 < ∑ x, w x) (hvt : ∑ x, v x = 0) :
    ofWeights (fun x => w x + v x) (fun x => add_nonneg (hw x) (hv x))
      (by rwa [Finset.sum_add_distrib, hvt, add_zero]) =
    ofWeights w hw hwt := by
  apply mass_ext
  intro x
  simp only [ofWeights_mass, Finset.sum_add_distrib, hvt,
    weight_eq_zero_of_sum_eq_zero v hv hvt x, add_zero]

/-- The total of an outer product of weight functions factors. -/
theorem weight_sum_product (w : Ω → ℚ) (v : Θ → ℚ) :
    (∑ z : Ω × Θ, w z.1 * v z.2) = (∑ x, w x) * ∑ y, v y := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem weight_sum_product_pos (w : Ω → ℚ) (v : Θ → ℚ)
    (hwt : 0 < ∑ x, w x) (hvt : 0 < ∑ y, v y) :
    0 < ∑ z : Ω × Θ, w z.1 * v z.2 := by
  rw [weight_sum_product]
  exact mul_pos hwt hvt

/-- Normalizing an outer product of weights gives independent ofWeights draws. -/
theorem ofWeights_product (w : Ω → ℚ) (v : Θ → ℚ)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hwt : 0 < ∑ x, w x) (hvt : 0 < ∑ y, v y) :
    ofWeights (fun z : Ω × Θ => w z.1 * v z.2)
      (fun z => mul_nonneg (hw z.1) (hv z.2)) (weight_sum_product_pos w v hwt hvt) =
    (ofWeights w hw hwt).product (ofWeights v hv hvt) := by
  apply mass_ext
  rintro ⟨x, y⟩
  simp only [ofWeights_mass, product_mass, weight_sum_product]
  rw [div_mul_div_comm]

end Engine.Independent.Law
