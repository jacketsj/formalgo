import Engine.FixedGridFraction

/-! Apply a nonnegative trim multiplier to a flow value. The exact
rational expression on three common-grid numerators is evaluated using
one final natural quotient. This avoids intermediate grid roundings and
leaves a useful coefficient-relative perturbation bound. -/

namespace Engine.FixedGridTrim.Apply

open GridBracket FixedGridFraction

/-- Mathematical flow update. -/
noncomputable def flow (a f lam : ℝ) : ℝ := f / (1 + lam * a * f)

/-- A common-scale integer implementation. Multiplying numerator and
denominator by S³ gives one floor quotient with output denominator S. -/
def index (S lam : Nat) (row : Row) : Nat :=
  let cube := S * S * S
  cube * row.2 / (cube + lam * row.1 * row.2)

theorem index_le (S lam : Nat) (row : Row) : index S lam row ≤ row.2 := by
  unfold index
  exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

theorem index_zero (S : Nat) (hS : 0 < S) (row : Row) : index S 0 row = row.2 := by
  have hcube : 0 < S * S * S := Nat.mul_pos (Nat.mul_pos hS hS) hS
  unfold index
  simp [hcube]

/-- There is only one rounding error for an exactly represented triple. -/
theorem index_error (S lam : Nat) (hS : 0 < S) (row : Row) :
    |point S (index S lam row) - flow (point S row.1) (point S row.2) (point S lam)| <
      1 / (S : ℝ) := by
  let cube := S * S * S
  let num := cube * row.2
  let den := cube + lam * row.1 * row.2
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hd : 0 < den := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos hS hS) hS) (Nat.le_add_right _ _)
  have hden : (0:ℝ) < den := by exact_mod_cast hd
  have hf : flow (point S row.1) (point S row.2) (point S lam) = ((num : ℝ) / den) / S := by
    unfold flow point num den cube
    push_cast
    field_simp
  rw [hf]
  change |(↑(num / den : Nat) : ℝ) / S - ((num : ℝ) / den) / S| < _
  rw [← sub_div, abs_div, abs_of_pos hs]
  exact div_lt_div_of_pos_right (FixedGrid.natDiv_error num den hd) hs

/-- Perturbing the input flow with fixed nonnegative coefficient and
multiplier is nonexpansive. -/
theorem flow_lip {a f g lam : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hl : 0 ≤ lam) : |flow a f lam - flow a g lam| ≤ |f-g| :=
  NonnegativeFraction.term_data_lip hf hg (mul_nonneg hl ha)

/-- A positive true coefficient gives a bound proportional to the
relative coefficient error. The multiplier can be arbitrarily large. -/
theorem coeff_lip {a b f lam : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hl : 0 ≤ lam) : |flow b f lam - flow a f lam| ≤ (f / a) * |b-a| := by
  let da := 1 + lam * a * f
  let db := 1 + lam * b * f
  have hda : 1 ≤ da := NonnegativeFraction.denom_ge_one hf (mul_nonneg hl ha.le)
  have hdb : 1 ≤ db := NonnegativeFraction.denom_ge_one hf (mul_nonneg hl hb)
  have hdapos : 0 < da := by linarith
  have hdbpos : 0 < db := by linarith
  have hprod : 0 < da * db := mul_pos hdapos hdbpos
  have he : flow b f lam - flow a f lam = f * (lam * f) * (a-b) / (da * db) := by
    change f / db - f / da = _
    field_simp
    unfold da db
    ring
  rw [he, abs_div, abs_mul, abs_mul, abs_of_nonneg hf,
    abs_of_nonneg (mul_nonneg hl hf), abs_sub_comm a b, abs_of_pos hprod]
  have hratio : lam * f / (da * db) ≤ 1 / a := by
    rw [div_le_div_iff₀ hprod ha, one_mul]
    have h₁ : lam * f * a ≤ da := by unfold da; nlinarith
    exact h₁.trans (by nlinarith [mul_nonneg hdapos.le (sub_nonneg.mpr hdb)])
  calc
    _ = f * |b-a| * (lam * f / (da * db)) := by ring
    _ ≤ f * |b-a| * (1 / a) := mul_le_mul_of_nonneg_left hratio (mul_nonneg hf (abs_nonneg _))
    _ = _ := by ring

/-- The multiplier is the exact decoded grid value. Coefficient and flow
representation errors propagate through the real update, plus its final
one-grid-unit arithmetic rounding. -/
theorem apply_error (S lam : Nat) (hS : 0 < S) (row : Row) {a f ea ef : ℝ}
    (ha : 0 < a) (hf : 0 ≤ f) (hea : |point S row.1 - a| ≤ ea)
    (hef : |point S row.2 - f| ≤ ef) :
    |point S (index S lam row) - flow a f (point S lam)| ≤
      1 / (S : ℝ) + ef + (f / a) * ea := by
  let l := point S lam
  let b := point S row.1
  let g := point S row.2
  have h₁ := index_error S lam hS row
  have h₂ := (flow_lip (point_nonneg S row.1) (point_nonneg S row.2) hf
    (point_nonneg S lam)).trans hef
  have h₃ := (coeff_lip ha (point_nonneg S row.1) hf (point_nonneg S lam)).trans
    (mul_le_mul_of_nonneg_left hea (div_nonneg hf ha.le))
  calc
    _ ≤ |point S (index S lam row) - flow b g l| + |flow b g l - flow a f l| := abs_sub_le _ _ _
    _ ≤ |point S (index S lam row) - flow b g l| +
        (|flow b g l - flow b f l| + |flow b f l - flow a f l|) :=
      add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ _ := by linarith

end Engine.FixedGridTrim.Apply
