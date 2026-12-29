import Engine.FixedGridLower

/-! Conservative trim application: increase the coefficient estimate,
decrease the flow estimate, and round the one-quotient result downward.
The resulting flow never exceeds the exact mathematical trimmed flow. -/

namespace Engine.FixedGridTrim.Apply

open GridBracket FixedGridFraction

/-- Nonnegative trim flow is monotone in its original flow and
antitone in the coefficient. -/
theorem flow_mono {a b f g lam : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : 0 ≤ f) (hfg : f ≤ g) (hl : 0 ≤ lam) : flow b f lam ≤ flow a g lam := by
  have hb := ha.trans hab
  have hg := hf.trans hfg
  have hda : 0 < 1 + lam * a * g := NonnegativeFraction.denom_pos hg (mul_nonneg hl ha)
  have hdb : 0 < 1 + lam * b * g := NonnegativeFraction.denom_pos hg (mul_nonneg hl hb)
  have hdf : 0 < 1 + lam * b * f := NonnegativeFraction.denom_pos hf (mul_nonneg hl hb)
  have hfirst : flow b f lam ≤ flow b g lam := by
    unfold flow
    rw [div_le_div_iff₀ hdf hdb]
    linarith
  have hsecond : flow b g lam ≤ flow a g lam := by
    unfold flow
    apply div_le_div_of_nonneg_left hg hda
    have hc := mul_le_mul_of_nonneg_left hab hl
    linarith [mul_le_mul_of_nonneg_right hc hg]
  exact hfirst.trans hsecond

/-- The rounded result is below the exact update of the represented
inputs since natural division rounds downward. -/
theorem index_down (S lam : Nat) (hS : 0 < S) (row : Row) :
    point S (index S lam row) ≤ flow (point S row.1) (point S row.2) (point S lam) := by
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
  change (↑(num / den : Nat) : ℝ) / S ≤ ((num : ℝ) / den) / S
  apply div_le_div_of_nonneg_right _ hs.le
  have h := FixedGrid.natDiv_remainder num den hd
  linarith [div_nonneg (Nat.cast_nonneg (num % den)) hden.le]

/-- The conservative integer update uses a positive coefficient upper
word and a nonnegative flow lower word. -/
def lowerIndex (S lam : Nat) (row : Row) : Nat :=
  index S lam (row.1 + 1, FixedGrid.lower row.2)

theorem lowerIndex_le (S lam : Nat) (row : Row) : lowerIndex S lam row ≤ row.2 :=
  (index_le S lam _).trans (Nat.sub_le _ _)

/-- Under one-grid-unit input enclosures the updated word decodes below
the exact trim, and its total absolute error is controlled uniformly in
the multiplier. -/
theorem lowerIndex_good (S lam : Nat) (hS : 0 < S) (row : Row) {a f : ℝ}
    (ha : 0 < a) (hf : 0 ≤ f) (hea : |point S row.1 - a| ≤ 1 / (S : ℝ))
    (hef : |point S row.2 - f| ≤ 1 / (S : ℝ)) :
    point S (lowerIndex S lam row) ≤ flow a f (point S lam) ∧
      |point S (lowerIndex S lam row) - flow a f (point S lam)| ≤
        1 / (S : ℝ) + 2 / (S : ℝ) + (f / a) * (2 / (S : ℝ)) := by
  have hac := FixedGrid.upper_good S row.1 hea
  have hfl := FixedGrid.lower_good S row.2 hf hef
  refine ⟨?_, apply_error S lam hS _ ha hf hac.2 hfl.2⟩
  exact (index_down S lam hS _).trans
    (flow_mono ha.le hac.1 (point_nonneg _ _) hfl.1 (point_nonneg _ _))

end Engine.FixedGridTrim.Apply
