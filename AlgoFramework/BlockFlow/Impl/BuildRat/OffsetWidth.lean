import BlockFlow.Impl.BuildRat.ColumnWidth

/-! Shared denominators of the residual vector and the serialized
price offsets. Long residual and offset sums preserve a common
denominator instead of multiplying one denominator per incident
edge or row. -/

namespace BlockFlow.Impl.BuildRat
open BlockFlow.Gen BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep Finset

variable {I : BlockInstance}

structure ResidualInput (X : I.Coord → ℝ) (P D w : Nat) : Prop extends ColumnInput X P w where
  demand_pos : 0 < D
  demand_le : D ≤ 2 ^ w
  vertices : I.n ≤ 2 ^ w
  groups : I.J ≤ 2 ^ w
  demand_den : ∀ v, RealDenom D (I.shiftedDemand v)
  cap_den : ∀ e, RealDenom 1 (I.cap e)
  demand_abs : ∀ v, |I.shiftedDemand v| ≤ (2 ^ w : Nat)
  cap_abs : ∀ e, |I.cap e| ≤ (2 ^ w : Nat)

private theorem abs_sub_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

private theorem A_den {X : I.Coord → ℝ} {P w : Nat} (h : ColumnInput X P w)
    (r : I.Row) : RealDenom P (I.A X r) := by
  rcases r with v | e | j
  · unfold BlockInstance.A Digraph.inflow
    apply RealDenom.sum
    intro e _
    have hh : RealDenom P (if I.G.head e = v then I.flowOf X e else 0) := by
      split
      · exact h.den (.inl e)
      · exact RealDenom.zero P
    have ht : RealDenom P (if I.G.tail e = v then I.flowOf X e else 0) := by
      split
      · exact h.den (.inl e)
      · exact RealDenom.zero P
    exact hh.sub ht
  · exact (h.den (.inl e)).add (h.den (.inr (.inl e)))
  · change RealDenom P (I.loadOf X j - I.P (I.flowOf X) j)
    apply (h.den (.inr (.inr j))).sub
    unfold BlockInstance.P
    apply RealDenom.sum
    intro e _
    rw [h.coeff, one_mul]
    exact h.den (.inl e)

theorem residual_den {X : I.Coord → ℝ} {P D w : Nat} (h : ResidualInput X P D w)
    (r : I.Row) : RealDenom (P*D) (I.A X r - I.rhs r) := by
  apply (A_den h.toColumnInput r |>.mono (Nat.dvd_mul_right _ _)).sub
  apply RealDenom.mono (D := D) (hd := Nat.dvd_mul_left _ _)
  rcases r with v | e | j
  · exact h.demand_den v
  · exact (h.cap_den e).mono (one_dvd _)
  · exact RealDenom.zero D

private theorem A_abs {X : I.Coord → ℝ} {P w : Nat} (h : ColumnInput X P w)
    (r : I.Row) : |I.A X r| ≤ (2^(2*w+1) : Nat) := by
  let M : ℝ := (2^w : Nat)
  have hm : (I.m : ℝ) ≤ M := by
    unfold M
    exact_mod_cast h.edges
  have hM : 1 ≤ M := by
    unfold M
    exact_mod_cast (Nat.one_le_pow w 2 (by decide))
  have hpow : ((2^(2*w+1) : Nat) : ℝ) = 2*M*M := by
    rw [show 2*w+1 = w+w+1 by omega, Nat.pow_succ, Nat.pow_add,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    unfold M
    ring
  rw [hpow]
  rcases r with v | e | j
  · unfold BlockInstance.A Digraph.inflow
    have hsum := abs_sum_le_bound (Finset.univ : Finset (Fin I.m)) (fun e =>
      (if I.G.head e = v then I.flowOf X e else 0) -
        (if I.G.tail e = v then I.flowOf X e else 0)) (2*M) (by
          intro e _
          have h₁ : |if I.G.head e = v then I.flowOf X e else 0| ≤ M := by
            split
            · exact h.magnitude (.inl e)
            · simp [M]
          have h₂ : |if I.G.tail e = v then I.flowOf X e else 0| ≤ M := by
            split
            · exact h.magnitude (.inl e)
            · simp [M]
          exact (abs_sub_add _ _).trans (by linarith))
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    calc
      _ ≤ (I.m : ℝ)*(2*M) := hsum
      _ ≤ M*(2*M) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  · change |I.flowOf X e + I.slackOf X e| ≤ _
    have h₁ := h.magnitude (.inl e)
    have h₂ := h.magnitude (.inr (.inl e))
    change |I.flowOf X e| ≤ M at h₁
    change |I.slackOf X e| ≤ M at h₂
    exact (abs_add_le _ _).trans (by nlinarith)
  · change |I.loadOf X j - I.P (I.flowOf X) j| ≤ _
    have hload := h.magnitude (.inr (.inr j))
    change |I.loadOf X j| ≤ M at hload
    have hsum : |I.P (I.flowOf X) j| ≤ (I.m : ℝ)*M := by
      unfold BlockInstance.P
      have hsum := abs_sum_le_bound (Finset.univ.filter (fun e => I.group e = j))
        (fun e => I.coeff e * I.flowOf X e) M (by
          intro e _
          rw [h.coeff, one_mul]
          exact h.magnitude (.inl e))
      apply hsum.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin _))
    have hmul := mul_le_mul_of_nonneg_right hm (show 0 ≤ M by positivity)
    exact (abs_sub_add _ _).trans (by nlinarith)

theorem residual_abs {X : I.Coord → ℝ} {P D w : Nat} (h : ResidualInput X P D w)
    (r : I.Row) : |I.A X r - I.rhs r| ≤ (2^(2*w+2) : Nat) := by
  have hA := A_abs h.toColumnInput r
  have hb : |I.rhs r| ≤ (2^w : Nat) := by
    rcases r with v | e | j
    · exact h.demand_abs v
    · exact h.cap_abs e
    · change |(0 : ℝ)| ≤ _; simp
  have hp : (2^w : Nat) ≤ 2^(2*w+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp' : ((2^w : Nat) : ℝ) ≤ (2^(2*w+1) : Nat) := by exact_mod_cast hp
  rw [show 2*w+2 = (2*w+1)+1 by omega, Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  exact (abs_sub_add _ _).trans (by linarith)

private theorem row_card_le {X : I.Coord → ℝ} {P D w : Nat}
    (h : ResidualInput X P D w) : Fintype.card I.Row ≤ 2^(w+2) := by
  change Fintype.card (Fin I.n ⊕ Fin I.m ⊕ Fin I.J) ≤ _
  simp only [Fintype.card_sum, Fintype.card_fin]
  rw [Nat.pow_add]
  have h₁ := h.vertices
  have h₂ := h.edges
  have h₃ := h.groups
  omega

/-- The offset is a normalized price-column dot product with the
residual vector. The common denominator and magnitude bounds grow
by fixed factors of the original bit width, independent of the
number of rows in the dot product. -/
theorem offset_width {X : I.Coord → ℝ} {P D w : Nat}
    (h : ResidualInput X P D w) {step : ℝ} (hstep : RealWidth w step)
    (cuts : List (Finset (Fin (I.n+I.m)))) (j : Fin cuts.length ⊕ Fin I.J) :
    RealWidth (12*(w+1)) ((∑ r, colQ I X cuts j r * (I.A X r - I.rhs r)) / step) := by
  obtain ⟨Q, hQ, hQw, hcol, hcolabs⟩ := column_price h.toColumnInput cuts j
  let R := P*D
  have hR : 0 < R := Nat.mul_pos h.grid_pos h.demand_pos
  have hRw : R ≤ 2^(2*w) := by
    rw [show 2*w = w+w by omega, Nat.pow_add]
    exact Nat.mul_le_mul h.grid_le h.demand_le
  let g := ∑ r, colQ I X cuts j r * (I.A X r - I.rhs r)
  have hg : RealDenom (Q*R) g :=
    RealDenom.sum _ _ (fun r _ => (hcol r).mul (residual_den h r))
  have hgD : Q*R ≤ 2^(5*w+2) := by
    rw [show 5*w+2 = (3*w+2)+(2*w) by omega, Nat.pow_add]
    exact Nat.mul_le_mul hQw hRw
  have hgabs : |g| ≤ (2^(4*w+5) : Nat) := by
    have hm (r : I.Row) : |colQ I X cuts j r * (I.A X r-I.rhs r)| ≤
        (2^(3*w+3) : Nat) := by
      rw [abs_mul, show 3*w+3 = (w+1)+(2*w+2) by omega, Nat.pow_add, Nat.cast_mul]
      exact mul_le_mul (hcolabs r) (residual_abs h r) (abs_nonneg _) (Nat.cast_nonneg _)
    have hs := abs_sum_le_bound (Finset.univ : Finset I.Row)
      (fun r => colQ I X cuts j r * (I.A X r-I.rhs r))
      ((2^(3*w+3):Nat):ℝ) (fun r _ => hm r)
    simp only [Finset.card_univ] at hs
    apply hs.trans
    have hc : (Fintype.card I.Row : ℝ) ≤ (2^(w+2) : Nat) := by
      exact_mod_cast row_card_le h
    calc
      _ ≤ ((2^(w+2) : Nat) : ℝ) * ((2^(3*w+3) : Nat) : ℝ) :=
        mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
      _ = _ := by
        rw [← Nat.cast_mul, ← Nat.pow_add, show (w+2)+(3*w+3) = 4*w+5 by omega]
  obtain ⟨a, ha, he⟩ := hstep
  have hinv : RatWidth w a⁻¹ := ha.inv
  have hi : RealDenom a⁻¹.den step⁻¹ := ⟨a⁻¹, dvd_rfl, by rw [Rat.cast_inv, he]⟩
  have hiabs : |step⁻¹| ≤ (2^w : Nat) := by
    rw [← he, ← Rat.cast_inv]
    exact_mod_cast hinv.abs_le
  have hr := hg.mul hi
  have hrd : 0 < (Q*R)*a⁻¹.den := Nat.mul_pos (Nat.mul_pos hQ hR) (Rat.den_pos _)
  have hrdw : (Q*R)*a⁻¹.den ≤ 2^(6*w+2) := by
    rw [show 6*w+2 = (5*w+2)+w by omega, Nat.pow_add]
    exact Nat.mul_le_mul hgD hinv.2.le
  have hrabs : |g*step⁻¹| ≤ (2^(5*w+5) : Nat) := by
    rw [abs_mul, show 5*w+5 = (4*w+5)+w by omega, Nat.pow_add, Nat.cast_mul]
    exact mul_le_mul hgabs hiabs (abs_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨v, hv, hvreal⟩ := hr
  have hwidth := hv.width hrd (by rw [← hvreal] at hrabs; exact_mod_cast hrabs) hrdw le_rfl
  rw [div_eq_mul_inv]
  exact ⟨v, hwidth.mono (by omega), hvreal⟩

end BlockFlow.Impl.BuildRat
