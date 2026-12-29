import BlockFlow.Gen.RealRationalWidth
import BlockFlow.Ipm.Saddle

/-! Per-column denominators for the saddle matrix. The split-cut
normalization divides a single shared-grid boundary mass. The load
normalization divides one shared-grid load. Both denominators
remain common to the whole resulting column. -/

namespace BlockFlow.Impl.BuildRat
open BlockFlow.Gen BlockFlow.Ipm.Saddle BlockFlow.Ipm.PriceRep Finset

variable {I : BlockInstance}

/-- Common-grid input bounds for the three primal coordinate families.
In the reduced singleton instance the load incidence coefficients
are exactly one. -/
structure ColumnInput (X : I.Coord → ℝ) (P w : Nat) : Prop where
  grid_pos : 0 < P
  grid_le : P ≤ 2 ^ w
  edges : I.m ≤ 2 ^ w
  den : ∀ c, RealDenom P (X c)
  magnitude : ∀ c, |X c| ≤ (2 ^ w : Nat)
  coeff : ∀ e, I.coeff e = 1

theorem abs_sum_le_bound {ι : Type} (s : Finset ι) (f : ι → ℝ) (v : ℝ)
    (h : ∀ i ∈ s, |f i| ≤ v) :
    |∑ i ∈ s, f i| ≤ (s.card : ℝ)*v := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ s, v := Finset.sum_le_sum h
    _ = _ := by simp

private theorem split_den {X : I.Coord → ℝ} {P w : Nat} (h : ColumnInput X P w)
    (e : Fin (I.m + I.m)) : RealDenom P (splitWeights I X e) := by
  refine Fin.addCases (fun e => ?_) (fun e => ?_) e
  · simpa [splitWeights, BlockInstance.flowOf] using h.den (.inl e)
  · simpa only [splitWeights, Fin.addCases_right, BlockInstance.slackOf] using h.den (.inr (.inl e))

private theorem split_abs {X : I.Coord → ℝ} {P w : Nat} (h : ColumnInput X P w)
    (e : Fin (I.m + I.m)) : |splitWeights I X e| ≤ (2^w : Nat) := by
  refine Fin.addCases (fun e => ?_) (fun e => ?_) e
  · simpa [splitWeights, BlockInstance.flowOf] using h.magnitude (.inl e)
  · simpa only [splitWeights, Fin.addCases_right, BlockInstance.slackOf] using h.magnitude (.inr (.inl e))

private theorem boundary_den {X : I.Coord → ℝ} {P w : Nat} (h : ColumnInput X P w)
    (s : Finset (Fin (I.n + I.m))) :
    RealDenom P ((splitGraph I.G).boundary (splitWeights I X) s) := by
  unfold Digraph.boundary
  apply RealDenom.sum
  intro e _
  split
  · exact split_den h e
  · exact RealDenom.zero P

private theorem boundary_abs {X : I.Coord → ℝ} {P w : Nat} (h : ColumnInput X P w)
    (s : Finset (Fin (I.n + I.m))) :
    |(splitGraph I.G).boundary (splitWeights I X) s| ≤ (2^(2*w+1) : Nat) := by
  unfold Digraph.boundary
  have ha := abs_sum_le_bound (Finset.univ : Finset (Fin (I.m + I.m)))
    (fun e => if (splitGraph I.G).Crosses s e then splitWeights I X e else 0)
    ((2^w : Nat) : ℝ) (fun e _ => by
      split
      · exact split_abs h e
      · simp)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add] at ha
  apply ha.trans
  rw [show 2*w+1 = w+w+1 by omega, Nat.pow_succ, Nat.pow_add, Nat.cast_mul, Nat.cast_mul]
  have hm : (I.m : ℝ) ≤ (2^w : Nat) := by exact_mod_cast h.edges
  calc
    _ ≤ (↑(2^w : Nat) + ↑(2^w : Nat)) * (↑(2^w : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_right (add_le_add hm hm) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem load_den {X : I.Coord → ℝ} {P w : Nat} (h : ColumnInput X P w)
    (j : Fin I.J) : RealDenom P (4 * I.loadOf X j) := by
  simpa [BlockInstance.loadOf] using (RealDenom.natCast 4 1).mul (h.den (.inr (.inr j)))

private theorem load_abs {X : I.Coord → ℝ} {P w : Nat} (h : ColumnInput X P w)
    (j : Fin I.J) : |4 * I.loadOf X j| ≤ (2^(w+2) : Nat) := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), Nat.pow_add, Nat.cast_mul]
  have hm := h.magnitude (.inr (.inr j))
  change |I.loadOf X j| ≤ _ at hm
  rw [show ((2^2 : Nat) : ℝ) = 4 by norm_num, mul_comm _ (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

/-- A complete price column has one common denominator of logarithmic
width. All of its values have magnitude at most twice the common
primal-grid denominator, including a zero normalization. -/
theorem column_price {X : I.Coord → ℝ} {P w : Nat} (h : ColumnInput X P w)
    (cuts : List (Finset (Fin (I.n + I.m)))) (j : Fin cuts.length ⊕ Fin I.J) :
    ∃ D : Nat, 0 < D ∧ D ≤ 2^(3*w+2) ∧
      (∀ r, RealDenom D (colQ I X cuts j r)) ∧
      ∀ r, |colQ I X cuts j r| ≤ (2^(w+1) : Nat) := by
  rcases j with k | j
  · let B := (splitGraph I.G).boundary (splitWeights I X) (cuts.get k)
    have hg : RealDenom P B := boundary_den h _
    obtain ⟨D, hd, hdw, hq⟩ := hg.inverse_bounded h.grid_pos h.grid_le (boundary_abs h _)
    have hb := hg.abs_inv_le h.grid_pos
    have hpow : D ≤ 2^(3*w+2) :=
      hdw.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hp (u : Fin (I.n + I.m)) : RealDenom D (ind I (cuts.get k) u / B) := by
      unfold ind
      split
      · simpa [one_div] using hq
      · simp [RealDenom.zero]
    have ha (u : Fin (I.n + I.m)) : |ind I (cuts.get k) u / B| ≤ (P : ℝ) := by
      unfold ind
      split
      · simpa [one_div] using hb
      · simp
    refine ⟨D, hd, hpow, ?_, ?_⟩
    · intro r
      rcases r with v | e | j
      · exact hp _
      · exact (hp _).sub (hp _)
      · exact RealDenom.zero D
    · intro r
      have hm : (P : ℝ) ≤ (2^w : Nat) := by exact_mod_cast h.grid_le
      rw [Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      rcases r with v | e | j
      · have h := ha (Fin.castAdd I.m v)
        change |ind I (cuts.get k) (Fin.castAdd I.m v) / B| ≤ _
        linarith
      · have h₁ := ha (Fin.natAdd I.n e)
        have h₂ := ha (Fin.castAdd I.m (I.G.head e))
        change |ind I (cuts.get k) (Fin.natAdd I.n e) / B -
          ind I (cuts.get k) (Fin.castAdd I.m (I.G.head e)) / B| ≤ _
        have hh := abs_add_le (ind I (cuts.get k) (Fin.natAdd I.n e) / B)
          (-(ind I (cuts.get k) (Fin.castAdd I.m (I.G.head e)) / B))
        rw [abs_neg, ← sub_eq_add_neg] at hh
        linarith
      · change |(0 : ℝ)| ≤ _; simp
  · let B := 4 * I.loadOf X j
    have hg : RealDenom P B := load_den h j
    obtain ⟨D, hd, hdw, hq⟩ := hg.inverse_bounded h.grid_pos h.grid_le (load_abs h j)
    have hb := hg.abs_inv_le h.grid_pos
    refine ⟨D, hd, hdw.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_, ?_⟩
    · intro r
      rcases r with v | e | j'
      · exact RealDenom.zero D
      · exact RealDenom.zero D
      · change RealDenom D (if j' = j then 1/B else 0)
        split
        · simpa [one_div] using hq
        · exact RealDenom.zero D
    · intro r
      have hm : (P : ℝ) ≤ (2^w : Nat) := by exact_mod_cast h.grid_le
      rw [Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
      rcases r with v | e | j'
      · change |(0 : ℝ)| ≤ _; simp
      · change |(0 : ℝ)| ≤ _; simp
      · change |if j' = j then (1/B : ℝ) else 0| ≤ _
        split
        · rw [one_div]; linarith
        · simp

/-- The transpose uses only signed sums and the integral incidence
coefficient. It preserves a column's denominator. -/
theorem AT_den {X : I.Coord → ℝ} {P w D : Nat} (h : ColumnInput X P w)
    (v : I.Row → ℝ) (hv : ∀ r, RealDenom D (v r)) (c : I.Coord) :
    RealDenom D (I.AT v c) := by
  rcases c with e | e | j
  · simp only [BlockInstance.AT, h.coeff, one_mul]
    exact (((hv _).sub (hv _)).add (hv _)).sub (hv _)
  · exact hv _
  · exact hv _

/-- Every coordinate in one matrix column has the same finite
denominator, bounded by a fixed multiple of input bit width. -/
theorem matrix_den {X : I.Coord → ℝ} {P w : Nat} (h : ColumnInput X P w)
    (cuts : List (Finset (Fin (I.n + I.m)))) (j : Fin cuts.length ⊕ Fin I.J) :
    ∃ D : Nat, 0 < D ∧ D ≤ 2^(4*w+2) ∧
      ∀ c, RealDenom D (X c * I.AT (colQ I X cuts j) c) := by
  obtain ⟨D, hd, hw, hcol, _⟩ := column_price h cuts j
  refine ⟨P*D, Nat.mul_pos h.grid_pos hd, ?_, fun c => (h.den c).mul (AT_den h _ hcol c)⟩
  rw [show 4*w+2 = w+(3*w+2) by omega, Nat.pow_add]
  exact Nat.mul_le_mul h.grid_le hw

end BlockFlow.Impl.BuildRat
