import Engine.FixedGridDot

/-! Absolute error of the exact signed and weighted row reductions.
Each tuple contains three rounded values. The product errors are
bounded at the data level, then summed without any term rounding. -/

namespace Engine.FixedGrid.Dot

abbrev RealRow := ℝ × ℝ × ℝ

noncomputable def realRowDot (r : RealRow) : ℝ := r.1 * r.2.2
noncomputable def realRowWeight (r : RealRow) : ℝ := |r.1| * (1 + |r.2.1|)

noncomputable def dotValue (S : Nat) (z : Totals) : ℝ := raw z.1 / (S : ℝ) ^ 2
noncomputable def weightValue (S : Nat) (z : Totals) : ℝ := (z.2 : ℝ) / (S : ℝ) ^ 2

/-- Interpret the exact integer accumulators on the squared grid. -/
theorem dotValue_eq {S : Nat} (hS : 0 < S) (rows : List Row) :
    dotValue S (totals S rows) = (rows.map (fun r => value S r.1 * value S r.2.2)).sum := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  rw [dotValue,rawDot_real hS]
  field_simp

theorem weightValue_eq {S : Nat} (hS : 0 < S) (rows : List Row) :
    weightValue S (totals S rows) =
      (rows.map (fun r => |value S r.1| * (1 + |value S r.2.1|))).sum := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  rw [weightValue,weight_real hS]
  field_simp

/-- The common absolute data error of a product, without arithmetic
rounding. -/
theorem product_error {a b u v e M N : ℝ} (ha : |u - a| ≤ e) (hb : |v - b| ≤ e)
    (hM : |a| ≤ M) (hN : |b| ≤ N) : |u * v - a * b| ≤ e * e + M * e + e * N := by
  have he := (abs_nonneg _).trans ha
  rw [show u * v - a * b = (u - a) * (v - b) + a * (v - b) + (u - a) * b by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  exact add_le_add (add_le_add (mul_le_mul ha hb (abs_nonneg _) he)
    (mul_le_mul hM hb (abs_nonneg _) ((abs_nonneg _).trans hM)))
    (mul_le_mul ha hN (abs_nonneg _) he)

/-- Uniform error and magnitude bounds on each represented sparse row. -/
structure ApproxRow (S : Nat) (e M : ℝ) (x : Row) (r : RealRow) : Prop where
  coeff : |value S x.1 - r.1| ≤ e
  current : |value S x.2.1 - r.2.1| ≤ e
  observed : |value S x.2.2 - r.2.2| ≤ e
  coeff_bound : |r.1| ≤ M
  current_bound : |r.2.1| ≤ M
  observed_bound : |r.2.2| ≤ M

theorem ApproxRow.dot_error {S : Nat} {e M : ℝ} {x : Row} {r : RealRow}
    (h : ApproxRow S e M x r) :
    |value S x.1 * value S x.2.2 - realRowDot r| ≤ e * e + 2 * M * e := by
  unfold realRowDot
  apply (product_error h.coeff h.observed h.coeff_bound h.observed_bound).trans_eq
  ring

theorem ApproxRow.weight_error {S : Nat} {e M : ℝ} {x : Row} {r : RealRow}
    (h : ApproxRow S e M x r) :
    |(|value S x.1| * (1 + |value S x.2.1|) - realRowWeight r)| ≤ e * e + (1 + 2 * M) * e := by
  have ha := (abs_abs_sub_abs_le_abs_sub _ _).trans h.coeff
  have hb := (abs_abs_sub_abs_le_abs_sub _ _).trans h.current
  have hA : |(|r.1|)| ≤ M := by simpa using h.coeff_bound
  have hB : |(1 + |r.2.1|)| ≤ 1 + M := by
    rw [abs_of_nonneg (by positivity)]
    linarith [h.current_bound]
  have hc : |1 + |value S x.2.1| - (1 + |r.2.1|)| ≤ e := by
    simpa only [add_sub_add_left_eq_sub] using hb
  unfold realRowWeight
  apply (product_error ha hc hA hB).trans_eq
  ring

/-- Both sparse reductions accumulate the uniform row errors, with
no additional arithmetic truncation in either accumulator. -/
theorem totals_approx {S : Nat} (hS : 0 < S) {rows : List Row} {rs : List RealRow} {e M : ℝ}
    (h : List.Forall₂ (ApproxRow S e M) rows rs) :
    |dotValue S (totals S rows) - (rs.map realRowDot).sum| ≤
      (rows.length : ℝ) * (e * e + 2 * M * e) ∧
      |weightValue S (totals S rows) - (rs.map realRowWeight).sum| ≤
        (rows.length : ℝ) * (e * e + (1 + 2 * M) * e) := by
  rw [dotValue_eq hS,weightValue_eq hS]
  induction h with
  | nil => simp
  | @cons row r rows rs hr hrest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor
    · rw [show value S row.1 * value S row.2.2 + _ - (realRowDot r + _) =
        (value S row.1 * value S row.2.2 - realRowDot r) +
        ((rows.map (fun x => value S x.1 * value S x.2.2)).sum - (rs.map realRowDot).sum) by ring]
      exact ((abs_add_le _ _).trans (add_le_add hr.dot_error ih.1)).trans_eq (by ring)
    · rw [show |value S row.1| * (1 + |value S row.2.1|) + _ - (realRowWeight r + _) =
        (|value S row.1| * (1 + |value S row.2.1|) - realRowWeight r) +
        ((rows.map (fun x => |value S x.1| * (1 + |value S x.2.1|))).sum -
          (rs.map realRowWeight).sum) by ring]
      exact ((abs_add_le _ _).trans (add_le_add hr.weight_error ih.2)).trans_eq (by ring)

end Engine.FixedGrid.Dot
