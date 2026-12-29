import Engine.FixedGridError
import Engine.Algorithm

/-! Exact signed integer accumulation of a sparse scalar product and a
weighted absolute row sum. A row carries a coefficient, its current
value for the rate, and its response value for the scalar product.
Only the supported rows need be visited. No per-term rounding is
performed, and the two accumulators use a constant number of words. -/

namespace Engine.FixedGrid.Dot

/-- Coefficient, current value, and observed value. -/
abbrev Row := Parts × Parts × Parts
abbrev Totals := Parts × Nat
abbrev Input := Nat × List Row

def rowDot (r : Row) : Parts := rawMul r.1 r.2.2

def rowWeight (S : Nat) (r : Row) : Nat :=
  magnitude (normalize r.1) * (S + magnitude (normalize r.2.1))

def step (S : Nat) (acc : Totals) (r : Row) : Totals :=
  let q := rowDot r
  ((acc.1.1 + q.1,acc.1.2 + q.2),acc.2 + rowWeight S r)

def rawTotals (S : Nat) (rows : List Row) : Totals := rows.foldl (step S) ((0,0),0)

def totals (S : Nat) (rows : List Row) : Totals :=
  let z := rawTotals S rows
  (normalize z.1,z.2)

theorem fold_raw (S : Nat) (rows : List Row) (acc : Totals) :
    raw (rows.foldl (step S) acc).1 = raw acc.1 +
      (rows.map (fun r => raw r.1 * raw r.2.2)).sum := by
  induction rows generalizing acc with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    have h : raw (step S acc r).1 = raw acc.1 + raw (rowDot r) := by
      unfold step raw
      push_cast
      ring
    rw [h,rowDot,raw_rawMul]
    ring

theorem fold_weight (S : Nat) (rows : List Row) (acc : Totals) :
    (rows.foldl (step S) acc).2 = acc.2 + (rows.map (rowWeight S)).sum := by
  induction rows generalizing acc with
  | nil => simp
  | cons r rs ih => simp [ih,step,Nat.add_assoc]

theorem totals_raw (S : Nat) (rows : List Row) :
    raw (totals S rows).1 = (rows.map (fun r => raw r.1 * raw r.2.2)).sum := by
  unfold totals
  rw [raw_normalize,rawTotals,fold_raw]
  simp [raw]

theorem totals_weight (S : Nat) (rows : List Row) :
    (totals S rows).2 = (rows.map (rowWeight S)).sum := by simp [totals,rawTotals,fold_weight]

theorem totals_canonical (S : Nat) (rows : List Row) : canonical (totals S rows).1 :=
  normalize_canonical _

private theorem raw_scaled (S : Nat) (hS : 0 < S) (p : Parts) :
    raw p = (S : ℝ) * value S p := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
  unfold value
  field_simp

theorem rawDot_real {S : Nat} (hS : 0 < S) (rows : List Row) :
    raw (totals S rows).1 =
      (S : ℝ) ^ 2 * (rows.map (fun r => value S r.1 * value S r.2.2)).sum := by
  rw [totals_raw]
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,raw_scaled S hS r.1,raw_scaled S hS r.2.2]
    ring

theorem weight_real {S : Nat} (hS : 0 < S) (rows : List Row) :
    ((totals S rows).2 : ℝ) = (S : ℝ) ^ 2 * (rows.map
      (fun r => |value S r.1| * (1 + |value S r.2.1|))).sum := by
  rw [totals_weight]
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    rw [ih]
    unfold rowWeight
    push_cast
    rw [magnitude_eq_abs _ (normalize_canonical r.1),raw_normalize,
      magnitude_eq_abs _ (normalize_canonical r.2.1),raw_normalize,
      raw_scaled S hS r.1,raw_scaled S hS r.2.1,abs_mul,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg S)]
    ring

/-- Convert the exact integer dot product to the common grid using one
final quotient, regardless of list length. -/
def dot (S : Nat) (rows : List Row) : Parts := trunc S (totals S rows).1

theorem dot_error {S : Nat} (hS : 0 < S) (rows : List Row) :
    |value S (dot S rows) - (rows.map (fun r => value S r.1 * value S r.2.2)).sum| <
      1 / (S : ℝ) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have h := trunc_error (totals S rows).1 S (totals_canonical S rows) hS
  rw [rawDot_real hS] at h
  have he : (S : ℝ) ^ 2 * (rows.map (fun r => value S r.1 * value S r.2.2)).sum / S =
      S * (rows.map (fun r => value S r.1 * value S r.2.2)).sum := by field_simp
  rw [he] at h
  have heq : value S (dot S rows) - (rows.map (fun r => value S r.1 * value S r.2.2)).sum =
      (raw (trunc S (totals S rows).1) - (S : ℝ) *
        (rows.map (fun r => value S r.1 * value S r.2.2)).sum) / S := by
    unfold dot value
    field_simp
  rw [heq, abs_div, abs_of_pos hs]
  exact div_lt_div_of_pos_right h hs

end Engine.FixedGrid.Dot
