import Engine.FixedGridApprox
import Engine.GridBracketRobust
import Engine.NonnegativeFraction

/-! A nonnegative fraction on a fixed grid. All data and intermediate
operations are natural words; the two coefficient/flow factors are
multiplied by the algorithm, and not prefabricated in its input code.
A nonnegative parameter keeps both exact and rounded denominators at
least one, permitting a simple uniform additive error estimate. -/

namespace Engine.FixedGridFraction

open GridBracket
abbrev Row := Nat × Nat

def product (S : Nat) (row : Row) : Nat := row.1 * row.2 / S

def term (S lam : Nat) (row : Row) : Nat :=
  let p := product S row
  let denominator := S + lam * p / S
  S * p / denominator

def sum (S lam : Nat) (rows : List Row) : Nat :=
  rows.foldr (fun row r => term S lam row + r) 0

theorem point_add (S a b : Nat) : point S (a + b) = point S a + point S b := by
  simp [point, Nat.cast_add, add_div]

theorem point_self (S : Nat) (hS : 0 < S) : point S S = 1 := by
  simp [point, Nat.ne_of_gt hS]

private theorem point_mul_error (S : Nat) (hS : 0 < S) (a b : Nat) :
    |point S (a * b / S) - point S a * point S b| < 1 / (S : ℝ) := by
  simpa [point, FixedGrid.value, FixedGrid.raw, FixedGrid.mul, FixedGrid.rawMul,
    FixedGrid.normalize, FixedGrid.trunc] using
    FixedGrid.mul_error S hS (a,0) (b,0)

private theorem point_div_error (S : Nat) (hS : 0 < S) (a b : Nat) :
    |point S (S * a / b) - point S a / point S b| < 1 / (S : ℝ) := by
  simpa [point, FixedGrid.value, FixedGrid.raw, FixedGrid.div, FixedGrid.normalize,
    FixedGrid.trunc, FixedGrid.scale, FixedGrid.magnitude] using
    FixedGrid.div_error S hS (a,0) (b,0)

/-- Error of the scaled coefficient/flow product when its two input
coordinates themselves enclose real values. -/
theorem product_error (S : Nat) (hS : 0 < S) (row : Row) {a f ea ef : ℝ}
    (ha : |point S row.1 - a| ≤ ea) (hf : |point S row.2 - f| ≤ ef) :
    |point S (product S row) - a * f| ≤ 1 / (S : ℝ) + ea * ef + |a| * ef + ea * |f| := by
  have ha' : FixedGrid.Approx S (row.1,0) a ea := by
    simpa [FixedGrid.Approx, FixedGrid.value, FixedGrid.raw, point] using ha
  have hf' : FixedGrid.Approx S (row.2,0) f ef := by
    simpa [FixedGrid.Approx, FixedGrid.value, FixedGrid.raw, point] using hf
  simpa [FixedGrid.Approx, FixedGrid.value, FixedGrid.raw, FixedGrid.mul, FixedGrid.rawMul,
    FixedGrid.normalize, FixedGrid.trunc, point, product] using FixedGrid.Approx.mul hS ha' hf'

/-- The input row product is represented with error at most ep. Computing
its scaled fraction costs one product rounding for the parameter and one
rounded division. The total absolute error is bounded by ep plus
(1 + represented product)/S. -/
theorem term_error (S : Nat) (hS : 0 < S) (lam : Nat) (row : Row) {p ep : ℝ}
    (hp : 0 ≤ p) (he : |point S (product S row) - p| ≤ ep) :
    |point S (term S lam row) - NonnegativeFraction.term p (point S lam)| ≤
      ep + (1 + point S (product S row)) / S := by
  let k := product S row
  let v := point S k
  let l := point S lam
  let denominator := S + lam * k / S
  let d := point S denominator
  let D := 1 + l * v
  have hv : 0 ≤ v := point_nonneg _ _
  have hl : 0 ≤ l := point_nonneg _ _
  have hd : 1 ≤ d := by
    change 1 ≤ point S (S + lam * k / S)
    rw [point_add, point_self _ hS]
    linarith [point_nonneg S (lam * k / S)]
  have hD : 1 ≤ D := NonnegativeFraction.denom_ge_one hv hl
  have hden : |d - D| < 1 / (S : ℝ) := by
    change |point S (S + lam * k / S) - (1 + point S lam * point S k)| < _
    rw [point_add, point_self _ hS]
    rw [show 1 + point S (lam * k / S) - (1 + point S lam * point S k) =
      point S (lam * k / S) - point S lam * point S k by ring]
    exact point_mul_error S hS lam k
  have hDpos : 0 < D := by linarith
  have hdpos : 0 < d := by linarith
  have hperturb : |v / d - v / D| ≤ v / S := by
    rw [show v / d - v / D = v * (D - d)/(d * D) by field_simp]
    rw [abs_div, abs_mul, abs_of_nonneg hv, abs_sub_comm D d,
      abs_of_nonneg (mul_nonneg hdpos.le hDpos.le)]
    have hprod : 1 ≤ d * D := by nlinarith
    have h₁ := div_le_self (mul_nonneg hv (abs_nonneg (d - D))) hprod
    have h₂ := mul_le_mul_of_nonneg_left hden.le hv
    calc
      _ ≤ v * |d - D| := h₁
      _ ≤ v * (1 / (S : ℝ)) := h₂
      _ = v / S := by ring
  have hdiv : |point S (term S lam row) - v / d| < 1 / (S : ℝ) :=
    point_div_error S hS k denominator
  have hdata : |v / D - NonnegativeFraction.term p l| ≤ ep :=
    (NonnegativeFraction.term_data_lip hv hp hl).trans he
  have hc : |point S (term S lam row) - v / D| ≤ 1 / (S : ℝ) + v / S :=
    (abs_sub_le _ (v / d) _).trans (add_le_add hdiv.le hperturb)
  have ht := (abs_sub_le (point S (term S lam row)) (v / D) (NonnegativeFraction.term p l)).trans
    (add_le_add hc hdata)
  change |point S (term S lam row) - NonnegativeFraction.term p l| ≤ ep + (1 + v)/S
  rw [add_div]
  linarith

/-- A common bound on the represented products enables one uniform
per-term error. -/
def RowApprox (S : Nat) (ep M : ℝ) (row : Row) (p : ℝ) : Prop :=
  0 ≤ p ∧ |point S (product S row) - p| ≤ ep ∧ point S (product S row) ≤ M

theorem uniform_term_error (S : Nat) (hS : 0 < S) (lam : Nat) (row : Row)
    {p ep M : ℝ} (h : RowApprox S ep M row p) :
    |point S (term S lam row) - NonnegativeFraction.term p (point S lam)| ≤
      ep + (1 + M)/S := by
  have h₁ := term_error S hS lam row h.1 h.2.1
  exact h₁.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (add_le_add le_rfl h.2.2) (Nat.cast_nonneg _)))

/-- Exact addition of common-grid numerators accumulates only the errors
of the individual observations. -/
theorem sum_error (S : Nat) (hS : 0 < S) (lam : Nat)
    {rows : List Row} {ps : List ℝ} {ep M : ℝ}
    (h : List.Forall₂ (RowApprox S ep M) rows ps) :
    |point S (sum S lam rows) - NonnegativeFraction.sum ps (point S lam)| ≤
      (rows.length : ℝ) * (ep + (1 + M)/S) := by
  induction h with
  | nil => simp [sum, NonnegativeFraction.sum, point]
  | @cons row p rows ps hrow hrest ih =>
    change |point S (term S lam row + sum S lam rows) -
      (NonnegativeFraction.term p (point S lam) + NonnegativeFraction.sum ps (point S lam))| ≤
      (↑(rows.length + 1) : ℝ) * (ep + (1 + M)/S)
    rw [point_add]
    have he := uniform_term_error S hS lam row hrow
    rw [show point S (term S lam row) + point S (sum S lam rows) -
      (NonnegativeFraction.term p (point S lam) + NonnegativeFraction.sum ps (point S lam)) =
      (point S (term S lam row) - NonnegativeFraction.term p (point S lam)) +
      (point S (sum S lam rows) - NonnegativeFraction.sum ps (point S lam)) by ring]
    have ht := (abs_add_le _ _).trans (add_le_add he ih)
    push_cast
    linarith

end Engine.FixedGridFraction
