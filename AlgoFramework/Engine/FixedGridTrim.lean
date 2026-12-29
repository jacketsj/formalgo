import Engine.FixedGridFraction

/-! Bounded approximate trimming of a nonnegative fraction sum on a
fixed grid. A grid load encloses the mathematical load from above.
The interior comparison target leaves explicit room for input and
arithmetic error, as well as the final integer bisection width. -/

namespace Engine.FixedGridTrim

open GridBracket FixedGridFraction

/-- Divide the cardinality by the grid load and round the resulting
parameter down to a grid index. All factors are finite natural words. -/
def upperIndex (S k Z : Nat) : Nat := S * S * k / Z

theorem upperIndex_error (S k Z : Nat) (hS : 0 < S) (hZ : 0 < Z) :
    let cap := (k : ℝ) / point S Z
    point S (upperIndex S k Z) ≤ cap ∧
      cap - point S (upperIndex S k Z) < 1 / (S : ℝ) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hz : (0 : ℝ) < Z := by exact_mod_cast hZ
  let a := S * S * k
  have hcap : (k : ℝ) / point S Z = ((a : ℝ) / Z) / S := by
    unfold point a
    push_cast
    field_simp
  have hdiff : (k : ℝ) / point S Z - point S (upperIndex S k Z) =
      ((↑(a % Z : Nat) : ℝ) / Z) / S := by
    rw [hcap]
    change ((a : ℝ) / Z) / S - (↑(a / Z : Nat) : ℝ) / S = _
    rw [← sub_div, FixedGrid.natDiv_remainder a Z hZ]
  constructor
  · have hnon : 0 ≤ ((↑(a % Z : Nat) : ℝ) / Z) / S :=
      div_nonneg (div_nonneg (Nat.cast_nonneg _) hz.le) hs.le
    linarith
  · rw [hdiff]
    apply div_lt_div_of_pos_right _ hs
    exact (div_lt_one hz).mpr (by exact_mod_cast Nat.mod_lt a hZ)

/-- The target is 5 / 2 of the grid load. Ties are accepted, and the
comparison uses exact natural multiplication and order. -/
def accept (S Z : Nat) (rows : List Row) (i : Nat) : Bool :=
  decide (2 * FixedGridFraction.sum S i rows ≤ 5 * Z)

theorem accept_iff (S Z : Nat) (hS : 0 < S) (rows : List Row) (i : Nat) :
    accept S Z rows i = true ↔
      point S (FixedGridFraction.sum S i rows) ≤ (5 / 2 : ℝ) * point S Z := by
  let k := FixedGridFraction.sum S i rows
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  change decide (2 * k ≤ 5 * Z) = true ↔ (k : ℝ) / S ≤ (5 / 2 : ℝ) * ((Z : ℝ) / S)
  rw [show (5 / 2 : ℝ) * ((Z : ℝ) / S) = ((5 / 2 : ℝ) * Z) / S by ring]
  rw [decide_eq_true_eq]
  have hc : 2 * k ≤ 5 * Z ↔ (2 : ℝ) * k ≤ 5 * (Z : ℝ) := by exact_mod_cast Iff.rfl
  rw [hc, div_le_div_iff_of_pos_right hs]
  constructor <;> intro h <;> linarith

theorem accept_tie (S Z : Nat) (rows : List Row) (i : Nat)
    (h : 2 * FixedGridFraction.sum S i rows = 5 * Z) : accept S Z rows i = true := by
  simp [accept, h]

def chooseIndex (S Z nb : Nat) (rows : List Row) : Nat :=
  search (accept S Z rows) (upperIndex S rows.length Z) nb

theorem choose_zero (S Z nb : Nat) (rows : List Row) (h : accept S Z rows 0 = true) :
    chooseIndex S Z nb rows = 0 := by simp [chooseIndex, search, h]

private theorem true_nonneg {S : Nat} {ep M : ℝ} {rows : List Row} {ps : List ℝ}
    (h : List.Forall₂ (RowApprox S ep M) rows ps) : ∀ p ∈ ps, 0 ≤ p := by
  induction h with
  | nil => simp
  | cons hrow hrest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hrow.1
    · exact ih p hp

/-- The bounded approximate trimming contract. The grid load is no more
than 10% above the true load. The sum-estimation error, grid spacing
times the Lipschitz constant, and exact bisection width contribution are
each at most one eighth of the true load. The chosen multiplier satisfies
the cap and upper target, with a lower target whenever it is nonzero. -/
theorem choose_good (S Z nb : Nat) {rows : List Row} {ps : List ℝ} {ep M z : ℝ}
    (hS : 0 < S) (hz : 0 < z)
    (hzUpper : z ≤ point S Z) (hzNear : point S Z ≤ (11 / 10 : ℝ) * z)
    (hrows : List.Forall₂ (RowApprox S ep M) rows ps)
    (hError : (rows.length : ℝ) * (ep + (1 + M) / S) ≤ z / 8)
    (hGrid : ps.sum ^ 2 / (S : ℝ) ≤ z / 8)
    (hDepth : ps.sum ^ 2 * ((rows.length : ℝ) / z) / 2 ^ nb ≤ z / 8) :
    let lam := point S (chooseIndex S Z nb rows)
    0 ≤ lam ∧ lam * z ≤ rows.length ∧
      (0 < lam → 2 * z ≤ NonnegativeFraction.sum ps lam) ∧
      NonnegativeFraction.sum ps lam ≤ 3 * z := by
  let zplus := point S Z
  have hzplus : 0 < zplus := hz.trans_le hzUpper
  have hZ : 0 < Z := by
    by_contra h
    have he : Z = 0 := by omega
    simp [zplus, point, he] at hzplus
  let hi := upperIndex S rows.length Z
  let L := ps.sum ^ 2
  let E := (rows.length : ℝ) * (ep + (1 + M) / S)
  let target := (5 / 2 : ℝ) * zplus
  let f := NonnegativeFraction.sum ps
  have hL : 0 ≤ L := sq_nonneg _
  have hps := true_nonneg hrows
  have hu := upperIndex_error S rows.length Z hS hZ
  have hcap : point S hi ≤ (rows.length : ℝ) / zplus := hu.1
  have hcapError : (rows.length : ℝ) / zplus - point S hi < 1 / (S : ℝ) := hu.2
  have htrueCap : f ((rows.length : ℝ) / zplus) ≤ zplus := by
    rw [hrows.length_eq]
    exact NonnegativeFraction.sum_at_cap ps hps hzplus
  have hphiHi : f (point S hi) ≤ zplus + L / S := by
    have hl := NonnegativeFraction.sum_lipschitz ps hps (point_nonneg S hi)
      (div_nonneg (Nat.cast_nonneg rows.length) hzplus.le)
    change |f (point S hi) - f ((rows.length : ℝ) / zplus)| ≤
      L * |point S hi - (rows.length : ℝ) / zplus| at hl
    rw [abs_sub_comm (point S hi) ((rows.length : ℝ) / zplus),
      abs_of_nonneg (sub_nonneg.mpr hcap)] at hl
    have hg : L * ((rows.length : ℝ) / zplus - point S hi) ≤ L * (1 / (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hcapError.le hL
    have hgap := (le_abs_self _).trans (hl.trans hg)
    have he : L * (1 / (S : ℝ)) = L / S := by ring
    rw [he] at hgap
    linarith
  have hEstimateHi := (abs_le.mp (sum_error S hS hi hrows)).2
  have hhi : accept S Z rows hi = true := by
    apply (accept_iff S Z hS rows hi).mpr
    change point S (FixedGridFraction.sum S hi rows) ≤ target
    change point S (FixedGridFraction.sum S hi rows) - f (point S hi) ≤ E at hEstimateHi
    change E ≤ z / 8 at hError
    change L / S ≤ z / 8 at hGrid
    change z ≤ zplus at hzUpper
    unfold target
    linarith
  have accepted : ∀ i ≤ hi, accept S Z rows i = true → f (point S i) ≤ target + E := by
    intro i _ ha
    have ht := (accept_iff S Z hS rows i).mp ha
    have he := (abs_le.mp (sum_error S hS i hrows)).1
    change point S (FixedGridFraction.sum S i rows) ≤ target at ht
    change -E ≤ point S (FixedGridFraction.sum S i rows) - f (point S i) at he
    linarith
  have rejected : ∀ i ≤ hi, accept S Z rows i = false → target - E ≤ f (point S i) := by
    intro i _ hf
    have ht : ¬ point S (FixedGridFraction.sum S i rows) ≤ target := by
      intro h
      have ht := (accept_iff S Z hS rows i).mpr h
      rw [hf] at ht
      contradiction
    have he := (abs_le.mp (sum_error S hS i hrows)).2
    change point S (FixedGridFraction.sum S i rows) - f (point S i) ≤ E at he
    linarith [lt_of_not_ge ht]
  have hlip : ∀ i j : Nat, i ≤ j → j ≤ hi →
      f (point S i) - f (point S j) ≤ L * (point S j - point S i) := by
    intro i j h _
    have hl := NonnegativeFraction.sum_lipschitz ps hps (point_nonneg S i) (point_nonneg S j)
    change |f (point S i) - f (point S j)| ≤ L * |point S i - point S j| at hl
    rw [abs_sub_comm (point S i) (point S j),
      abs_of_nonneg (sub_nonneg.mpr (point_mono S h))] at hl
    exact (le_abs_self _).trans hl
  have hcapTrue : point S hi ≤ (rows.length : ℝ) / z :=
    hcap.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hz hzUpper)
  have hwidth : L * ((((hi : ℝ) / 2 ^ nb) + 1) / S) ≤ z / 4 := by
    have hpoint : ((hi : ℝ) / 2 ^ nb+1) / S = point S hi/ 2 ^ nb + 1 / S := by
      unfold point
      ring
    rw [hpoint]
    have hdiv := div_le_div_of_nonneg_right hcapTrue (show 0 ≤ (2 : ℝ)^nb by positivity)
    have hh := mul_le_mul_of_nonneg_left (add_le_add hdiv (le_refl (1 / (S : ℝ)))) hL
    apply hh.trans
    rw [show L * ((rows.length : ℝ) / z/ 2 ^ nb + 1 / S) =
      L * ((rows.length : ℝ) / z) / 2 ^ nb + L / S by ring]
    change L * ((rows.length : ℝ) / z) / 2 ^ nb ≤ z / 8 at hDepth
    change L / S ≤ z / 8 at hGrid
    linarith
  have hpHi : target + E ≤ 3 * z := by
    change E ≤ z / 8 at hError
    change zplus ≤ (11 / 10 : ℝ) * z at hzNear
    unfold target
    linarith
  have hpLo : 2 * z ≤ target - E - L * ((((hi : ℝ) / 2 ^ nb) + 1) / S) := by
    change E ≤ z / 8 at hError
    change z ≤ zplus at hzUpper
    unfold target
    linarith
  have hgood := robust_search (accept S Z rows) S hi nb hS f target E L
    (2 * z) (3 * z) hL hhi accepted rejected hlip hpHi hpLo
  let i := chooseIndex S Z nb rows
  have himem : i ≤ hi := hgood.1
  refine ⟨point_nonneg S i, ?_, ?_, hgood.2.1⟩
  · have hpoint := (point_mono S himem).trans hcapTrue
    exact (le_div_iff₀ hz).mp hpoint
  · intro hlam
    change 0 < point S i at hlam
    have hi' : 0 < i := by
      by_contra hh
      have he : i = 0 := by omega
      simp [point, he] at hlam
    exact hgood.2.2 hi'

end Engine.FixedGridTrim
