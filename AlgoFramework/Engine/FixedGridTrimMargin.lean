import Engine.FixedGridTrim

/-! The acceptance threshold of the rounded trim leaves a strict margin
in the upper mathematical load contract. The accepted endpoint property
is independent of the precision of the final bracket width. -/

namespace Engine.FixedGridTrim

open GridBracket FixedGridFraction

/-- Every accepted endpoint has true fraction sum bounded by the
comparison target plus the uniform estimation error. -/
theorem accepted_upper (S Z : Nat) {rows : List Row} {ps : List ℝ} {ep M z : ℝ}
    (hS : 0 < S) (hzNear : point S Z ≤ (11 / 10 : ℝ) * z)
    (hrows : List.Forall₂ (RowApprox S ep M) rows ps)
    (hError : (rows.length : ℝ) * (ep + (1 + M) / S) ≤ z / 8)
    {i : Nat} (ha : accept S Z rows i = true) :
    NonnegativeFraction.sum ps (point S i) ≤ (23 / 8 : ℝ) * z := by
  have hcmp := (accept_iff S Z hS rows i).mp ha
  have he := (abs_le.mp (sum_error S hS i hrows)).1
  linarith

/-- The safely rounded maximum index is accepted. -/
theorem upper_accepted (S Z : Nat) {rows : List Row} {ps : List ℝ} {ep M z : ℝ}
    (hS : 0 < S) (hz : 0 < z) (hzUpper : z ≤ point S Z)
    (hrows : List.Forall₂ (RowApprox S ep M) rows ps)
    (hError : (rows.length : ℝ) * (ep + (1 + M) / S) ≤ z / 8)
    (hGrid : ps.sum ^ 2 / (S : ℝ) ≤ z / 8) :
    accept S Z rows (upperIndex S rows.length Z) = true := by
  let zplus := point S Z
  have hzplus : 0 < zplus := hz.trans_le hzUpper
  have hZ : 0 < Z := by
    by_contra! hh
    have he : Z = 0 := by omega
    simp [zplus, point, he] at hzplus
  have hps : ∀ p ∈ ps, 0 ≤ p := by
    clear hError hGrid
    induction hrows with
    | nil => simp
    | cons hrow _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hrow.1
      · exact ih p hp
  let hi := upperIndex S rows.length Z
  let L := ps.sum ^ 2
  have hu := upperIndex_error S rows.length Z hS hZ
  have hcap : point S hi ≤ (rows.length : ℝ) / zplus := hu.1
  have hcapError : (rows.length : ℝ) / zplus - point S hi < 1 / (S : ℝ) := hu.2
  have htrue : NonnegativeFraction.sum ps ((rows.length : ℝ) / zplus) ≤ zplus := by
    rw [hrows.length_eq]
    exact NonnegativeFraction.sum_at_cap ps hps hzplus
  have hlip := NonnegativeFraction.sum_lipschitz ps hps (point_nonneg S hi)
    (show 0 ≤ (rows.length : ℝ) / zplus from div_nonneg (Nat.cast_nonneg _) hzplus.le)
  rw [abs_sub_comm (point S hi), abs_of_nonneg (sub_nonneg.mpr hcap)] at hlip
  have hdiff : NonnegativeFraction.sum ps (point S hi) -
      NonnegativeFraction.sum ps ((rows.length : ℝ) / zplus) ≤ L / S := by
    have hg := (le_abs_self _).trans (hlip.trans
      (mul_le_mul_of_nonneg_left hcapError.le (sq_nonneg _)))
    change _ ≤ L * (1 / (S : ℝ)) at hg
    rwa [show L * (1 / (S : ℝ)) = L / S by ring] at hg
  have he := (abs_le.mp (sum_error S hS hi hrows)).2
  apply (accept_iff S Z hS rows hi).mpr
  change _ ≤ (5 / 2 : ℝ) * zplus
  change L / S ≤ z / 8 at hGrid
  change z ≤ zplus at hzUpper
  linarith

/-- The chosen index has a true sum at most 23 / 8 times the exact load.
This reserves one eighth for rounding the output and lifted load later. -/
theorem choose_upper_margin (S Z nb : Nat) {rows : List Row} {ps : List ℝ} {ep M z : ℝ}
    (hS : 0 < S) (hz : 0 < z) (hzUpper : z ≤ point S Z)
    (hzNear : point S Z ≤ (11 / 10 : ℝ) * z)
    (hrows : List.Forall₂ (RowApprox S ep M) rows ps)
    (hError : (rows.length : ℝ) * (ep + (1 + M) / S) ≤ z / 8)
    (hGrid : ps.sum ^ 2 / (S : ℝ) ≤ z / 8) :
    NonnegativeFraction.sum ps (point S (chooseIndex S Z nb rows)) ≤ (23 / 8 : ℝ) * z := by
  have hhi := upper_accepted S Z hS hz hzUpper hrows hError hGrid
  exact accepted_upper S Z hS hzNear hrows hError (search_accepted _ _ _ hhi)

end Engine.FixedGridTrim
