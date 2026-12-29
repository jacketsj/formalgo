import BlockFlow.Gen.BregGrid.BracketRounding

/-! Discharge the finite response bracket's signs and open - domain
conditions using the same analytical up / down caps as the exact solver.
Rounding h perturbs the negative endpoint; an explicit precision
condition reserves half of the true barrier margin. -/

namespace BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Equation Engine.GridBracket

namespace EquationParams

theorem idealLo_nonpos {h : ℝ} (hh : 0 < h) (k : Nat) : idealLo h k ≤ 0 := by
  unfold idealLo
  have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (sub_nonneg.mpr ((div_le_one (by positivity)).2 hp))) hh.le

theorem idealLo_margin {h : ℝ} (hh : 0 < h) (k : Nat) :
    1 + h * idealLo h k = 1 / (2 : ℝ) ^ k := by
  unfold idealLo
  field_simp
  ring

/-- The same cap inequality as the exact downward search gives a
nonpositive sign at its ideal endpoint. -/
theorem idealLo_sign (p : EquationParams) (hh : 0 < p.h) (hR : 0 < p.R) (k : Nat)
    (hcap : |p.A| + p.R * |p.rho| ≤ p.B * (2 : ℝ) ^ k) : p.phi (idealLo p.h k) ≤ 0 := by
  have hH := H_nonpos_of_nonpos (idealLo_nonpos hh k)
  unfold phi Ipm.Bracket.phiS
  rw [idealLo_margin hh k]
  have hq : (p.A - p.B / (1 / (2 : ℝ) ^ k)) / p.R ≤ p.rho := by
    apply (div_le_iff₀ hR).2
    rw [show p.B / (1 / (2 : ℝ) ^ k) = p.B * (2 : ℝ) ^ k by simp [div_eq_mul_inv]]
    linarith [le_abs_self p.A, neg_le_abs p.rho,
      mul_le_mul_of_nonneg_left (neg_le_abs p.rho) hR.le]
  linarith

/-- The upward cap gives a nonnegative sign at a positive dyadic
endpoint when the block rate dominates the zero-coordinate term. -/
theorem upper_sign (p : EquationParams) (hB : 0 ≤ p.B) (hh : 0 ≤ p.h) (hR : 0 < p.R)
    (k : Nat) (hcap : |p.rho| + 1 ≤ (k : ℝ)) (hAB : |p.A - p.B| ≤ p.R) :
    0 ≤ p.phi ((2 : ℝ) ^ k) := by
  have hH : (k : ℝ) ≤ H ((2 : ℝ) ^ k) := by
    rw [← H_on_powers k]
    apply H_strictMono.monotone
    linarith
  have hd : 1 ≤ 1 + p.h * (2 : ℝ) ^ k := by
    linarith [mul_nonneg hh (show (0 : ℝ) ≤ 2 ^ k by positivity)]
  have hfrac := div_le_self hB hd
  have hq : -1 ≤ (p.A - p.B / (1 + p.h * (2 : ℝ) ^ k)) / p.R := by
    apply (le_div_iff₀ hR).2
    linarith [(abs_le.mp hAB).1]
  unfold phi Ipm.Bracket.phiS
  linarith [le_abs_self p.rho]

/-- Explicit reserves for a rounded bracket. The original analytic
cap conditions are unchanged; the grid and coefficient accuracy
must additionally dominate the displacement near the open barrier. -/
structure BracketConditions (p : EquationParams) (x : BracketInput) (e alpha r T : ℝ) : Prop where
  scale_pos : 0 < x.1
  rounding : p.Rounded x.1 x.2.1 e
  alpha_pos : 0 < alpha
  h_true : alpha ≤ p.h
  h_repr : alpha ≤ value x.1 x.2.1.2.2.2.1
  r_pos : 0 < r
  rate : r ≤ p.R
  rate_repr : r ≤ value x.1 x.2.1.2.2.1
  B_nonneg : 0 ≤ p.B
  zero_rate : |p.A - p.B| ≤ p.R
  up_cap : |p.rho| + 1 ≤ (up x : ℝ)
  down_cap : |p.A| + p.R * |p.rho| ≤ p.B * (2 : ℝ) ^ down x
  up_power : 2 ^ up x ≤ powerCap x
  down_power : 2 ^ down x ≤ powerCap x
  lower_precision : p.h * bracketError x.1 e alpha ≤ 1 / (2 * (2 : ℝ) ^ down x)
  magnitude_lo : 1 / alpha ≤ T
  magnitude_hi : (2 : ℝ) ^ up x ≤ T

noncomputable def bracketMargin (x : BracketInput) : ℝ := 1 / (2 * (2 : ℝ) ^ down x)

noncomputable def endpointError (p : EquationParams) (x : BracketInput) (e alpha r : ℝ) : ℝ :=
  p.lip (bracketMargin x) r * bracketError x.1 e alpha

/-- Constructing the bracket from actual grid coefficients supplies all
region hypotheses of the robust finite bisection theorem. -/
theorem bracket_region {p : EquationParams} {x : BracketInput} {e alpha r T : ℝ}
    (h : p.BracketConditions x e alpha r T) :
    p.Region (bracket x) e T (bracketMargin x) r (p.endpointError x e alpha r) := by
  let d := bracketMargin x
  let δ := bracketError x.1 e alpha
  let lo0 := idealLo p.h (down x)
  let h' := value x.1 x.2.1.2.2.2.1
  have he : 0 ≤ e := (abs_nonneg _).trans h.rounding.h
  have hα := h.alpha_pos
  have hδ : 0 ≤ δ := by unfold δ bracketError; positivity
  have hp : 0 < p.h := h.alpha_pos.trans_le h.h_true
  have hp' : 0 < h' := h.alpha_pos.trans_le h.h_repr
  have hR := h.r_pos.trans_le h.rate
  have hd : 0 < d := by unfold d bracketMargin; positivity
  have hm : 1 + p.h * lo0 = 2 * d := by
    unfold lo0 d bracketMargin
    rw [idealLo_margin hp]
    ring
  have hab := bracket_lo_error x h.scale_pos h.down_power h.alpha_pos h.h_true h.h_repr h.rounding.h
  have hl : d ≤ 1 + p.h * lo (bracket x) := by
    have hdiff : lo0 - δ ≤ lo (bracket x) := by linarith [(abs_le.mp hab).1]
    have hmul := mul_le_mul_of_nonneg_left hdiff hp.le
    have hprec : p.h * δ ≤ d := h.lower_precision
    linarith
  have hl' : d ≤ 1 + h' * lo (bracket x) := by
    have hr := bracket_lo_round x h.scale_pos h.down_power hp'
    have hh' := mul_le_mul_of_nonneg_left (sub_nonneg.mp hr.1) hp'.le
    have hm' : 1 + h' * idealLo h' (down x) = 2 * d := by
      rw [idealLo_margin hp']
      unfold d bracketMargin
      ring
    linarith
  have hlowS : p.phi (lo (bracket x)) ≤ p.endpointError x e alpha r := by
    have hdist := p.phi_lip hd h.r_pos h.rate hl (by linarith : d ≤ 1 + p.h * lo0)
    have hs := p.idealLo_sign hp hR _ h.down_cap
    have ht := hdist.trans (mul_le_mul_of_nonneg_left hab (p.lip_nonneg hd h.r_pos))
    have hle := (le_abs_self (p.phi (lo (bracket x)) - p.phi lo0)).trans ht
    change p.phi (lo (bracket x)) ≤ p.lip d r * δ
    linarith
  have hη : 0 ≤ p.endpointError x e alpha r := mul_nonneg (p.lip_nonneg hd h.r_pos) hδ
  have hhi := bracket_hi x h.scale_pos h.up_power
  have hhiS : 0 ≤ p.phi (hi (bracket x)) := by
    rw [hhi]
    exact p.upper_sign h.B_nonneg hp.le hR _ h.up_cap h.zero_rate
  refine ⟨h.scale_pos,h.rounding,hp.le,hp'.le,hd,h.r_pos,h.rate,h.rate_repr,
    hl,hl',?_,?_,hη,hlowS,by linarith⟩
  · exact (bracket_lo_abs x h.scale_pos h.down_power h.alpha_pos h.h_repr).trans h.magnitude_lo
  · rw [hhi,abs_of_nonneg (by positivity)]
    exact h.magnitude_hi

end EquationParams
end BlockFlow.Gen.BregGrid
