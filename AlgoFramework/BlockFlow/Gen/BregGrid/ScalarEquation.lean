import BlockFlow.Gen.BregGrid.Regularizer
import BlockFlow.Ipm.Bracket
import Engine.FixedGridEquation
import Engine.RealQuotientBounds

/-! Quantitative accuracy of a word evaluation of the scalar BlockFlow
response equation. One shared denominator margin suffices for the true
and represented barrier terms. The arithmetic error includes exactly
two grid - unit truncations, with independent parameter error. -/

namespace BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Equation Ipm.Bracket

/-- The mathematical parameters of an actual scalar response equation. -/
structure EquationParams where
  A : ℝ
  B : ℝ
  R : ℝ
  h : ℝ
  rho : ℝ

namespace EquationParams

noncomputable def phi (p : EquationParams) (t : ℝ) : ℝ := phiS p.A p.B p.R p.h p.rho t

/-- Common absolute error for the five represented coefficients. -/
structure Rounded (p : EquationParams) (S : Nat) (c : Coeffs) (e : ℝ) : Prop where
  A : |value S c.1 - p.A| ≤ e
  B : |value S c.2.1 - p.B| ≤ e
  R : |value S c.2.2.1 - p.R| ≤ e
  h : |value S c.2.2.2.1 - p.h| ≤ e
  rho : |value S c.2.2.2.2 - p.rho| ≤ e

/-- A uniform finite observation error given a trial magnitude `T`,
barrier margin `d`, and rate margin `r`. -/
noncomputable def evalError (p : EquationParams) (S : Nat) (e T d r : ℝ) : ℝ :=
  2 / (S : ℝ) + (e + e / d + |p.B| * e * T / (d * d)) / r +
    (|p.A| + |p.B| / d) * e / (r * r) + e

theorem evalError_nonneg (p : EquationParams) (S : Nat) {e T d r : ℝ}
    (he : 0 ≤ e) (hT : 0 ≤ T) (hd : 0 < d) (hr : 0 < r) :
    0 ≤ p.evalError S e T d r := by unfold evalError; positivity

/-- The represented test point is interpreted exactly. Parameter
rounding perturbs the equation, while the two final natural quotients
contribute at most two common - grid units. -/
theorem eval_approx (p : EquationParams) (x : EvalInput) {e T d r : ℝ}
    (hS : 0 < x.1) (hx : p.Rounded x.1 x.2.1 e)
    (hd : 0 < d) (hr : 0 < r) (ht : |value x.1 x.2.2| ≤ T)
    (hD : d ≤ 1 + p.h * value x.1 x.2.2)
    (hD' : d ≤ 1 + value x.1 x.2.1.2.2.2.1 * value x.1 x.2.2)
    (hR : r ≤ p.R) (hR' : r ≤ value x.1 x.2.1.2.2.1) :
    |value x.1 (eval x) - p.phi (value x.1 x.2.2)| ≤ p.evalError x.1 e T d r := by
  let t := value x.1 x.2.2
  let a := value x.1 x.2.1.1
  let b := value x.1 x.2.1.2.1
  let rate := value x.1 x.2.1.2.2.1
  let h := value x.1 x.2.1.2.2.2.1
  let q := (p.A - p.B / (1 + p.h * t)) / p.R
  let q' := (a - b / (1 + h * t)) / rate
  have he : 0 ≤ e := (abs_nonneg _).trans hx.A
  have hrat : |value x.1 (fraction x) - q'| < 1 / (x.1 : ℝ) :=
    barrierFraction_error hS _ _ _ _ _ (ne_of_gt (hr.trans_le hR')) (ne_of_gt (hd.trans_le hD'))
  have hpert : |q' - q| ≤ (e + e / d + |p.B| * e * T / (d * d)) / r +
      (|p.A| + |p.B| / d) * e / (r * r) := by
    have hb := Engine.RealQuotientBounds.barrier_error hx.A hx.B hx.R hx.h hd hr hD hD' hR hR'
    refine hb.trans ?_
    gcongr
  have hf := (abs_sub_le (value x.1 (fraction x)) q' q).trans
    (add_le_add hrat.le hpert)
  have hh : |value x.1 (Dyadic.forward x.1 x.2.2) - H t| ≤ 1 / (x.1 : ℝ) :=
    (forward_error hS x.2.2).le
  have hsum := abs_add_le (value x.1 (Dyadic.forward x.1 x.2.2) - H t)
    (value x.1 (fraction x) - q)
  have hsum' := abs_add_le ((value x.1 (Dyadic.forward x.1 x.2.2) - H t) +
    (value x.1 (fraction x) - q)) (-(value x.1 (rhs x) - p.rho))
  rw [abs_neg] at hsum'
  have hp : |value x.1 (rhs x) - p.rho| ≤ e := hx.rho
  have heq : value x.1 (eval x) - p.phi t =
      (value x.1 (Dyadic.forward x.1 x.2.2) - H t) +
        (value x.1 (fraction x) - q) + -(value x.1 (rhs x) - p.rho) := by
    unfold eval phi phiS q
    rw [value_sub, value_add]
    ring
  change |value x.1 (eval x) - p.phi t| ≤ _
  rw [heq]
  unfold evalError
  refine (hsum'.trans (add_le_add hsum hp)).trans ?_
  refine (add_le_add (add_le_add hh hf) (le_refl e)).trans_eq ?_
  ring

/-- A uniform Lipschitz bound follows from the explicit rational formula
and the nonexpansiveness of H, with rate and barrier margins. -/
noncomputable def lip (p : EquationParams) (d r : ℝ) : ℝ :=
  1 + |p.B| * |p.h| / (r * d * d)

theorem lip_nonneg (p : EquationParams) {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    0 ≤ p.lip d r := by unfold lip; positivity

theorem phi_lip (p : EquationParams) {d r t u : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hR : r ≤ p.R)
    (ht : d ≤ 1 + p.h * t) (hu : d ≤ 1 + p.h * u) :
    |p.phi t - p.phi u| ≤ p.lip d r * |t - u| := by
  have hRp : 0 < p.R := hr.trans_le hR
  have htp : 0 < 1 + p.h * t := hd.trans_le ht
  have hup : 0 < 1 + p.h * u := hd.trans_le hu
  have h₁ : |(p.A - p.B / (1 + p.h * t)) / p.R - (p.A - p.B / (1 + p.h * u)) / p.R| ≤
      |p.B| * |p.h| / (r * d * d) * |t - u| := by
    rw [show (p.A - p.B / (1 + p.h * t)) / p.R - (p.A - p.B / (1 + p.h * u)) / p.R =
      p.B * p.h * (t - u) / (p.R * (1 + p.h * t) * (1 + p.h * u)) by field_simp; ring]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos (mul_pos hRp htp) hup)]
    rw [show |p.B| * |p.h| / (r * d * d) * |t - u| = |p.B| * |p.h| * |t - u| / (r * d * d) by ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul (mul_le_mul hR ht hd.le hRp.le) hu hd.le (mul_nonneg hRp.le htp.le)
  unfold phi phiS lip
  rw [show H t + (p.A - p.B / (1 + p.h * t)) / p.R - p.rho -
      (H u + (p.A - p.B / (1 + p.h * u)) / p.R - p.rho) =
      (H t - H u) + ((p.A - p.B / (1 + p.h * t)) / p.R - (p.A - p.B / (1 + p.h * u)) / p.R) by ring]
  exact (abs_add_le _ _).trans (by linarith [H_lipschitz t u])

end EquationParams
end BlockFlow.Gen.BregGrid
