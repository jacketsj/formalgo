import BlockFlow.Gen.BregGrid.ScalarWord

/-! Explicit grid spacing and finite depth sufficient for the desired
scalar response residual. The observation, endpoint and final grid
width errors are each retained in a common precision budget. -/

namespace BlockFlow.Gen.BregGrid.EquationParams
open Engine.FixedGrid Engine.FixedGrid.Equation Engine.GridBracket

/-- Observation error when all five parameter errors and the grid unit share one
upper bound. -/
noncomputable def evalFactor (p : EquationParams) (T d r : ℝ) : ℝ :=
  3 + (1 + 1 / d + |p.B| * T / (d * d)) / r + (|p.A| + |p.B| / d) / (r * r)

/-- Complete coefficient of the common error scale, including the rounded
lower endpoint and the last discrete bisection interval. -/
noncomputable def precisionFactor (p : EquationParams) (T d alpha r : ℝ) : ℝ :=
  p.evalFactor T d r + p.lip d r * (2 + 1 / (alpha * alpha))

/-- A common error scale q can exceed the arithmetic grid unit. This
allows previously computed coefficients to have accumulated error. -/
theorem evalError_le_grid (p : EquationParams) {S : Nat} {e q T d r : ℝ}
    (hq : 1 / (S : ℝ) ≤ q) (he : e ≤ q) (hT : 0 ≤ T) (hd : 0 < d) (hr : 0 < r) :
    p.evalError S e T d r ≤ p.evalFactor T d r * q := by
  have hq2 : 2 / (S : ℝ) ≤ 2 * q := by
    rw [show 2 / (S : ℝ) = 2 * (1 / (S : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left hq (by norm_num)
  unfold evalError
  calc
    _ ≤ 2 * q + (q + q / d + |p.B| * q * T / (d * d)) / r +
        (|p.A| + |p.B| / d) * q / (r * r) + q := by
      gcongr
    _ = _ := by unfold evalFactor; ring

theorem bracketError_le_grid {S : Nat} {e q alpha : ℝ}
    (hq : 1 / (S : ℝ) ≤ q) (he : e ≤ q) (ha : 0 < alpha) :
    bracketError S e alpha ≤ (1 + 1 / (alpha * alpha)) * q := by
  unfold bracketError
  calc
    _ ≤ q + q / (alpha * alpha) := add_le_add hq (div_le_div_of_nonneg_right he (by positivity))
    _ = _ := by ring

/-- Sufficient grid resolution for the lower-domain reserve, independent
of the bisection depth. -/
theorem lower_precision_of_grid (p : EquationParams) (x : BracketInput) {e q alpha : ℝ}
    (hq : 1 / (x.1 : ℝ) ≤ q) (he : e ≤ q) (ha : 0 < alpha) (hh : 0 ≤ p.h)
    (hgrid : p.h * (1 + 1 / (alpha * alpha)) * q ≤ bracketMargin x) :
    p.h * bracketError x.1 e alpha ≤ bracketMargin x := by
  calc
    _ ≤ p.h * ((1 + 1 / (alpha * alpha)) * q) :=
      mul_le_mul_of_nonneg_left (bracketError_le_grid hq he ha) hh
    _ = p.h * (1 + 1 / (alpha * alpha)) * q := by ring
    _ ≤ _ := hgrid

/-- The exact finite bracket size is no larger than 2T. The final
response error is bounded by one grid coefficient plus the ordinary
bisection width term. -/
theorem autoError_bound {p : EquationParams} {x : BracketInput} {e q alpha r T : ℝ}
    (h : p.BracketConditions x e alpha r T) (hq : 1 / (x.1 : ℝ) ≤ q) (he : e ≤ q) :
    p.autoError x e alpha r T ≤ p.precisionFactor T (bracketMargin x) alpha r * q +
      2 * p.lip (bracketMargin x) r * T / (2 : ℝ) ^ bis x := by
  let d := bracketMargin x
  let L := p.lip d r
  have hreg := bracket_region h
  have hT : 0 ≤ T := (abs_nonneg _).trans hreg.lo_bound
  have hL : 0 ≤ L := p.lip_nonneg hreg.d_pos h.r_pos
  have hf := p.evalError_le_grid hq he hT hreg.d_pos h.r_pos
  have hb := bracketError_le_grid hq he h.alpha_pos
  have hη := mul_le_mul_of_nonneg_left hb hL
  have hs : (0 : ℝ) < x.1 := by exact_mod_cast h.scale_pos
  have hspan : point x.1 (span (bracket x)) ≤ 2 * T := by
    have hl := (abs_le.mp hreg.lo_bound).1
    have hu := (abs_le.mp hreg.hi_bound).2
    change lo (bracket x) + point x.1 (span (bracket x)) ≤ T at hu
    change -T ≤ lo (bracket x) at hl
    linarith
  have hw : ((span (bracket x) : ℝ) / (2 : ℝ) ^ bis x + 1) / x.1 ≤
      2 * T / (2 : ℝ) ^ bis x + q := by
    rw [show ((span (bracket x) : ℝ) / (2 : ℝ) ^ bis x + 1) / x.1 =
      point x.1 (span (bracket x)) / (2 : ℝ) ^ bis x + 1 / x.1 by unfold point; ring]
    exact add_le_add (div_le_div_of_nonneg_right hspan (by positivity)) hq
  have hl := mul_le_mul_of_nonneg_left hw hL
  unfold autoError rootError endpointError
  change p.evalError x.1 e T d r + L * bracketError x.1 e alpha +
    L * (((span (bracket x) : ℝ) / (2 : ℝ) ^ bis x + 1) / x.1) ≤ _
  refine (add_le_add (add_le_add hf hη) hl).trans_eq ?_
  unfold precisionFactor
  change _ = (p.evalFactor T d r + L * (2 + 1 / (alpha * alpha))) * q +
    2 * L * T / (2 : ℝ) ^ bis x
  ring

/-- Choosing the grid and depth to split a requested residual into two
halves ensures the finite word result fits that tolerance. -/
theorem autoError_le_of_budget {p : EquationParams} {x : BracketInput} {e q alpha r T omega : ℝ}
    (h : p.BracketConditions x e alpha r T) (hq : 1 / (x.1 : ℝ) ≤ q) (he : e ≤ q)
    (hgrid : 2 * p.precisionFactor T (bracketMargin x) alpha r * q ≤ omega)
    (hbis : 4 * p.lip (bracketMargin x) r * T ≤ omega * (2 : ℝ) ^ bis x) :
    p.autoError x e alpha r T ≤ omega := by
  have hp : (0 : ℝ) < 2 ^ bis x := by positivity
  have h₁ : p.precisionFactor T (bracketMargin x) alpha r * q ≤ omega / 2 := by
    linarith
  have h₂ : 2 * p.lip (bracketMargin x) r * T / (2 : ℝ) ^ bis x ≤ omega / 2 := by
    apply (div_le_iff₀ hp).2
    linarith
  exact (autoError_bound h hq he).trans (by linarith)

end BlockFlow.Gen.BregGrid.EquationParams
