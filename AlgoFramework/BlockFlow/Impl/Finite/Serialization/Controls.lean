import BlockFlow.Impl.Finite.ResidualAcceptance
import BlockFlow.Impl.Finite.ResidualGap
import BlockFlow.Impl.Settings.Plan

/-!
# Integer thresholds from rational settings

The two outward error guards are a ceiling and a floor. Evaluate
the adjusted tolerance as a single nonnegative ratio, so there is
no cancellation or subtraction of rounded values.
-/

namespace BlockFlow.Impl.Finite.Serialization

open BlockFlow.Rbcd BlockFlow.Impl.Settings BlockFlow.Impl.Settings.Fraction
open Engine.FixedGrid Engine.FixedGrid.Residual

def gridFloor (n : ℕ) (x : Fraction) : ℕ := n * x.num / x.den

theorem gridFloor_model (n : ℕ) (x : Fraction) :
    gridFloor n x = ⌊(n : ℝ) * x.model⌋₊ := by
  rw [Fraction.model, ← mul_div_assoc, Nat.floor_div_natCast, ← Nat.cast_mul, Nat.floor_natCast]
  rfl

def margin (g : TrialGeometry) : Fraction :=
  let u := ofNat g.U
  g.lo / (u + g.hi + (ofNat g.mass + ofNat 1) * u)

def slope (g : TrialGeometry) (p : ParameterData) : Fraction :=
  g.hi * p.h / (margin g / ofNat 2).sq

def adjusted (g : TrialGeometry) (p : ParameterData) : Fraction :=
  let v := slope g p + ofNat g.mass
  p.eta * (ofNat 3 + ofNat 2 * v) / (ofNat 2 * (ofNat 2 + v))

def controls (n : ℕ) (g : TrialGeometry) (p : ParameterData) : CheckControls :=
  (n * g.cutoff, (ofNat (n * n) * (margin g / ofNat 4)).ceil,
    gridFloor (n * n) (adjusted g p))

theorem margin_model (g : TrialGeometry) :
    (margin g).model = ScalarData.margin g.U g.mass g.lo.model g.hi.model := by
  simp only [margin, ScalarData.margin, model_div, model_nat, model_add, model_mul, Nat.cast_one]

variable {S : SaddleSystem} (a : ScalarData S) (g : TrialGeometry) (p : ParameterData)

theorem slope_model (h : p.h.model = a.h) :
    (slope g p).model = a.lipschitz g.U g.mass g.lo.model g.hi.model := by
  simp only [slope, ScalarData.lipschitz, model_div, model_mul, model_sq, model_nat,
    Nat.cast_ofNat, margin_model, h]

private theorem adjust_eq (η x s : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) :
    η * (3 + 2 * (x + s)) / (2 * (2 + (x + s))) =
      η - η / (2 + x + s) / 2 := by
  rw [add_assoc (2 : ℝ) x s]
  have hn : 0 < 2 + (x + s) := by positivity
  field_simp
  ring

-- Sketch: The margin uses exact rational geometry. The positive
-- derivative term gives a denominator at least two.
theorem adjusted_model (h : p.h.model = a.h) :
    (adjusted g p).model = p.eta.model -
      residualSlack a g.U g.mass g.lo.model g.hi.model p.eta.model / 2 := by
  simp only [adjusted, model_add, model_mul, model_div, model_nat, Nat.cast_ofNat]
  rw [adjust_eq _ _ _ (model_nonneg _) (Nat.cast_nonneg _), slope_model a g p h]
  rfl

theorem controls_eq (h : p.h.model = a.h) (n : ℕ) :
    controls n g p = acceptanceControls n g.U
      (ScalarData.margin g.U g.mass g.lo.model g.hi.model) p.eta.model
      (residualSlack a g.U g.mass g.lo.model g.hi.model p.eta.model) := by
  simp only [controls, acceptanceControls, gridFloor_model, adjusted_model a g p h, ceil_model,
    model_mul, model_div, model_nat, margin_model, ceilReal, ← TrialGeometry.cutoff_model,
    Nat.cast_ofNat, Nat.cast_mul, pow_two]
  rw [← Nat.cast_mul n g.cutoff, Nat.ceil_natCast]

end BlockFlow.Impl.Finite.Serialization
