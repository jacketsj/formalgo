import BlockFlow.Impl.Settings.TrialRange

/-!
# Integer precision and trial-count preparation

All gap tolerances, perturbation tolerances and draw alphabets
use the existing scalar-plan formulas. The arithmetic preceding
each ceiling-logarithm is a fixed rational expression, evaluated
as exact unreduced integer fractions.
-/

namespace BlockFlow.Impl.Settings

open Engine Engine.Library BlockFlow.Gen BlockFlow.Algo BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open Fraction (ofNat)

/-- Fixed rational computation of the target Lyapunov gap. -/
def gapPlan (g : TrialGeometry) (p : ParameterData) (r : TrialRange) : Charged Fraction :=
  let U := ofNat g.U
  let mass := ofNat g.mass
  let margin := g.lo / (U + g.hi + (mass + ofNat 1) * U)
  let half := margin / ofNat 2
  let radius := margin / (ofNat 2 * p.h)
  let LF := g.hi * p.h / half.sq
  let distance := Fraction.min radius (p.eta / (ofNat 2 + LF + mass))
  Charged.pay 80 (Fraction.min (ofNat 1) (distance.sq / (ofNat 2 * (ofNat 1 + r.Y))))

/-- Exact gap parameter used by the public scalar plan. -/
noncomputable def modelGap (g : TrialGeometry) (p : ParameterData) : ℝ :=
  let Y := 2 * (1 + (g.publicData p).bound g.cutoff)
  let m := ScalarData.margin g.U g.mass g.lo.model g.hi.model
  accuracy Y (m / (2 * p.h.model)) p.eta.model (g.hi.model * p.h.model / (m / 2) ^ 2) g.mass

/-- Rational gap computation agrees with its public formula. -/
-- Sketch: Interpret each fraction operation and exact range bound.
theorem gapPlan_model (g : TrialGeometry) (p : ParameterData) (r : TrialRange)
    (hr : r.Rep g p) : (gapPlan g p r).value.model = modelGap g p := by
  unfold gapPlan modelGap TrialRange.Y accuracy distance ScalarData.margin
  simp only [Charged.pay_value, Fraction.model_min, Fraction.model_div, Fraction.model_mul,
    Fraction.model_add, Fraction.model_sq, Fraction.model_nat, Nat.cast_ofNat, Nat.cast_one,
    hr.bound_eq]

/-- Retain the geometric stopping count and both local error fields. -/
structure TrialIteration where
  halves : ℕ
  K : ℕ
  allowance : Fraction
  error : Fraction

/-- The stopping count comes from an exact rational ceiling and
one charged logarithm. Attain the two smaller local tolerances
by fixed integer fraction arithmetic. -/
def iterationPlan (g : TrialGeometry) (p : ParameterData) (r : TrialRange)
    (ζ : Fraction) : Charged TrialIteration :=
  (Charged.pay 12 ((ofNat g.rate / p.mu).ceil,
    ofNat g.U / (ζ / ofNat 32))).thenDo fun v =>
      (Fraction.logPlan v.2).thenDo fun halves =>
        let K := v.1 * halves
        let a := ζ / (ofNat 64 * ofNat (K + 1))
        let Λ := ofNat 4 * r.Y * (ofNat 1 + (ofNat 1 + r.Y) * ofNat g.mass)
        let ε := a / (ofNat 1 + Λ)
        Charged.pay 42 ⟨halves, K, a, ε⟩

/-- Proof-only agreement of the geometric count and its tolerances. -/
structure TrialIteration.Rep (a : TrialIteration) (g : TrialGeometry)
    (p : ParameterData) (r : TrialRange) (ζ : Fraction) : Prop where
  halves_eq : a.halves = halvingsFor g.U (ζ.model / 32)
  K_eq : a.K = steps g.U g.mass p.mu.model ζ.model
  allowance_eq : a.allowance.model = Budget.allowance ζ.model a.K
  error_eq : a.error.model = localError ζ.model a.K (SaddleSystem.lam r.Y.model g.mass)

/-- The charged stopping computation matches the exact budget formulas. -/
-- Sketch: Substitute the verified real ceiling and logarithm values.
theorem iterationPlan_rep (g : TrialGeometry) (p : ParameterData)
    (r : TrialRange) (ζ : Fraction) : (iterationPlan g p r ζ).value.Rep g p r ζ := by
  unfold iterationPlan
  simp only [Charged.thenDo_value, Charged.pay_value, Fraction.logPlan_value,
    Fraction.ceil_model, Fraction.model_div, Fraction.model_nat, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · simp only [steps, g.rate_model, halvingsFor]
  · simp only [Fraction.model_div, Fraction.model_mul, Fraction.model_nat,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, allowance]
  · simp only [Fraction.model_div, Fraction.model_mul, Fraction.model_add,
      Fraction.model_nat, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      localError, allowance, SaddleSystem.lam]

/-- The stopping-count preparation work depends only on the geometric
halving count, independent of the much larger iteration count. -/
-- Sketch: Pay the two fixed arithmetic blocks and the logarithm.
theorem iterationPlan_cost (g : TrialGeometry) (p : ParameterData)
    (r : TrialRange) (ζ : Fraction) :
    (iterationPlan g p r ζ).cost ≤ 62 + 2 * (iterationPlan g p r ζ).value.halves := by
  have h := Fraction.logPlan_cost (ofNat g.U / (ζ / ofNat 32))
  simp only [iterationPlan, Charged.thenDo_cost, Charged.thenDo_value, Charged.pay_cost,
    Charged.pay_value]
  omega

/-- Five public solver loop counts, plus the verified stopping-log count
retained for accounting of the settings computation. -/
structure TrialCounts where
  bits : ℕ
  up : ℕ
  down : ℕ
  bis : ℕ
  K : ℕ
  halves : ℕ

/-- Interpret the retained counts as the standard solver plan. -/
noncomputable def TrialCounts.model (a : TrialCounts) (g : TrialGeometry)
    (p : ParameterData) : SolvePlan :=
  ⟨p.eta.model, g.rate, g.cutoff, a.bits, a.up, a.down, a.bis, a.K⟩

/-- Compute the sampling alphabet and the local bisection count by
the two final exact ceiling-logarithm computations. -/
def finishTrialPlan (g : TrialGeometry) (p : ParameterData) (r : TrialRange)
    (a : TrialIteration) : Charged TrialCounts :=
  let num := 4 * (g.mass + 2) * (g.p + g.q) * (2048 * g.U) ^ 2
  let ratio := ofNat num / a.allowance
  let range := (ofNat 1 + g.hi * p.h * ofNat r.downPow / ofNat 200) *
    (ofNat r.upPow + ofNat 1 / p.h)
  let root := Fraction.min a.error (ofNat 1) / (ofNat 1 + r.bound)
  (Charged.pay 60 (ratio, range / root)).thenDo fun b =>
    (Fraction.logPlan b.1).thenDo fun bits =>
      (Fraction.logPlan b.2).thenDo fun bis =>
        Charged.pay 1 ⟨bits, r.up, r.down, bis, a.K, a.halves⟩

/-- The final two cap computations match their exact public formulas. -/
-- Sketch: Substitute the represented allowance, root accuracy,
-- search powers and range bound into both ratio logarithms.
theorem finishTrialPlan_model (g : TrialGeometry) (p : ParameterData)
    (r : TrialRange) (a : TrialIteration) (ζ : Fraction)
    (hr : r.Rep g p) (ha : a.Rep g p r ζ) :
    (finishTrialPlan g p r a).value.model g p =
      ⟨p.eta.model, g.rate, g.cutoff, drawBits g.U ζ.model g.p g.q g.mass a.K,
        r.up, r.down, (g.publicData p).depth g.cutoff g.U g.rate g.lo.model g.hi.model a.error.model,
        a.K⟩ := by
  unfold finishTrialPlan TrialCounts.model PublicPlan.depth drawBits scaleBits numerator halvingsFor
  simp only [Charged.thenDo_value, Charged.pay_value, Fraction.logPlan_value,
    Fraction.model_div, Fraction.model_nat, Fraction.model_mul, Fraction.model_add,
    Fraction.model_min, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, ha.allowance_eq, hr.bound_eq, hr.upPow_eq, hr.downPow_eq,
    hr.up_eq, hr.down_eq, TrialGeometry.publicData]

/-- Finishing local settings pays both logarithm computation costs
and a fixed amount of arithmetic. -/
-- Sketch: Each charged ceiling logarithm costs at most twice its value plus eight.
theorem finishTrialPlan_cost (g : TrialGeometry) (p : ParameterData)
    (r : TrialRange) (a : TrialIteration) :
    (finishTrialPlan g p r a).cost ≤ 77 + 2 * (finishTrialPlan g p r a).value.bits +
      2 * (finishTrialPlan g p r a).value.bis := by
  let ratio := ofNat (4 * (g.mass + 2) * (g.p + g.q) * (2048 * g.U) ^ 2) / a.allowance
  let root := Fraction.min a.error (ofNat 1) / (ofNat 1 + r.bound)
  let depth := ((ofNat 1 + g.hi * p.h * ofNat r.downPow / ofNat 200) *
    (ofNat r.upPow + ofNat 1 / p.h)) / root
  have h₁ := Fraction.logPlan_cost ratio
  have h₂ := Fraction.logPlan_cost depth
  simp only [finishTrialPlan, Charged.thenDo_cost, Charged.thenDo_value,
    Charged.pay_cost, Charged.pay_value]
  change 60 + ((Fraction.logPlan ratio).cost + ((Fraction.logPlan depth).cost + 1)) ≤
    77 + 2 * (Fraction.logPlan ratio).value + 2 * (Fraction.logPlan depth).value
  omega

end BlockFlow.Impl.Settings
