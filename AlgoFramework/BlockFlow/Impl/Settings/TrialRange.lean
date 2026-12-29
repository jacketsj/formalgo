import BlockFlow.Impl.Settings.ParameterPlan

/-!
# Integer construction of the scalar response ranges

The public dimensions, sparse mass and the rational refinement values
determine U, both rate caps and the lower/upper coefficient bounds.
Build the up and down search limits by verified ceiling-logarithms
and their endpoint powers by charged binary doubling.
-/

namespace BlockFlow.Impl.Settings

open Engine Engine.Library BlockFlow.Gen BlockFlow.Algo BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Ipm.Driver
open Fraction (ofNat)

/-- Geometry and coefficient ranges with integer dimension and mass data. -/
structure TrialGeometry where
  N : ℕ
  p : ℕ
  q : ℕ
  U : ℕ
  mass : ℕ
  lo : Fraction
  hi : Fraction

namespace TrialGeometry

/-- Public scalar formula's input record. -/
noncomputable def publicData (g : TrialGeometry) (p : ParameterData) : PublicPlan :=
  ⟨g.N, g.p, g.q, p.h.model, p.mu.model⟩

/-- Integral stopping threshold and rate cap. -/
def cutoff (g : TrialGeometry) : ℕ := 260 * g.U
/-- Integral rate cap. -/
def rate (g : TrialGeometry) : ℕ := 200 * (800 + 300 * g.mass) * g.U

@[simp] theorem cutoff_model (g : TrialGeometry) :
    (g.cutoff : ℝ) = Budget.cutoff g.U := by simp [TrialGeometry.cutoff, Budget.cutoff]
@[simp] theorem rate_model (g : TrialGeometry) :
    (g.rate : ℝ) = Budget.rate g.U g.mass := by simp [TrialGeometry.rate, Budget.rate]

end TrialGeometry

/-- Compute the exact singleton geometry from the already built
rational parameters, with the existing sparse row-mass formula. -/
def geometryPlan (m count overlap : ℕ) (p : ParameterData) : Charged TrialGeometry :=
  let mass := 2 * overlap + 1
  let U := dim m count + 1200 * m * p.log + 9 * m * mass + 12 * m
  let den := (p.alpha : Fraction) * p.h
  Charged.pay 40 ⟨3 * m, count + m, 3 * m, U, mass, ofNat 1 / den,
    ofNat (m + 1) / den⟩

/-- The retained range powers and response bound. -/
structure TrialRange where
  up : ℕ
  down : ℕ
  upPow : ℕ
  downPow : ℕ
  bound : Fraction

/-- Actual doubled response norm used for the precision formula. -/
def TrialRange.Y (r : TrialRange) : Fraction := ofNat 2 * (ofNat 1 + r.bound)

/-- The charged response range computes each logarithm and power
once. Fixed-size fraction selection supplies the response bound. -/
def rangePlan (g : TrialGeometry) (p : ParameterData) : Charged TrialRange :=
  (Charged.pay 2 (1 + g.cutoff)).thenDo fun cut =>
    (ceilLogPlan cut).thenDo fun j =>
      (Charged.pay 20 (j + 5,
        (ofNat g.U + g.hi + ofNat g.rate * ofNat (j + 5)) / g.lo)).thenDo fun a =>
        (Fraction.logPlan a.2).thenDo fun down =>
          (BlockFlow.MaxFlow.Input.powerTwoPlan a.1).thenDo fun upPow =>
            (BlockFlow.MaxFlow.Input.powerTwoPlan (2 * down)).thenDo fun downPow =>
              let b := Fraction.max (ofNat g.cutoff)
                (Fraction.max (ofNat (7 * (g.N + g.p + g.cutoff)))
                  (Fraction.max (ofNat 1 / p.h) (ofNat upPow)))
              Charged.pay 24 ⟨a.1, down, upPow, downPow, b⟩

/-- All retained range fields match the public scalar-plan formulas. -/
structure TrialRange.Rep (r : TrialRange) (g : TrialGeometry) (p : ParameterData) : Prop where
  up_eq : r.up = ScalarData.upCap g.cutoff
  down_eq : r.down = ScalarData.downCap g.cutoff g.U g.rate g.lo.model g.hi.model
  upPow_eq : (r.upPow : ℝ) = 2 ^ r.up
  downPow_eq : (r.downPow : ℝ) = 4 ^ r.down
  bound_eq : r.bound.model = (g.publicData p).bound g.cutoff

/-- The actual charged range satisfies every exact formula. -/
-- Sketch: Substitute the two verified logarithms, both doubling
-- loops and the exact cross-product maximum.
theorem rangePlan_rep (g : TrialGeometry) (p : ParameterData) :
    (rangePlan g p).value.Rep g p := by
  have hu : Nat.clog 2 (1 + g.cutoff) + 5 = ScalarData.upCap g.cutoff := by
    unfold ScalarData.upCap halvingsFor
    have h : ((1 + g.cutoff : ℕ) : ℝ) = 1 + (g.cutoff : ℝ) := by push_cast; rfl
    rw [div_one, ← h, Nat.ceil_natCast]
  have hd :
      (Fraction.logPlan ((ofNat g.U + g.hi + ofNat g.rate * ofNat (Nat.clog 2
        (1 + g.cutoff) + 5)) / g.lo)).value =
        ScalarData.downCap g.cutoff g.U g.rate g.lo.model g.hi.model := by
    rw [Fraction.logPlan_value]
    simp only [Fraction.model_div, Fraction.model_add, Fraction.model_mul, Fraction.model_nat,
      hu, ScalarData.downCap, halvingsFor]
  have hp : ∀ k : ℕ, ((2 ^ (2 * k) : ℕ) : ℝ) = 4 ^ k := by
    intro k
    rw [Nat.cast_pow, pow_mul]
    norm_num
  unfold rangePlan
  simp only [Charged.thenDo_value, Charged.pay_value, ceilLogPlan_value,
    BlockFlow.MaxFlow.Input.powerTwoPlan_value]
  refine ⟨hu, hd, by norm_cast, hp _, ?_⟩
  simp only [Fraction.model_max, Fraction.model_div, Fraction.model_nat,
    Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    hu, TrialGeometry.publicData, PublicPlan.bound]

/-- Range preparation uses only linear work in its two local search
caps, including the endpoint power-building traversals. -/
-- Sketch: The first ceiling logarithm costs at most twice its value
-- plus five; the second costs at most twice its value plus eight.
-- Add both doubling plans with exponents up and 2·down.
theorem rangePlan_cost (g : TrialGeometry) (p : ParameterData) :
    (rangePlan g p).cost ≤ 64 + 4 * (rangePlan g p).value.up +
      6 * (rangePlan g p).value.down := by
  let j := Nat.clog 2 (1 + g.cutoff)
  let a := (ofNat g.U + g.hi + ofNat g.rate * ofNat (j + 5)) / g.lo
  have h₁ := ceilLogPlan_cost (1 + g.cutoff)
  have h₂ := Fraction.logPlan_cost a
  simp only [rangePlan, Charged.thenDo_cost, Charged.thenDo_value,
    Charged.pay_cost, Charged.pay_value, BlockFlow.MaxFlow.Input.powerTwoPlan_cost,
    ceilLogPlan_value]
  change 2 + ((ceilLogPlan (1 + g.cutoff)).cost +
    (20 + ((Fraction.logPlan a).cost + (2 * (j + 5) + 1 +
      (2 * (2 * (Fraction.logPlan a).value) + 1 + 24))))) ≤
      64 + 4 * (j + 5) + 6 * (Fraction.logPlan a).value
  change (ceilLogPlan (1 + g.cutoff)).cost ≤ 2 * j + 5 at h₁
  omega

end BlockFlow.Impl.Settings
