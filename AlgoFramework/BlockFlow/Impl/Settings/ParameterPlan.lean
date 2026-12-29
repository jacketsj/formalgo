import BlockFlow.Impl.Settings.Model
import BlockFlow.Impl.Settings.Fraction
import BlockFlow.MaxFlow.GridExactDataPlan

/-!
# Charged public integer preparation of refinement parameters

The hierarchy size is a power of two, so its public logarithm
is exactly 35ell+2 and the quality polynomial uses a fixed number
of integer operations. A charged power-of-two plan and one
ceiling logarithm supply the dyadic step and conditioning log.
All refinement tolerance computations are integer fractions.
-/

namespace BlockFlow.Impl.Settings

open Engine Engine.Library BlockFlow.Gen BlockFlow.Impl.Online
open BlockFlow.Impl.Sampling BlockFlow.Approx.Level BlockFlow.Ipm.Driver
open BlockFlow.Ipm.Saddle
open Fraction (ofNat)

/-- The hierarchy's public logarithmic size factor is exact on this power envelope. -/
-- Sketch: 2^e < 2^e+1 ≤ 2^(e+1).
theorem bound_logCount (ell : ℕ) : logCount (Online.bound ell) = 35 * ell + 2 := by
  let e := 35 * ell
  have hlo : e < Nat.clog 2 (2 ^ e + 1) :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  have hhi : Nat.clog 2 (2 ^ e + 1) ≤ e + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have h : 0 < (2 : ℕ) ^ e := pow_pos (by decide) _
    omega
  unfold logCount Online.bound
  change Nat.clog 2 (2 ^ e + 1) + 1 = e + 2
  omega

/-- All hierarchy quality arithmetic uses the common explicit logarithm. -/
def qualityPlan (a ell : ℕ) : Charged (ℕ × ℕ) :=
  let logs := 35 * ell + 2
  let overlap := 1 + 3 * logs
  let risk := 2 * (a + 1) + 40
  let rounds := 829440 * (risk + 8) * logs ^ 2
  let depth := 36 * rounds * logs
  let K := 4 * rounds + 1
  let invPhi := 208 * (depth + 1) * rounds
  let alpha := max 1 (depth * (6 * rounds * invPhi))
  let beta := max 1 (2 * depth * K)
  Charged.pay 48 (16 * overlap ^ 2 * alpha * beta, overlap)

/-- The fixed integer block computes the original hierarchy envelopes. -/
-- Sketch: Expand the formulas and substitute the exact size logarithm.
theorem qualityPlan_value (a ell : ℕ) :
    (qualityPlan a ell).value =
      (qualityBound (Online.bound ell) (gameExponent (a + 1)), levelCountBound (Online.bound ell)) := by
  unfold qualityPlan qualityBound levelCountBound alphaBound betaBound mixCostBound
    invPhiBound depthBound KBound roundBound gameExponent
  rw [bound_logCount]
  rfl

/-- Retain the six parameter fields in integer or unreduced-fraction form. -/
structure ParameterData where
  alpha : ℕ
  log : ℕ
  h : Fraction
  mu : Fraction
  eta : Fraction

/-- Proof-only interpretation of the represented refinement parameters. -/
noncomputable def ParameterData.model (p : ParameterData) : RefineParameters :=
  ⟨p.h.model, p.alpha, p.log, p.eta.model⟩

/-- Fixed integer arithmetic for the parameter choices once h's
denominator and the conditioning logarithm have been prepared. -/
def paramBlock (m count q e H : ℕ) : Charged ParameterData :=
  let A := 4 + 4 * q
  let h : Fraction := ofNat 7 / (H : Fraction)
  let α : Fraction := A
  let E : Fraction := e
  let M : Fraction := m
  let N : Fraction := dim m count
  let Q : Fraction := q
  let mu : Fraction := (ofNat 1 / ofNat 10000) / (α * E.cube)
  let Γ := M * h.sq / ofNat 4
  let eta := Fraction.min (mu / ofNat 2)
    (Fraction.min (Γ / (ofNat 20 * α * h.sq * (N + ofNat 300 * M)))
      (Fraction.min (mu / (N + ofNat 300 * M))
        (Fraction.min ((M * h / ofNat 2) / (ofNat 8 * α * h *
          (ofNat 3 * M + h * (ofNat 1300 * M * E))))
          ((ofNat 1 / ofNat 1000000) / (ofNat 4 + ofNat 4 * Q)))))
  Charged.pay 160 ⟨A, e, h, mu, eta⟩

/-- Produce the public logarithm by exact integer ceiling-logarithm. -/
def refinementLogPlan (m count : ℕ) : Charged ℕ :=
  (Charged.pay 4 (1 + 1300 * m + dim m count)).thenDo fun N =>
    (ceilLogPlan N).thenDo fun j => Charged.pay 1 (max 100 j)

/-- The computed logarithm is the original conditioning parameter. -/
-- Sketch: The argument is a natural, so its real ceiling is itself.
theorem refinementLogPlan_value (m count : ℕ) :
    (refinementLogPlan m count).value = refinementLog m (dim m count) := by
  simp only [refinementLogPlan, Charged.thenDo_value, Charged.pay_value, ceilLogPlan_value,
    refinementLog, scaleBits]
  have h : ((1 + 1300 * m + dim m count : ℕ) : ℝ) =
      1 + 1300 * (m : ℝ) + dim m count := by push_cast; rfl
  rw [← h, Nat.ceil_natCast]

/-- The full parameter preparation uses one charged doubling loop,
one ceiling logarithm, and fixed integer fraction arithmetic. -/
def parameterPlan (m k count q : ℕ) : Charged ParameterData :=
  (BlockFlow.MaxFlow.Input.powerTwoPlan (k / 2)).thenDo fun H =>
    (refinementLogPlan m count).thenDo fun e => paramBlock m count q e H

/-- The represented parameter block agrees with the mathematical model
at the exact dyadic denominator and selected conditioning logarithm. -/
-- Sketch: Fraction interpretation transports arithmetic and minimum;
-- the smaller target's square root is the explicitly represented mh/2.
theorem paramBlock_model (m k count q : ℕ) :
    (paramBlock m count q (refinementLog m (dim m count)) (2 ^ (k / 2))).value.model =
      params m k count q := by
  unfold paramBlock ParameterData.model params refinementTolerance smallGamma
  simp only [Charged.pay_value, Fraction.model_min, Fraction.model_div,
    Fraction.model_mul, Fraction.model_add, Fraction.model_sq, Fraction.model_cube,
    Fraction.model_nat, Fraction.model_natCast, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  rw [show Real.sqrt ((m : ℝ) * (m * step k ^ 2 / 4)) = m * step k / 2 from sqrt_smallGamma m k]
  unfold step kappa
  simp only [mul_one]

/-- The separately represented regularizer agrees with the model. -/
-- Sketch: Interpret the exact constant and the conditioning cube.
theorem paramBlock_mu (m k count q : ℕ) :
    (paramBlock m count q (refinementLog m (dim m count)) (2 ^ (k / 2))).value.mu.model =
      (params m k count q).mu := by
  simp only [paramBlock, params, RefineParameters.mu, Charged.pay_value,
    Fraction.model_div, Fraction.model_mul, Fraction.model_cube, Fraction.model_nat,
    Fraction.model_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, kappa]

/-- The charged parameter plan yields the certified rational model. -/
-- Sketch: Substitute the two charged shared computations.
theorem parameterPlan_model (m k count q : ℕ) :
    (parameterPlan m k count q).value.model = params m k count q := by
  simp only [parameterPlan, Charged.thenDo_value, BlockFlow.MaxFlow.Input.powerTwoPlan_value,
    refinementLogPlan_value, paramBlock_model]

/-- The complete plan's opaque regularizer agrees with A3c. -/
-- Sketch: Substitute the prepared power and logarithm in the block theorem.
theorem parameterPlan_mu (m k count q : ℕ) :
    (parameterPlan m k count q).value.mu.model = (params m k count q).mu := by
  simp only [parameterPlan, Charged.thenDo_value, BlockFlow.MaxFlow.Input.powerTwoPlan_value,
    refinementLogPlan_value, paramBlock_mu]

/-- The actual parameter preparation has a linear logarithmic work bound. -/
-- Sketch: Add the doubling loop, the verified ceiling-logarithm traversal,
-- and the fixed arithmetic block.
theorem parameterPlan_cost (m k count q : ℕ) :
    (parameterPlan m k count q).cost ≤ 171 + k +
      2 * Nat.clog 2 (1 + 1300 * m + dim m count) := by
  have h := ceilLogPlan_cost (1 + 1300 * m + dim m count)
  simp only [parameterPlan, Charged.thenDo_cost, BlockFlow.MaxFlow.Input.powerTwoPlan_cost,
    refinementLogPlan, Charged.pay_cost, Charged.pay_value, paramBlock]
  omega

end BlockFlow.Impl.Settings
