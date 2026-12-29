import BlockFlow.Ipm.Driver.GridExit

/-!
# L6/L7: instantiate the exit grid on integral shifted data

Integral shifted demands and lower bounds have exact numerators
over 2^(100·scaleBits R). Blend values and anchored prices are
rounded down to this grid, whose error is the allowance in
GridExitInput. For the decision reduction all lower bounds are
zero and all shifted demands integral.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Gen BlockFlow.Ipm.Loop BlockFlow.Ipm.Exit BlockFlow.Ipm.CenterGap

variable {I : BlockInstance}

/-- Exact dyadic grid provider for integral lower bounds and shifted
demands, with the two approximated vectors rounded down. -/
noncomputable def GridExitInput.ofIntegral (s : IpmState I) (R : ℝ) (root : Fin I.n)
    (D : Fin I.n → ℤ) (lo : Fin I.m → ℤ)
    (hD : ∀ v, (D v : ℝ) = I.shiftedDemand v)
    (hlo : ∀ e, (lo e : ℝ) = I.lower e) :
    GridExitInput s R root where
  denom := 2 ^ exitGridBits R
  denom_pos := pow_pos (by decide) _
  blendNum e := ⌊blend s.X e * 2 ^ exitGridBits R⌋
  demandNum v := (2 : ℤ) ^ exitGridBits R * D v
  lowerNum e := (2 : ℤ) ^ exitGridBits R * lo e
  priceNum v := ⌊(vertexPrices I s.y s.st.tau v - vertexPrices I s.y s.st.tau root) *
    2 ^ exitGridBits R⌋
  demand_eq v := by
    push_cast
    rw [← hD v]
    field_simp
  lower_eq e := by
    push_cast
    rw [← hlo e]
    field_simp
  blend_error e := by
    push_cast
    exact Ipm.Balance.grid_round (blend s.X e) (exitGridBits R)
  price_error v := by
    push_cast
    exact Ipm.Balance.grid_round
      (vertexPrices I s.y s.st.tau v - vertexPrices I s.y s.st.tau root) (exitGridBits R)

/-- The common denominator of this provider is B¹⁰⁰. -/
-- Sketch: Expand the grid exponent and cast the integer power.
theorem GridExitInput.ofIntegral_denom (s : IpmState I) (R : ℝ) (root : Fin I.n)
    (D : Fin I.n → ℤ) (lo : Fin I.m → ℤ)
    (hD : ∀ v, (D v : ℝ) = I.shiftedDemand v) (hlo : ∀ e, (lo e : ℝ) = I.lower e) :
    ((GridExitInput.ofIntegral s R root D lo hD hlo).denom : ℝ) = dyadicScale R ^ 100 := by
  change ((2 ^ exitGridBits R : ℕ) : ℝ) = _
  push_cast
  unfold exitGridBits
  rw [dyadicScale_pow]

end BlockFlow.Ipm.Driver
