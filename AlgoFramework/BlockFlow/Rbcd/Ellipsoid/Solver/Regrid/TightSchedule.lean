import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.TightCut
import BlockFlow.Rbcd.Ellipsoid.Solver.Regrid.Solve
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Uniform logarithmic upper radius schedule

The cumulative growth over twice the finite-root cut budget is
exponential only in the dyadic radius-ratio exponent. The root
and storage bounds therefore use logarithmic dimension terms. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid

noncomputable def growth (n i : Nat) (W : ℝ) : ℝ :=
  Real.exp (3*(i:ℝ)/((n:ℝ)+1)^2)*W

def upperBits (B b : Nat) : Nat := B+48*b+12

def tightRootCap (n B b : Nat) : Nat := rootCap n B (upperBits B b)

theorem growth_zero (n : Nat) (W : ℝ) : growth n 0 W=W := by
  simp [growth]

theorem growth_succ (n i : Nat) (W : ℝ) :
    Real.exp (3/((n:ℝ)+1)^2)*growth n i W=growth n (i+1) W := by
  unfold growth
  rw [←mul_assoc,←Real.exp_add,Nat.cast_succ]
  congr 1
  congr 1
  ring

-- Sketch: use i ≤ 8*n*(n+1)*b+2. The divisor (n+1)^2
-- absorbs both dimension factors in the numerator.
theorem growth_exp_le (n b i : Nat) (hi : i ≤ fuel n b) :
    3*(i:ℝ)/((n:ℝ)+1)^2 ≤ 24*(b:ℝ)+6 := by
  have hi' : (i:ℝ) ≤ 8*(n:ℝ)*((n:ℝ)+1)*(b:ℝ)+2 := by
    unfold fuel roundedFuel at hi
    have h : (i:ℝ) ≤ 2*(4*(n:ℝ)*((n:ℝ)+1)*(b:ℝ)+1) := by exact_mod_cast hi
    nlinarith only [h]
  have hn : (n:ℝ)*((n:ℝ)+1) ≤ ((n:ℝ)+1)^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hn (show 0 ≤ (b:ℝ) by positivity)
  have h1 : 1 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hi',hh,h1]

-- Sketch: each e is bounded by 4; the integer exponent
-- gives a dyadic radius envelope for every visited state.
theorem growth_le (n B b i : Nat) (hi : i ≤ fuel n b) :
    growth n i ((2:ℝ)^B) ≤ (2:ℝ)^upperBits B b := by
  have he : Real.exp 1 ≤ (2:ℝ)^2 := by linarith [Real.exp_one_lt_three]
  have h : Real.exp (24*(b:ℝ)+6) ≤ (2:ℝ)^(48*b+12) := by
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le he (24*b+6)
    rw [←Real.exp_nat_mul,mul_one,←pow_mul] at hh
    rw [show 2*(24*b+6)=48*b+12 by omega] at hh
    push_cast at hh
    exact hh
  unfold growth upperBits
  calc
    _  ≤  Real.exp (24*(b:ℝ)+6)*(2:ℝ)^B :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (growth_exp_le n b i hi)) (by positivity)
    _  ≤  (2:ℝ)^(48*b+12)*(2:ℝ)^B := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [←pow_add]; congr 1; omega

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
