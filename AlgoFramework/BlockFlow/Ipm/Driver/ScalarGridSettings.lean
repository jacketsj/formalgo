import BlockFlow.Ipm.Driver.ScalarCapsSize
import BlockFlow.Gen.BregGrid.ScalarPrecisionBounds
import BlockFlow.Ipm.GridTrim.Finer

/-! Public numerical settings for the finite scalar response. The
original trial bounds give inverse-polynomial local accuracy, while
finite arithmetic requires a reserved observation and endpoint error.
The selected reference accuracy, power cap and bisection count have
logarithmic bit lengths in the original dyadic data scale. -/

namespace BlockFlow.Ipm.Driver
open BlockFlow.Gen BlockFlow.Gen.BregGrid BlockFlow.Ipm.GridTrim
open Engine.FixedGrid.Equation

/-- Uniform magnitude bound for the five actual scalar coefficients. -/
def CoeffMagnitude (p : EquationParams) (M : ℝ) : Prop :=
  |p.A| ≤ M ∧ |p.B| ≤ M ∧ |p.R| ≤ M ∧ |p.h| ≤ M ∧ |p.rho| ≤ M

/-- The allowed absolute error in an already computed scalar coefficient.
A finer physical grid may be used so accumulated arithmetic errors fit
this common allowance. -/
noncomputable def scalarGridError (R : ℝ) (k : Nat) : ℝ :=
  1 / dyadicScale R ^ (62 * k + 2160)

noncomputable def scalarGridMin (R : ℝ) (k : Nat) : Nat := gridAt R (62 * k + 2160)
noncomputable def scalarGridPower (R : ℝ) (k : Nat) : Nat := gridAt R (4 * k + 99)
noncomputable def scalarGridDepth (R : ℝ) (k : Nat) : Nat := (58 * k + 2058) * scaleBits R

/-- The coefficients are supplied on a common physical grid, together
with the public up / down caps of the scalar mathematical plan. -/
noncomputable def scalarGridInput (R : ℝ) (k S : Nat) (c : Coeffs) (nu nd : Nat) : BracketInput :=
  (S,c,scalarGridPower R k,nu,nd,scalarGridDepth R k)

theorem scalarGridError_of_scale {R : ℝ} {k S : Nat} (hR : 2 ≤ R)
    (hS : scalarGridMin R k ≤ S) : 1 / (S : ℝ) ≤ scalarGridError R k := by
  have hB : 0 < dyadicScale R := by linarith [le_dyadicScale R]
  have hh : dyadicScale R ^ (62 * k + 2160) ≤ (S : ℝ) := by
    change gridAt R (62 * k + 2160) ≤ S at hS
    rw [← gridAt_cast]
    exact_mod_cast hS
  exact div_le_div_of_nonneg_left zero_le_one (pow_pos hB _) hh

/-- The public dyadic powers are sufficient for all three components
of the conservative scalar residual estimate. -/
theorem scalarGrid_budget {p : EquationParams} {R T d alpha r omega : ℝ} {k : Nat}
    (hR : 2 ≤ R) (hp : p.PrecisionBounds T d alpha r (dyadicScale R ^ (4 * k + 100)))
    (hω : 1 / dyadicScale R ^ (34 * k + 1454) ≤ omega) :
    2 * p.precisionFactor T d alpha r * scalarGridError R k ≤ omega ∧
      4 * p.lip d r * T ≤ omega * (2 : ℝ) ^ scalarGridDepth R k ∧
      p.h * (1 + 1 / (alpha * alpha)) * scalarGridError R k ≤ d ∧
      scalarGridError R k ≤ alpha ∧ scalarGridError R k ≤ 1 := by
  let B := dyadicScale R
  let M := B ^ (4 * k + 100)
  let q := scalarGridError R k
  let W := B ^ (34 * k + 1454)
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hM : 1 ≤ M := hp.scale
  have hM0 : 0 < M := by linarith
  have hW : 0 < W := by positivity
  have hq : 0 < q := by unfold q scalarGridError; positivity
  have hqEq : q = 1 / (B ^ 6 * M ^ 7 * W) := by
    unfold q scalarGridError M W B
    rw [← pow_mul, ← pow_add, ← pow_add]
    rw [show 62*k+2160 = 6+(4*k+100)*7+(34*k+1454) by omega]
  have hdepth : (2 : ℝ) ^ scalarGridDepth R k = B ^ 4 * M ^ 6 * W := by
    unfold scalarGridDepth M W B
    rw [← dyadicScale_pow, ← pow_mul, ← pow_add, ← pow_add]
    rw [show 58*k+2058 = 4+(4*k+100)*6+(34*k+1454) by omega]
  have hgrid : 2 * p.precisionFactor T d alpha r * q ≤ omega := by
    have hfactor : 2 * p.precisionFactor T d alpha r ≤ B ^ 6 * M ^ 7 := by
      calc
        _ ≤ 28 * M ^ 7 := by linarith [hp.precisionFactor_le]
        _ ≤ _ := mul_le_mul_of_nonneg_right (constant_le_power hB (by norm_num)) (by positivity)
    calc
      _ ≤ B ^ 6 * M ^ 7 * q := mul_le_mul_of_nonneg_right hfactor hq.le
      _ = 1 / W := by rw [hqEq]; field_simp
      _ ≤ _ := hω
  have hbis : 4 * p.lip d r * T ≤ omega * (2 : ℝ) ^ scalarGridDepth R k := by
    have hfactor : 4 * p.lip d r * T ≤ B ^ 4 * M ^ 6 := hp.bisFactor_le.trans
      (mul_le_mul_of_nonneg_right (constant_le_power hB (by norm_num)) (by positivity))
    calc
      _ ≤ B ^ 4 * M ^ 6 := hfactor
      _ = (1 / W) * (2 : ℝ) ^ scalarGridDepth R k := by rw [hdepth]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hω (by positivity)
  have hqM : q ≤ 1 / M := by
    apply div_le_div_of_nonneg_left zero_le_one hM0
    exact pow_le_pow_right₀ hB1 (by omega)
  have hdM : 1 / M ≤ d := by
    apply (div_le_iff₀ hM0).2
    have h := (div_le_iff₀ hp.d_pos).1 hp.d_inv
    linarith [mul_comm M d]
  have haM : 1 / M ≤ alpha := by
    apply (div_le_iff₀ hM0).2
    have h := (div_le_iff₀ hp.alpha_pos).1 hp.alpha_inv
    linarith [mul_comm M alpha]
  have hlower : p.h * (1 + 1 / (alpha * alpha)) * q ≤ 1 / M := by
    have hden : 2 * M ^ 4 ≤ B ^ (62 * k + 2160) := by
      calc
        _ ≤ B * M ^ 4 := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = B ^ ((4 * k + 100) * 4 + 1) := by unfold M; rw [← pow_mul, pow_succ']
        _ ≤ _ := pow_le_pow_right₀ hB1 (by omega)
    calc
      _ ≤ 2 * M ^ 3 * q := mul_le_mul_of_nonneg_right hp.lowerFactor_le hq.le
      _ ≤ 1 / M := by
        apply (le_div_iff₀ hM0).2
        rw [show 2 * M ^ 3 * q * M = (2 * M ^ 4) / B ^ (62 * k + 2160) by
          unfold q scalarGridError B; ring]
        exact (div_le_one (pow_pos hB0 _)).2 hden
  exact ⟨hgrid,hbis,hlower.trans hdM,hqM.trans haM,hqM.trans (div_le_one hM0 |>.2 hM)⟩

end BlockFlow.Ipm.Driver
