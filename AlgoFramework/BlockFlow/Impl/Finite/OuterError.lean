import BlockFlow.Impl.Finite.RoundInvariant
import BlockFlow.Ipm.Driver.LinearProblem
import BlockFlow.Ipm.GridTrim.FinerWord
import BlockFlow.Ipm.Driver.CutDegree

/-! The common outer grid is fine enough for both the one-sided
primal quotient and the sparse signed price quotients at every
scheduled refinement. The error envelopes are independent of
solver conditioning and cut quality. -/

namespace BlockFlow.Impl.Finite.Outer

open BlockFlow.Ipm.Driver BlockFlow.Ipm.GridTrim BlockFlow.Gen BlockFlow.Gen.Curvature
open BlockFlow.Ipm.Loop Finset

variable {I : BlockInstance}

/-- A positive point in the scheduled coordinate range remains
positive after losing at most one outer grid unit. The relative
error is at most B^-202. -/
-- Sketch: The absolute error at scale at least B^240 is bounded
-- by B^-227, then divide by the B^-25 coordinate lower bound.
theorem primal_round_error {R : ℝ} (hR : 2 ≤ R) {S : ℕ} (hS : sharpGrid R ≤ S)
    {X Z : I.Coord → ℝ} (hX : ∀ i, 1/dyadicScale R^25 ≤ X i)
    (hd : ∀ i, Z i ≤ X i ∧ X i-Z i<1/(S:ℝ)) :
    I.Pos Z ∧ ∀ i, |Z i/X i-1|  ≤  1/dyadicScale R^202 := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 < B := by linarith
  have hS' : B^240 ≤ (S:ℝ) := by rw [←sharpGrid_cast R]; exact_mod_cast hS
  have hu : 1/(S:ℝ)  ≤  1 / B^227 :=
    (div_le_div_of_nonneg_left zero_le_one (by positivity) hS').trans
      (inv_power_le_of_le hB (by decide))
  have hη := eta_small hB
  have hη' : 1 / B^202  ≤  1/2 := hη.trans (by norm_num)
  have hrel (i : I.Coord) : |Z i-X i|  ≤  (1 / B^202)*X i := by
    rw [abs_of_nonpos (sub_nonpos.mpr (hd i).1), neg_sub]
    calc
      X i-Z i  ≤  1 / B^227 := (hd i).2.le.trans hu
      _ = (1 / B^202)*(1 / B^25) := by field_simp
      _  ≤  _ := mul_le_mul_of_nonneg_left (hX i) (by positivity)
  have hpos (i : I.Coord) : 0 < X i := (by positivity : 0 < 1 / B^25).trans_le (hX i)
  refine ⟨?_,?_⟩
  · intro i
    have h := mul_le_mul_of_nonneg_right hη' (hpos i).le
    linarith [(abs_le.mp (hrel i)).1,hpos i]
  · intro i
    rw [show Z i/X i-1 = (Z i-X i)/X i by field_simp [(hpos i).ne'],abs_div,
      abs_of_pos (hpos i)]
    exact (div_le_iff₀ (hpos i)).mpr (hrel i)

/-- The hierarchy's actual overlap bound fits within eight
powers of the data scale, independent of the risk exponent. -/
-- Sketch: Use the linear logarithmic overlap bound and B≥2.
theorem overlap_eight {R : ℝ} (hR : 2 ≤ R) : (cutOverlap R:ℝ)  ≤  dyadicScale R^8 := by
  have hB := hR.trans (le_dyadicScale R)
  have ho : (cutOverlap R:ℝ)  ≤  112 * (scaleBits R:ℝ) := by exact_mod_cast cutOverlap_le hR
  have h112 : (112:ℝ)  ≤  dyadicScale R^7 := constant_le_power hB (by norm_num)
  simpa [pow_succ] using ho.trans (mul_le_mul h112 (bits_le_dyadic R) (by positivity) (by positivity))

/-- Uniform small price-coordinate errors at the finite grid
imply a weighted adjoint perturbation at most B^-214. -/
-- Sketch: Bound the coordinate count by 3B, coordinate magnitudes
-- by B^10, adjoint amplification by B^3 and local error by B^10/S.
theorem weighted_round_error (d : LinearProblem I) {S D : ℕ} (hS : sharpGrid d.R ≤ S)
    (hD : (D:ℝ) ≤ dyadicScale d.R^8) (Z : I.Coord → ℝ)
    (hZ : ∀ i, |Z i| ≤ dyadicScale d.R^10) (y z : I.Row → ℝ)
    (hy : ∀ i, |y i-z i| ≤ (2 * (D:ℝ)+1)/S) :
    ∑ i, |Z i*(I.AT y i-I.AT z i)|  ≤  1/dyadicScale d.R^214 := by
  let B := dyadicScale d.R
  have hB : 2 ≤ B := d.data.two_le.trans (le_dyadicScale d.R)
  have hB0 : 0 < B := by linarith
  have hd := d.data.mono (le_dyadicScale d.R)
  have hS' : B^240 ≤ (S:ℝ) := by rw [←sharpGrid_cast d.R]; exact_mod_cast hS
  have he0 : 0 ≤ (2 * (D:ℝ)+1)/S := by positivity
  have he : (2 * (D:ℝ)+1)/S  ≤  B^10/S := by
    have h8 : 1 ≤ B^8 := one_le_pow₀ (by linarith)
    have h4 : 3 ≤ B^2 := by nlinarith
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc
      _  ≤  3*B^8 := by linarith
      _  ≤  B^2 * B^8 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  have hcard : (Fintype.card I.Coord:ℝ)  ≤  B^3 := calc
    _  ≤  3*(I.m:ℝ) := card_coord_le I
    _  ≤  3*B := by linarith [hd.edges_le]
    _  ≤  B^2 * B := mul_le_mul_of_nonneg_right (by nlinarith) hB0.le
    _ = _ := by ring
  have hamp : 3+B ≤ B^3 := calc
    _  ≤  3*B := by linarith
    _  ≤  B^2 * B := mul_le_mul_of_nonneg_right (by nlinarith) hB0.le
    _ = _ := by ring
  calc
    _  ≤  (Fintype.card I.Coord:ℝ)*B^10*((3+B)*((2 * (D:ℝ)+1)/S)) :=
      weighted_price_error hB0.le he0 (by positivity) hd.coeff_le Z hZ y z hy
    _  ≤  B^3*B^10*(B^3*(B^10/S)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right hcard (by positivity)
      · exact mul_le_mul hamp he he0 (by positivity)
      · positivity
      · positivity
    _ = B^26/S := by ring
    _  ≤  B^26/B^240 := div_le_div_of_nonneg_left (by positivity) (by positivity) hS'
    _ = _ := by field_simp [B] <;> rfl

/-- The primal and price perturbation budgets together consume at
most the residual margin reserved by the accepted solve. -/
-- Sketch: The scheduled Γ ≤ 9m implies Γ ≤ 3√(mΓ); the lower bound
-- Γ≥B^-169 implies √(mΓ)≥B^-85. Both error terms fit separately.
theorem round_residual_budget {B Γ m : ℝ} (hB : 2 ≤ B) (hm : 1 ≤ m) (hmB : m ≤ B)
    (hlo : 1 / B^169 ≤ Γ) (hhi : Γ ≤ 9*m) :
    (1 / B^202)*(3*m) + 1 / B^214  ≤  Real.sqrt (m*Γ) := by
  have hb : 0 < B := by linarith
  have hg : 0 < Γ := (by positivity : 0 < 1 / B^169).trans_le hlo
  have hΓ : Γ  ≤  3*Real.sqrt (m*Γ) := by
    have hh : Γ^2  ≤  9*(m*Γ) := by nlinarith
    have hr := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_sq hg.le,show (9:ℝ)*(m*Γ)=3^2 * (m*Γ) by ring,
      Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)] at hr
    exact hr
  have hr0 : 1 / B^85 ≤ Real.sqrt (m*Γ) := by
    have he : (1 / B^85)^2 ≤ m*Γ := calc
      _ = 1 / B^170 := by field_simp
      _  ≤  1 / B^169 := inv_power_le_of_le hB (by decide)
      _  ≤  Γ := hlo
      _  ≤  m*Γ := by nlinarith
    have hr := Real.sqrt_le_sqrt he
    rwa [Real.sqrt_sq (by positivity)] at hr
  have hp : 1 / B^214 ≤ (1 / B^85)/2 := by
    have h2 : (2:ℝ) ≤ B^129 := constant_le_power hB (by norm_num)
    calc
      _ = (1 / B^85)*(1 / B^129) := by field_simp
      _  ≤  (1 / B^85)*(1/2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) h2) (by positivity)
      _ = _ := by ring
  have hη := eta_budget hB hmB hlo
  linarith

end BlockFlow.Impl.Finite.Outer
