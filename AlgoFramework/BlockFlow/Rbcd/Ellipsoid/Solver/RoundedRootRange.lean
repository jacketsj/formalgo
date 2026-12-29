import BlockFlow.Rbcd.Ellipsoid.Solver.RoundedRange
import BlockFlow.Rbcd.Ellipsoid.Solver.Normalize
import BlockFlow.Rbcd.Ellipsoid.Solver.RootAccuracy

/-! Uniform root precision for every reached state. If starting
and retained radii are bounded by public dyadic exponents, the
normalized cut and factor-growth estimate suffice for a fixed
bisection schedule for every visit. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : Nat}

def rootExponent (n B k : Nat) : Nat := B+4*k+n

private theorem dim_le_pow (n : Nat) : (n:ℝ) ≤ (2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    have hp : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    linarith

-- Sketch: Normalize the oracle direction. The support bound is
-- at least r, and the transpose upper estimate times n is bounded
-- by one larger dyadic exponent. Thus the actual bisection has
-- the relative error certificate with the same public precision
-- on every permitted iteration.
theorem root_range (b : OrthonormalBasis (Fin n) ℝ E) {s : State E} {u a : E} {r : ℝ}
    (hr : 0<r) (hs : s.Valid u r) (ha : a≠0) {B i M : Nat}
    (hlo : ((2:ℝ)^B)⁻¹ ≤ r) (hup : TransposeBound s ((2:ℝ)^(B+4*i)))
    (hM : rootExponent n B i≤M) :
    RootClose (n:ℝ) (cutMass s.factor s.transpose (normalized b a))
      (evalExact (Root.rootM n M (cutMass s.factor s.transpose (normalized b a)))) := by
  obtain ⟨_,h1,h2⟩ := normalized_spec b ha (0:E)
  have hn : normalized b a≠0 := by intro he; rw [he,norm_zero] at h1; norm_num at h1
  have hp := pullback_ne_zero hr hs hn
  apply Root.rootM_close _ _ _ (cutMass_pos hs.1 hp)
  · rw [cutMass_eq hs.1,Real.sqrt_sq (norm_nonneg _)]
    calc
      _ ≤ ((2:ℝ)^B)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by unfold rootExponent at hM; omega))
      _ ≤ r := hlo
      _ ≤ r*‖normalized b a‖ := by simpa using mul_le_mul_of_nonneg_left h1 hr.le
      _ ≤ _ := transpose_lower hr hs hn
  · rw [cutMass_eq hs.1,Real.sqrt_sq (norm_nonneg _)]
    have hn' : (n:ℝ)≤2^n := dim_le_pow n
    calc
      _ ≤ (2:ℝ)^(B+4*i)*‖normalized b a‖ := hup _
      _ ≤ (2:ℝ)^(B+4*i)*(2:ℝ)^n := mul_le_mul_of_nonneg_left (h2.trans hn') (by positivity)
      _ = (2:ℝ)^(rootExponent n B i) := by unfold rootExponent; rw [pow_add (2:ℝ) (B+4*i) n]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hM

theorem advance_bound_pow {s : State E} {a : E} {z : ℝ} {B i : Nat}
    (hd : 2≤Module.finrank ℝ E) (ha : s.transpose a≠0)
    (h : TransposeBound s ((2:ℝ)^(B+4*i))) :
    TransposeBound (roundedAdvance s a z) ((2:ℝ)^(B+4*(i+1))) := by
  rw [show B+4*(i+1)=B+4*i+4 by omega,pow_add,mul_comm]
  norm_num
  exact rounded_bound (z:=z) hd ha h

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
