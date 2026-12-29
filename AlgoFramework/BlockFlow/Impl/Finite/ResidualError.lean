import Engine.FixedGridResidual
import BlockFlow.Rbcd.Scalar.GridColumnExact
import BlockFlow.Gen.BregGrid.Regularizer

/-!
# Outward finite residual error

The numerical checker uses the same primitive coefficient truncation
as the trial, but evaluates its residuals independently of the chosen
local responses. Exact squared-grid dot products have only static
coefficient error. A guarded rational barrier has a polynomial error
bound in the public magnitude and inverse denominator margin.
-/

namespace BlockFlow.Impl.Finite

open BlockFlow BlockFlow.Rbcd BlockFlow.Rbcd.ScalarData BlockFlow.Gen.BregGrid
open Engine.FixedGrid Engine.FixedGrid.Residual Finset

/-- Reference exact squared-grid signed dot, including any zero terms. -/
noncomputable def fullDot {k : Nat} (n : Nat) (a : Fin k → ℝ) (v : Fin k → Parts) : Parts :=
  (Dot.totals n (List.ofFn fun i => (truncateReal n (a i),v i,v i))).1

theorem fullDot_value {k n : Nat} (hn : 0 < n) (a : Fin k → ℝ) (v : Fin k → Parts) :
    squaredValue n (fullDot n a v) = ∑ i, value n (truncateReal n (a i))*value n (v i) := by
  unfold fullDot squaredValue value
  rw [Dot.rawDot_real hn,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply]
  push_cast
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  apply sum_congr rfl
  intro i _
  unfold value
  field_simp

/-- Only the static coefficient rounding contributes dot error. -/
theorem fullDot_error {k n : Nat} (hn : 0 < n) {M : ℝ} (hM : 1 ≤ M)
    (hk : (k : ℝ) ≤ M) (a : Fin k → ℝ) (v : Fin k → Parts)
    (hv : ∀ i, |value n (v i)| ≤ M) :
    |squaredValue n (fullDot n a v)-∑ i, a i*value n (v i)|≤M^2*(1/(n : ℝ)) := by
  let q := 1/(n : ℝ)
  have hq : 0≤q := by positivity
  rw [fullDot_value hn,← sum_sub_distrib]
  have he (i : Fin k) :
      |value n (truncateReal n (a i))*value n (v i)-a i*value n (v i)|≤M*q := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_mul (truncateReal_bound hn (a i)).2.le (hv i) (abs_nonneg _) hq).trans_eq
      (mul_comm _ _)
  calc
    _ ≤ ∑ i, |value n (truncateReal n (a i))*value n (v i)-a i*value n (v i)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, M*q := sum_le_sum fun i _ => he i
    _ = k*(M*q) := by simp
    _ ≤ M*(M*q) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by unfold q; ring

/-- The product of the rounded regularizer coefficient and its finite
dyadic value differs from the true product by a small grid error. -/
theorem muH_grid_error {n : Nat} (hn : 0 < n) {M μ : ℝ} (hM : 1 ≤ M)
    (hμ : |μ| ≤ 1) (v : Parts) (hv : |value n v| ≤ M) :
    |value n (truncateReal n μ)*value n (Dyadic.forward n v)-μ*H (value n v)|
      ≤ 3*M*(1/(n : ℝ)) := by
  let q := 1/(n : ℝ)
  have hq : 0≤q := by positivity
  have hnR : (1 : ℝ)≤n := by exact_mod_cast hn
  have hq1 : q≤1 := (div_le_one (by positivity)).mpr hnR
  have he := Dot.product_error (truncateReal_bound hn μ).2.le
    (forward_error hn v).le (hμ.trans hM) ((abs_H_le_abs _).trans hv)
  have hh : q*q≤M*q := mul_le_mul_of_nonneg_right (hq1.trans hM) hq
  change _ ≤ 3*M*q
  change _ ≤ q*q+M*q+q*M at he
  linarith

/-- Static h rounding perturbs the affine denominator by at most one
grid unit times the current coordinate bound. -/
theorem denom_grid_error {n : Nat} (hn : 0 < n) {h M : ℝ} (v : Parts)
    (hv : |value n v| ≤ M) :
    |(1+value n (truncateReal n h)*value n v)-(1+h*value n v)| ≤ M*(1/(n : ℝ)) := by
  rw [show (1+value n (truncateReal n h)*value n v)-(1+h*value n v) =
    (value n (truncateReal n h)-h)*value n v by ring,abs_mul]
  exact (mul_le_mul (truncateReal_bound hn h).2.le hv (abs_nonneg _) (by positivity)).trans_eq
    (mul_comm _ _)

/-- A uniformly guarded barrier approximation. All coefficient
rounding and the final quotient are included. -/
theorem barrier_grid_error {n : Nat} (hn : 0 < n) {M f b h : ℝ} (hM : 1 ≤ M)
    (hb : |b|≤M) (v : Parts) (hv : |value n v| ≤ M)
    (hd : 1/(8*M)≤1+h*value n v)
    (hd' : 1/(4*M)≤1+value n (truncateReal n h)*value n v) :
    |value n (barrierFraction n (add (truncateReal n f) (truncateReal n b))
      (truncateReal n b) (n,0) (truncateReal n h) v) -
      (f+b-b/(1+h*value n v))| ≤ 64*M^4*(1/(n : ℝ)) := by
  let q := 1/(n : ℝ)
  let bg := value n (truncateReal n b)
  let fg := value n (truncateReal n f)
  let d := 1+h*value n v
  let dg := 1+value n (truncateReal n h)*value n v
  let z := barrierFraction n (add (truncateReal n f) (truncateReal n b))
      (truncateReal n b) (n,0) (truncateReal n h) v
  have hq : 0≤q := by positivity
  have hdpos : 0<d := (by positivity : 0<1/(8*M)).trans_le hd
  have hgpos : 0<dg := (by positivity : 0<1/(4*M)).trans_le hd'
  have h1 : value n (n,0)=1 := by
    have hnR : (n : ℝ)≠0 := by exact_mod_cast hn.ne'
    simp [value,raw,hnR]
  have hz := barrierFraction_error hn (add (truncateReal n f) (truncateReal n b))
    (truncateReal n b) (n,0) (truncateReal n h) v (by simp [h1]) hgpos.ne'
  rw [value_add,h1,div_one] at hz
  change |value n z-(fg+bg-bg/dg)|<q at hz
  have hbg : |bg-b|≤q := (truncateReal_bound hn b).2.le
  have hfg : |fg-f|≤q := (truncateReal_bound hn f).2.le
  have hdif : |d-dg|≤M*q := by rw [abs_sub_comm]; exact denom_grid_error hn v hv
  have hinv : 1/dg≤4*M := by
    apply (div_le_iff₀ hgpos).mpr
    have h := (div_le_iff₀ (by positivity : 0<4*M)).mp hd'
    linarith [mul_comm dg (4*M)]
  have hinv2 : 1/d≤8*M := by
    apply (div_le_iff₀ hdpos).mpr
    have h := (div_le_iff₀ (by positivity : 0<8*M)).mp hd
    linarith [mul_comm d (8*M)]
  have hprod : 1/(dg*d)≤32*M^2 := by
    rw [← one_div_mul_one_div]
    calc
      _ ≤ (4*M)*(8*M) := mul_le_mul hinv hinv2 (by positivity) (by positivity)
      _ = _ := by ring
  have hquot : |bg/dg-b/d|≤4*M*q+32*M^4*q := by
    rw [show bg/dg-b/d = (bg-b)/dg+b*(d-dg)/(dg*d) by field_simp [hdpos.ne',hgpos.ne']; ring]
    calc
      _ ≤ |(bg-b)/dg|+|b*(d-dg)/(dg*d)| := abs_add_le _ _
      _ = |bg-b| * (1/dg) + |b| * |d-dg| * (1/(dg*d)) := by
        rw [abs_div,abs_div,abs_mul,abs_of_pos hgpos,abs_of_pos (mul_pos hgpos hdpos)]
        ring
      _ ≤ q*(4*M)+(M*(M*q))*(32*M^2) := add_le_add
        (mul_le_mul hbg hinv (by positivity) hq)
        (mul_le_mul (mul_le_mul hb hdif (abs_nonneg _) (by linarith)) hprod (by positivity) (by positivity))
      _ = _ := by ring
  have hM4 : 1≤M^4 := one_le_pow₀ hM
  have hM14 : M≤M^4 := by simpa using pow_le_pow_right₀ hM (show 1≤4 by decide)
  have hsmall : q≤M^4*q := by simpa using mul_le_mul_of_nonneg_right hM4 hq
  have hsmall' : M*q≤M^4*q := mul_le_mul_of_nonneg_right hM14 hq
  have hrest : |(fg+bg-bg/dg)-(f+b-b/d)|≤2*q+4*M*q+32*M^4*q := by
    rw [show (fg+bg-bg/dg)-(f+b-b/d)=(fg-f)+(bg-b)-(bg/dg-b/d) by ring]
    calc
      _ ≤ |(fg-f)+(bg-b)|+|bg/dg-b/d| := abs_sub _ _
      _ ≤ (q+q)+(4*M*q+32*M^4*q) := add_le_add
        ((abs_add_le _ _).trans (add_le_add hfg hbg)) hquot
      _ = _ := by ring
  change |value n z-(f+b-b/d)|≤_
  exact (abs_sub_le _ (fg+bg-bg/dg) _).trans ((add_le_add hz.le hrest).trans (by linarith))

end BlockFlow.Impl.Finite
