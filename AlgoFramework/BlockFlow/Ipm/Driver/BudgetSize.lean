import BlockFlow.Ipm.Driver.ToleranceSize
import BlockFlow.Ipm.Driver.InitialBudget
import BlockFlow.Rbcd.Budget.Stopping

/-!
# L5: leading near-linear budget and scalar coefficient sizes

Paper §5.2. The dimension plus movement estimates give
U≤(19·overlap+1200ℓ+25)(n+m). The rate therefore retains the
near-linear dependence on graph size and on sparse overlap.
Polynomial bounds on U, the rate and scalar barrier coefficients
are used solely to size the logarithmic precision caps.
-/

namespace BlockFlow.Ipm.Driver

open BlockFlow.Rbcd.Budget BlockFlow.Gen BlockFlow.Gen.CutCoords

variable {I : BlockInstance}

/-- The near-linear U estimate under sparse overlap. -/
-- Sketch: Use refineDimension≤(overlap+4)(n+m), replace each factor m
-- by n+m in the remaining nonnegative terms, and collect coefficients.
theorem refinementU_le_size (cuts : List (Finset (Fin (I.n + I.m)))) {overlap : ℕ}
    (hoverlap : Overlap cuts overlap) (hnonempty : ∀ C ∈ cuts, C.Nonempty)
    (p : RefineParameters) (hell : 0 ≤ p.ell) :
    refinementU I cuts.length p (2 * overlap + 1) ≤
      (19 * (overlap : ℝ) + 1200 * p.ell + 25) * (I.n + I.m) := by
  have hm : (I.m : ℝ) ≤ I.n + I.m := by linarith [Nat.cast_nonneg (α := ℝ) I.n]
  unfold refinementU
  calc
    _ ≤ ((overlap : ℝ) + 4) * (I.n + I.m) + 1200 * (I.n + I.m) * p.ell +
        9 * (I.n + I.m) * (2 * overlap + 1) + 12 * (I.n + I.m) := by
      gcongr
      exact refineDimension_le_overlap cuts hoverlap hnonempty
    _ = _ := by ring

/-- U is at least one in every nonempty refinement solve. -/
-- Sketch: The final 12m term suffices; all remaining terms are nonnegative.
theorem refinementU_ge_one (I : BlockInstance) (hm : 1 ≤ (I.m : ℝ)) (nCuts : ℕ)
    {p : RefineParameters} (hell : 0 ≤ p.ell) {b : ℝ} (hb : 0 ≤ b) :
    1 ≤ refinementU I nCuts p b := by
  unfold refinementU
  have hd : 0 ≤ refineDimension I nCuts := by unfold refineDimension; positivity
  have h1 : 0 ≤ 1200 * I.m * p.ell := by positivity
  have h2 : 0 ≤ 9 * I.m * b := by positivity
  linarith

/-- The rough polynomial bound U≤B^(k+20), used for precision only. -/
-- Sketch: Bound overlap and ℓ by B^k and B^(k+8);
-- the bracket in refinementU_le_size is ≤1244·B^(k+8)≤B^(k+19).
theorem refinementU_power {R : ℝ} (hR : 2 ≤ R) {k overlap : ℕ}
    (hsize : (I.n + I.m : ℝ) ≤ R) (hO : (overlap : ℝ) ≤ dyadicScale R ^ k)
    (cuts : List (Finset (Fin (I.n + I.m))))
    (hoverlap : Overlap cuts overlap) (hnonempty : ∀ C ∈ cuts, C.Nonempty)
    (p : RefineParameters) (hell : 0 ≤ p.ell) (hellB : p.ell ≤ dyadicScale R ^ (k + 8)) :
    refinementU I cuts.length p (2 * overlap + 1) ≤ dyadicScale R ^ (k + 20) := by
  let B := dyadicScale R
  have hB : 2 ≤ B := hR.trans (le_dyadicScale R)
  have hB0 : 0 ≤ B := by linarith
  have hO' := hO.trans (pow_le_pow_right₀ (show 1 ≤ B by linarith) (show k ≤ k + 8 by omega))
  have hpow : 1 ≤ B ^ (k + 8) := one_le_pow₀ (by linarith)
  have hC : (1244 : ℝ) ≤ B ^ 11 := constant_le_power hB (by norm_num)
  have hbr : 19 * (overlap : ℝ) + 1200 * p.ell + 25 ≤ B ^ (k + 19) := calc
    _ ≤ B ^ (k + 8) * 1244 := by linarith only [hO', hellB, hpow]
    _ ≤ B ^ (k + 8) * B ^ 11 := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by rw [← pow_add]
  calc
    _ ≤ (19 * (overlap : ℝ) + 1200 * p.ell + 25) * (I.n + I.m) :=
      refinementU_le_size cuts hoverlap hnonempty p hell
    _ ≤ B ^ (k + 19) * B := mul_le_mul hbr (hsize.trans (le_dyadicScale R))
      (by positivity) (pow_nonneg hB0 _)
    _ = _ := by rw [← pow_succ]

/-- The sparse row-mass bound is at most B^(k+2). -/
-- Sketch: 2·overlap+1≤3B^k≤B^(k+2).
theorem sparse_rowMass_power {B : ℝ} (hB : 2 ≤ B) {k overlap : ℕ}
    (hO : (overlap : ℝ) ≤ B ^ k) :
    2 * (overlap : ℝ) + 1 ≤ B ^ (k + 2) := by
  have hb : 1 ≤ B ^ k := one_le_pow₀ (by linarith)
  calc
    _ ≤ B ^ k * 3 := by linarith only [hO, hb]
    _ ≤ B ^ k * B ^ 2 := mul_le_mul_of_nonneg_left (constant_le_power hB (by norm_num))
      (by positivity)
    _ = _ := by rw [← pow_add]

/-- Rough polynomial rate bound for the precision estimates. -/
-- Sketch: 200(800+300s)≤220000·B^(k+2)≤B^(k+20).
-- Multiply by U≤B^(k+20).
theorem rate_power {B U s : ℝ} (hB : 2 ≤ B) {k : ℕ}
    (hU : 0 ≤ U) (hUB : U ≤ B ^ (k + 20)) (hs : s ≤ B ^ (k + 2)) :
    rate U s ≤ B ^ (2 * k + 40) := by
  have hB0 : 0 ≤ B := by linarith
  have hb : 1 ≤ B ^ (k + 2) := one_le_pow₀ (by linarith)
  have hC : (220000 : ℝ) ≤ B ^ 18 := constant_le_power hB (by norm_num)
  have hfactor : 200 * (800 + 300 * s) ≤ B ^ (k + 20) := calc
    _ ≤ B ^ (k + 2) * 220000 := by linarith only [hs, hb]
    _ ≤ B ^ (k + 2) * B ^ 18 := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by rw [← pow_add]
  unfold rate
  rw [show 2 * k + 40 = (k + 20) + (k + 20) by omega]
  exact mul_le_power hB0 hfactor hUB hU

/-- The scalar barrier coefficients used by scalarData_num are bounded
below by B^(-k-10) and above by B⁸⁷. -/
-- Sketch: αh≤B^(k+6)·B⁴, and 1/(αh)≤1/h≤B⁸⁵.
-- Multiplying the latter by m+1≤B² gives Bmax.
theorem scalar_coefficient_sizes {p : RefineParameters} {B m : ℝ} {k : ℕ}
    (hB : 2 ≤ B) (hmB : m ≤ B) (hp : ParameterSizes p B k) :
    1 / B ^ (k + 10) ≤ 1 / (p.alpha * p.h) ∧
      (m + 1) / (p.alpha * p.h) ≤ B ^ 87 := by
  have hB0 : 0 < B := by linarith
  have hh0 : 0 < p.h := lt_of_lt_of_le (by positivity) hp.h_lower
  have ha0 : 0 < p.alpha := by linarith [hp.alpha_lower]
  have hh4 : p.h ≤ B ^ 4 := hp.h_upper.trans (constant_le_power hB (by norm_num))
  have hah : p.alpha * p.h ≤ B ^ (k + 10) :=
    mul_le_power (a := k + 6) (b := 4) hB0.le hp.alpha_upper hh4 hh0.le
  refine ⟨one_div_le_one_div_of_le (mul_pos ha0 hh0) hah, ?_⟩
  have hahlo : p.h ≤ p.alpha * p.h := by
    simpa using mul_le_mul_of_nonneg_right hp.alpha_lower hh0.le
  have hbmin : 1 / (p.alpha * p.h) ≤ B ^ 85 :=
    (one_div_le_one_div_of_le hh0 hahlo).trans (inv_le_power hB0 hp.h_lower)
  have hmp : m + 1 ≤ B ^ 2 := calc
    _ ≤ 2 * B := by linarith
    _ ≤ B ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hB hB0.le
  calc
    _ = (m + 1) * (1 / (p.alpha * p.h)) := by ring
    _ ≤ B ^ 87 := mul_le_power (a := 2) (b := 85) hB0.le hmp hbmin (by positivity)

end BlockFlow.Ipm.Driver
