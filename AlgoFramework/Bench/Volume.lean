import Bench.Cuts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

namespace EllipsoidCuts

/-- The product of the parallel scale and all perpendicular scales. -/
noncomputable def axisRatio (m : ℕ) : ℝ :=
  let n : ℝ := m
  (n / (n + 1)) * (n / Real.sqrt (n^2 - 1)) ^ (m - 1)

theorem axisRatio_pos (m : ℕ) (hm : 2 ≤ m) : 0 < axisRatio m := by
  let n : ℝ := m
  have hn : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hm
  have hn0 : 0 < n := by linarith
  have hd : 0 < n^2 - 1 := by nlinarith
  change 0 < (n / (n + 1)) * (n / Real.sqrt (n^2 - 1)) ^ (m - 1)
  positivity

theorem log_axisRatio (m : ℕ) (hm : 2 ≤ m) :
    Real.log (axisRatio m) ≤ -1 / (2 * ((m : ℝ) + 1)) := by
  let n : ℝ := m
  have hn : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hm
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n + 1 := by linarith
  have hd : 0 < n^2 - 1 := by nlinarith
  let s := Real.sqrt (n^2 - 1)
  have hs : 0 < s := Real.sqrt_pos.2 hd
  have hs2 : s^2 = n^2 - 1 := Real.sq_sqrt hd.le
  have hparallel : Real.log (n / (n + 1)) ≤ -1 / (n + 1) := by
    calc
      _ ≤ n / (n+1) - 1 := Real.log_le_sub_one_of_pos (div_pos hn0 hn1)
      _ = _ := by field_simp; ring
  have hperp : 2 * Real.log (n / s) ≤ 1 / (n^2 - 1) := by
    calc
      _ = Real.log ((n / s)^2) := by rw [Real.log_pow]; norm_num
      _ = Real.log (n^2 / (n^2 - 1)) := by rw [div_pow, hs2]
      _ ≤ n^2 / (n^2 - 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = _ := by field_simp; ring
  have hcast : ((m - 1 : ℕ) : ℝ) = n - 1 := by
    dsimp [n]
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  have hscaled := mul_le_mul_of_nonneg_left hperp (show 0 ≤ n - 1 by linarith)
  have hcancel : (n - 1) * (1 / (n^2 - 1)) = 1 / (n + 1) := by
    field_simp
    ring
  rw [hcancel] at hscaled
  change Real.log ((n / (n + 1)) * (n / s) ^ (m - 1)) ≤ -1 / (2 * (n + 1))
  rw [Real.log_mul (div_pos hn0 hn1).ne' (pow_pos (div_pos hn0 hs) _).ne',
    Real.log_pow, hcast]
  have heq : -1 / (2 * (n + 1)) = (-1 / (n + 1)) / 2 := by
    field_simp
  rw [heq]
  simp only [div_eq_mul_inv, neg_mul, one_mul] at hparallel hscaled ⊢
  nlinarith only [hparallel, hscaled]

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def cutLinear (m : ℕ) (e : E) : E →ₗ[ℝ] E :=
  let n : ℝ := m
  let proj := (innerₗ E e).smulRight e
  (n / (n+1)) • proj + (n / Real.sqrt (n^2 - 1)) • (LinearMap.id - proj)

private theorem cutLinear_apply (m : ℕ) (e u : E) :
    cutLinear m e u =
      (((m : ℝ) / ((m : ℝ) + 1)) * ⟪u, e⟫_ℝ) • e +
        ((m : ℝ) / Real.sqrt ((m : ℝ)^2 - 1)) • (u - ⟪u, e⟫_ℝ • e) := by
  have hinner : innerₗ E e u = ⟪u, e⟫_ℝ := real_inner_comm _ _
  simp [cutLinear, hinner, smul_smul]

theorem cutMap_eq_shift_add_linear (m : ℕ) (e u : E) :
    cutMap m e u = -(1 / ((m : ℝ) + 1)) • e + cutLinear m e u := by
  rw [cutLinear_apply]
  simp only [cutMap, add_smul, add_assoc]

/-- The linear part of the normalized cut has one eigenvalue along the
normal and one equal eigenvalue in each perpendicular axis. -/
theorem det_cutLinear [FiniteDimensional ℝ E] {e : E} (he : ‖e‖ = 1)
    {p : ℕ} (hdim : Module.finrank ℝ E = p + 1) :
    LinearMap.det (cutLinear (p + 1) e) = axisRatio (p + 1) := by
  classical
  let S : Set (Fin (p+1)) := {0}
  haveI : Subsingleton S := Set.subsingleton_singleton.coe_sort
  have horth : Orthonormal ℝ (S.restrict (fun _ => e)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact he
  obtain ⟨b, hbe⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (by simpa using hdim)
  have hb : b 0 = e := hbe 0 (by simp [S])
  let n : ℝ := (p + 1 : ℕ)
  let f : Fin (p+1) → ℝ := Fin.cons (n / (n + 1))
    (fun _ : Fin p => n / Real.sqrt (n^2 - 1))
  have haxis (j : Fin (p+1)) : cutLinear (p+1) e (b j) = f j • b j := by
    induction j using Fin.cases with
    | zero =>
      rw [hb, cutLinear_apply, real_inner_self_eq_norm_sq, he]
      simp [f, n]
    | succ j =>
      have hp : ⟪b j.succ, e⟫_ℝ = 0 := by
        rw [← hb]
        exact b.orthonormal.inner_eq_zero (Fin.succ_ne_zero _)
      rw [cutLinear_apply, hp]
      simp [f, n]
  have hmatrix : LinearMap.toMatrix b.toBasis b.toBasis (cutLinear (p+1) e) =
      Matrix.diagonal f := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr (cutLinear (p+1) e (b j)) i = _
    rw [haxis]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  rw [← LinearMap.det_toMatrix b.toBasis, hmatrix, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [f, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, axisRatio, Nat.add_sub_cancel, n]

/-- An execution with this per-cut volume ratio and volume at least that of
an inner ball has a logarithmic cut-count bound. The common unit-ball volume
is canceled from the initial and final volume comparisons. -/
theorem iteration_bound (m : ℕ) (hm : 2 ≤ m) (k : ℕ)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (volume : ℕ → ℝ) (hpositive : ∀ i, 0 < volume i)
    (hinit : volume 0 ≤ R^m) (hinner : r^m ≤ volume k)
    (hcut : ∀ i < k, volume (i+1) ≤ axisRatio m * volume i) :
    (k : ℝ) ≤ 2 * ((m : ℝ) + 1) * m * (Real.log R - Real.log r) := by
  let D := 2 * ((m : ℝ) + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hstep (i : ℕ) (hi : i < k) :
      Real.log (volume (i+1)) ≤ Real.log (volume i) - 1 / D := by
    have h := (Real.log_le_log_iff (hpositive (i+1))
      (mul_pos (axisRatio_pos m hm) (hpositive i))).2 (hcut i hi)
    rw [Real.log_mul (axisRatio_pos m hm).ne' (hpositive i).ne'] at h
    have hc := log_axisRatio m hm
    change Real.log (axisRatio m) ≤ -1 / D at hc
    simp only [div_eq_mul_inv, neg_mul, one_mul] at hc ⊢
    linarith only [h, hc]
  have hall (j : ℕ) (hj : j ≤ k) :
      Real.log (volume j) ≤ Real.log (volume 0) - (j : ℝ) / D := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hprev := ih (by omega)
      have hnext := hstep j (by omega)
      rw [Nat.cast_succ, add_div]
      linarith
  have hupper := (Real.log_le_log_iff (hpositive 0) (pow_pos hR m)).2 hinit
  have hlower := (Real.log_le_log_iff (pow_pos hr m) (hpositive k)).2 hinner
  rw [Real.log_pow] at hupper hlower
  have hmul : (k : ℝ) / D ≤ (m : ℝ) * (Real.log R - Real.log r) := by
    linarith [hall k le_rfl]
  have hbound := (div_le_iff₀ hD).1 hmul
  calc
    (k : ℝ) ≤ (m : ℝ) * (Real.log R - Real.log r) * D := hbound
    _ = _ := by dsimp [D]; ring

/-- Apply the cut bound directly to the linear parts of successive charts.
The inner-radius promise is expressed as a lower bound on normalized volume. -/
theorem iteration_bound_det [FiniteDimensional ℝ E] {p k : ℕ}
    (hdim : Module.finrank ℝ E = p + 1) (hp : 1 ≤ p)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (axis : ℕ → E →ₗ[ℝ] E) (normal : ℕ → E)
    (hnormal : ∀ i, ‖normal i‖ = 1)
    (hupdate : ∀ i, axis (i+1) = (axis i).comp (cutLinear (p+1) (normal i)))
    (hinitpos : 0 < |LinearMap.det (axis 0)|)
    (hinit : |LinearMap.det (axis 0)| ≤ R^(p+1))
    (hinner : r^(p+1) ≤ |LinearMap.det (axis k)|) :
    (k : ℝ) ≤ 2 * (((p+1 : ℕ) : ℝ) + 1) * ((p+1 : ℕ) : ℝ) *
      (Real.log R - Real.log r) := by
  have hm : 2 ≤ p+1 := by omega
  let volume (i : ℕ) := |LinearMap.det (axis i)|
  have hratio (i : ℕ) : volume (i+1) = axisRatio (p+1) * volume i := by
    dsimp [volume]
    rw [hupdate, LinearMap.det_comp, abs_mul, det_cutLinear (hnormal i) hdim,
      abs_of_pos (axisRatio_pos _ hm), mul_comm]
  have hpos (i : ℕ) : 0 < volume i := by
    induction i with
    | zero => exact hinitpos
    | succ i ih =>
      rw [hratio]
      exact mul_pos (axisRatio_pos _ hm) ih
  exact iteration_bound _ hm k hr hR volume hpos hinit hinner (fun i _ => (hratio i).le)

open MeasureTheory

/-- Containment of a translated inner ball gives the normalized volume lower
bound, for any Haar measure on the ambient finite-dimensional space. -/
theorem det_ge_of_innerBall [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (B : E →ₗ[ℝ] E) {c z : E}
    {r : ℝ} (hr : 0 < r) (h : Metric.closedBall z r ⊆ region (fun u => c + B u)) :
    r ^ Module.finrank ℝ E ≤ |LinearMap.det B| := by
  have hpreimage : (fun y => c + y) ⁻¹' region (fun u => c + B u) =
      B '' Metric.closedBall (0 : E) 1 := by
    ext x
    simp [region, Metric.mem_closedBall, dist_eq_norm]
  have hregion : μ (region (fun u => c + B u)) =
      ENNReal.ofReal |LinearMap.det B| * μ (Metric.closedBall (0 : E) 1) := by
    rw [← measure_preimage_add μ c, hpreimage, Measure.addHaar_image_linearMap]
  have hfinite : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hpos : 0 < μ.real (Metric.closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos μ 0 zero_lt_one).ne' hfinite
  have hle := measureReal_mono h (by rw [hregion]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite)
  have hreal : μ.real (region (fun u => c + B u)) =
      |LinearMap.det B| * μ.real (Metric.closedBall (0 : E) 1) := by
    rw [measureReal_def, hregion, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  rw [Measure.addHaar_real_closedBall' μ z hr.le, hreal] at hle
  exact le_of_mul_le_mul_right hle hpos

/-- With an initial ball of radius `R`, every cut prefix whose final
ellipsoid still contains the promised inner ball has bounded length. -/
theorem iteration_bound_innerBall [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p k : ℕ}
    (hdim : Module.finrank ℝ E = p + 1) (hp : 1 ≤ p)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {z c : E}
    (axis : ℕ → E →ₗ[ℝ] E) (normal : ℕ → E) (hnormal : ∀ i, ‖normal i‖ = 1)
    (hupdate : ∀ i, axis (i+1) = (axis i).comp (cutLinear (p+1) (normal i)))
    (hinit : axis 0 = R • LinearMap.id)
    (hinner : Metric.closedBall z r ⊆ region (fun u => c + axis k u)) :
    (k : ℝ) ≤ 2 * (((p+1 : ℕ) : ℝ) + 1) * ((p+1 : ℕ) : ℝ) *
      (Real.log R - Real.log r) := by
  have hstart : |LinearMap.det (axis 0)| = R^(p+1) := by
    rw [hinit, LinearMap.det_smul, LinearMap.det_id, mul_one, hdim, abs_of_pos (pow_pos hR _)]
  have hlast := det_ge_of_innerBall μ (axis k) hr hinner
  rw [hdim] at hlast
  exact iteration_bound_det hdim hp hr hR axis normal hnormal hupdate
    (hstart ▸ pow_pos hR _) hstart.le hlast

end EllipsoidCuts
