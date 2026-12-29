import Mathlib

set_option linter.all false

/-!
# Matrix Multiplicative Weights (Without Golden–Thompson) and Rademacher JL Sketching

Pure-mathematics formalization of THEORY.md §4.3–4.4:

- **Elementary MMWU Regret WITHOUT Golden–Thompson (§4.3)**:
  - `exp_divided_diff_le_avg`: `(exp x - exp y) / (x - y) ≤ (exp x + exp y) / 2` for `x ≠ y`.
  - Spectral exponential formula `exp_isHermitian_spectral`, positivity `trace_exp_pos`,
    and positive definiteness `exp_posDef` for real symmetric matrices.
  - Term-by-term differentiation of `t ↦ Tr(exp (A + t • B))` and
    `t ↦ Tr(exp (A + t • B) * B)` via entrywise derivatives + spectral series, proving
    `log_trace_exp_second_deriv_le`, `log_trace_exp_add_le`, and the projected version
    `log_trace_proj_exp_add_le` on any symmetric idempotent `P_U ≠ 0`.
  - **MMWU Regret Theorem (`mmwu_regret`)**:
    `(1 / T) ∑_t Tr(M_t Q_t) ≤ (1 / T) ∑_t Tr(M_t Q*) + η / 2 + log n / (η T)`.
- **Elementary Rademacher JL, Anti-Concentration, and Matrix-Exponential Sketch Error (§4.4)**:
  - Sub-Gaussian MGF (`rademacher_mgf_le`), exact 2nd moment, 4th moment `≤ 3`, and
    general Gaussian-dominated `2m`-th moments (`rademacher_even_moment_le`).
  - Sub-exponential MGF bounds `E[exp (±λ (S² - 1))] ≤ exp (2 λ²)` (`0 ≤ λ ≤ 1/4`) and
    Chernoff concentration for `(1/k) ∑_j ⟨ξ_j, u⟩² ∈ [1 - ζ, 1 + ζ]`
    (`rademacher_jl_single`) plus the union bound over all `n²` pairs `x_a ± x_b`
    (`rademacher_jl_all_pairs`).
  - Paley–Zygmund (`rademacher_paley_zygmund`: `Pr[S² ≥ 1/2] ≥ 1/12`) and Chernoff
    anti-concentration (`rademacher_anticoncentration`: `Pr[‖vᵀ G‖₂² < k/48] ≤ exp(-k/100)`).
  - Taylor degree-`d` approximation error for `exp (C / b)` when `0 ≤ C ≤ R • 1` and `b ≥ R`
    (`taylorExp_error_frobNorm`), `b`-segment stability with per-segment scaling and
    rounding error `δ_seg` (`segment_exp_stability`, `segment_relative_frob_error`), and
    normalized Gram nuclear-norm stability (`gram_nuclear_norm_stability`).
-/

set_option autoImplicit false

open scoped Matrix

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

private theorem isHermitian_smul_real {n : ℕ} (c : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  have hS : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp hA
  rw [Matrix.IsSymm, Matrix.transpose_smul, hS]

/-! ## Elementary Frobenius Norm Helpers (Norm-Instance-Free) -/

/-- Squared Frobenius norm `‖Y‖_F² = ∑_{i, j} Y_{ij}²`. -/
def frobSq {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin k, (Y i j) ^ 2

/-- Frobenius norm `‖Y‖_F = √(∑_{i, j} Y_{ij}²)`. -/
noncomputable def frobNorm {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  Real.sqrt (frobSq Y)

theorem frobSq_nonneg {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ frobSq Y :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem frobNorm_nonneg {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ frobNorm Y :=
  Real.sqrt_nonneg _

theorem frobNorm_sq {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) : (frobNorm Y) ^ 2 = frobSq Y :=
  Real.sq_sqrt (frobSq_nonneg Y)

theorem frobSq_eq_trace_mul_transpose {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) :
    frobSq Y = (Y * Yᵀ).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem frobSq_smul {n k : ℕ} (c : ℝ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    frobSq (c • Y) = c ^ 2 * frobSq Y := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem frobNorm_smul {n k : ℕ} (c : ℝ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    frobNorm (c • Y) = |c| * frobNorm Y := by
  unfold frobNorm
  rw [frobSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem frobSq_transpose {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) :
    frobSq Yᵀ = frobSq Y := by
  unfold frobSq
  rw [Finset.sum_comm]
  rfl

theorem frobNorm_transpose {n k : ℕ} (Y : Matrix (Fin n) (Fin k) ℝ) :
    frobNorm Yᵀ = frobNorm Y := by
  unfold frobNorm
  rw [frobSq_transpose]

theorem frob_inner_le {n k : ℕ} (A B : Matrix (Fin n) (Fin k) ℝ) :
    |(A * Bᵀ).trace| ≤ frobNorm A * frobNorm B := by
  have htr : (A * Bᵀ).trace = ∑ p : Fin n × Fin k, A p.1 p.2 * B p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin k))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  have hA : ∑ p : Fin n × Fin k, (A p.1 p.2) ^ 2 = frobSq A := by
    rw [Fintype.sum_prod_type]; rfl
  have hB : ∑ p : Fin n × Fin k, (B p.1 p.2) ^ 2 = frobSq B := by
    rw [Fintype.sum_prod_type]; rfl
  rw [← htr, hA, hB] at hcs
  rw [← Real.sqrt_sq_eq_abs, frobNorm, frobNorm, ← Real.sqrt_mul (frobSq_nonneg A)]
  exact Real.sqrt_le_sqrt hcs

theorem frobNorm_add_le {n k : ℕ} (A B : Matrix (Fin n) (Fin k) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hexp : frobSq (A + B) = frobSq A + 2 * (A * Bᵀ).trace + frobSq B := by
    simp only [frobSq, Matrix.add_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdot : (A * Bᵀ).trace ≤ frobNorm A * frobNorm B :=
    (le_abs_self _).trans (frob_inner_le A B)
  have hsq : frobSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hA := frobNorm_sq A
    have hB := frobNorm_sq B
    nlinarith
  calc
    frobNorm (A + B) = Real.sqrt (frobSq (A + B)) := rfl
    _ ≤ Real.sqrt ((frobNorm A + frobNorm B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A + frobNorm B :=
        Real.sqrt_sq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))

theorem frobNorm_sub_le {n k : ℕ} (A B C : Matrix (Fin n) (Fin k) ℝ) :
    frobNorm (A - C) ≤ frobNorm (A - B) + frobNorm (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact frobNorm_add_le _ _

theorem abs_frobNorm_sub_le {n k : ℕ} (A B : Matrix (Fin n) (Fin k) ℝ) :
    |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
  have h1 : frobNorm A ≤ frobNorm (A - B) + frobNorm B := by
    have h : A = (A - B) + B := by abel
    nth_rw 1 [h]
    exact frobNorm_add_le _ _
  have h2 : frobNorm B ≤ frobNorm (B - A) + frobNorm A := by
    have h : B = (B - A) + A := by abel
    nth_rw 1 [h]
    exact frobNorm_add_le _ _
  have hsymm : frobNorm (B - A) = frobNorm (A - B) := by
    have h : B - A = (-1 : ℝ) • (A - B) := by ext i j; simp
    rw [h, frobNorm_smul]
    simp
  rw [abs_le]
  constructor <;> linarith

theorem frobSq_mul_le {l m k : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  unfold frobSq
  calc
    ∑ i : Fin l, ∑ j : Fin k, ((A * B) i j) ^ 2
        ≤ ∑ i : Fin l, ∑ j : Fin k, (∑ r : Fin m, (A i r) ^ 2) * (∑ r : Fin m, (B r j) ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          simpa [Matrix.mul_apply] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => A i r) (fun r => B r j)
    _ = (∑ i : Fin l, ∑ r : Fin m, (A i r) ^ 2) * (∑ r : Fin m, ∑ j : Fin k, (B r j) ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          congr 1
          exact Finset.sum_comm

theorem frobNorm_mul_le {l m k : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  unfold frobNorm
  rw [← Real.sqrt_mul (frobSq_nonneg A)]
  exact Real.sqrt_le_sqrt (frobSq_mul_le A B)

theorem frobNorm_one {n : ℕ} : frobNorm (1 : Matrix (Fin n) (Fin n) ℝ) = Real.sqrt (n : ℝ) := by
  unfold frobNorm frobSq
  congr 1
  have hrow : ∀ i : Fin n, ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hrow]
  simp

theorem frobNorm_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ m : ℕ, frobNorm (A ^ m) ≤ Real.sqrt (n : ℝ) * (frobNorm A) ^ m
  | 0 => by simp [frobNorm_one]
  | m + 1 => by
    rw [pow_succ, pow_succ]
    calc
      frobNorm (A ^ m * A) ≤ frobNorm (A ^ m) * frobNorm A := frobNorm_mul_le _ _
      _ ≤ (Real.sqrt (n : ℝ) * (frobNorm A) ^ m) * frobNorm A :=
            mul_le_mul_of_nonneg_right (frobNorm_pow_le A m) (frobNorm_nonneg A)
      _ = Real.sqrt (n : ℝ) * ((frobNorm A) ^ m * frobNorm A) := by ring

theorem abs_trace_le_frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.trace| ≤ Real.sqrt (n : ℝ) * frobNorm A := by
  have h := frob_inner_le A (1 : Matrix (Fin n) (Fin n) ℝ)
  rw [Matrix.transpose_one, Matrix.mul_one, frobNorm_one, mul_comm] at h
  exact h

/-! ## Part 1: Elementary MMWU Regret WITHOUT Golden–Thompson (THEORY.md §4.3) -/

/-- **Elementary divided-difference inequality (THEORY.md §4.3)**:
`(exp x - exp y) / (x - y) ≤ (exp x + exp y) / 2` for all `x ≠ y`. -/
theorem exp_divided_diff_le_avg :
    ∀ x y : ℝ, x ≠ y → (Real.exp x - Real.exp y) / (x - y) ≤ (Real.exp x + Real.exp y) / 2 := by
  have haux : ∀ u : ℝ, 0 ≤ u → 0 ≤ (u - 2) * Real.exp u + u + 2 := by
    let φ : ℝ → ℝ := fun u => (u - 2) * Real.exp u + u + 2
    let φ' : ℝ → ℝ := fun u => (u - 1) * Real.exp u + 1
    have hderiv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := by
      intro u
      have h1 : HasDerivAt (fun t : ℝ => t - 2) 1 u := (hasDerivAt_id u).sub_const 2
      have h2 : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
      have h3 : HasDerivAt (fun t : ℝ => (t - 2) * Real.exp t)
          (1 * Real.exp u + (u - 2) * Real.exp u) u := h1.mul h2
      have h4 : HasDerivAt (fun t : ℝ => (t - 2) * Real.exp t + t + 2)
          ((1 * Real.exp u + (u - 2) * Real.exp u) + 1) u :=
        (h3.add (hasDerivAt_id u)).add_const 2
      convert h4 using 1
      simp only [φ']; ring
    have hderiv_nn : ∀ u : ℝ, 0 ≤ φ' u := by
      intro u
      have h1 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos u))
      have hexp : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      simp only [φ']
      linarith
    have hmono : Monotone φ := monotone_of_hasDerivAt_nonneg hderiv hderiv_nn
    intro u hu
    have h0 : φ 0 = 0 := by simp [φ]
    have := hmono hu
    linarith
  intro x y hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hu : 0 < y - x := sub_pos.mpr hlt
    have hφ := haux (y - x) (le_of_lt hu)
    have hmul := mul_le_mul_of_nonneg_left hφ (le_of_lt (Real.exp_pos x))
    have hexp : Real.exp x * Real.exp (y - x) = Real.exp y := by
      rw [← Real.exp_add, add_sub_cancel]
    have hrew : 2 * (Real.exp y - Real.exp x) ≤ (y - x) * (Real.exp x + Real.exp y) := by
      have : Real.exp x * ((y - x - 2) * Real.exp (y - x) + (y - x) + 2) =
          (y - x) * (Real.exp x + Real.exp y) - 2 * (Real.exp y - Real.exp x) := by
        calc
          Real.exp x * ((y - x - 2) * Real.exp (y - x) + (y - x) + 2)
              = (y - x - 2) * (Real.exp x * Real.exp (y - x)) + (y - x + 2) * Real.exp x := by
                ring
          _ = (y - x - 2) * Real.exp y + (y - x + 2) * Real.exp x := by rw [hexp]
          _ = (y - x) * (Real.exp x + Real.exp y) - 2 * (Real.exp y - Real.exp x) := by ring
      linarith
    have hdiv : (Real.exp x - Real.exp y) / (x - y) = (Real.exp y - Real.exp x) / (y - x) := by
      have hne1 : x - y ≠ 0 := sub_ne_zero.mpr hxy
      have hne2 : y - x ≠ 0 := ne_of_gt hu
      field_simp [hne1, hne2]; ring
    rw [hdiv, div_le_div_iff₀ hu zero_lt_two]
    linarith
  · have hu : 0 < x - y := sub_pos.mpr hgt
    have hφ := haux (x - y) (le_of_lt hu)
    have hmul := mul_le_mul_of_nonneg_left hφ (le_of_lt (Real.exp_pos y))
    have hexp : Real.exp y * Real.exp (x - y) = Real.exp x := by
      rw [← Real.exp_add, add_sub_cancel]
    have hrew : 2 * (Real.exp x - Real.exp y) ≤ (x - y) * (Real.exp x + Real.exp y) := by
      have : Real.exp y * ((x - y - 2) * Real.exp (x - y) + (x - y) + 2) =
          (x - y) * (Real.exp x + Real.exp y) - 2 * (Real.exp x - Real.exp y) := by
        calc
          Real.exp y * ((x - y - 2) * Real.exp (x - y) + (x - y) + 2)
              = (x - y - 2) * (Real.exp y * Real.exp (x - y)) + (x - y + 2) * Real.exp y := by
                ring
          _ = (x - y - 2) * Real.exp x + (x - y + 2) * Real.exp y := by rw [hexp]
          _ = (x - y) * (Real.exp x + Real.exp y) - 2 * (Real.exp x - Real.exp y) := by ring
      linarith
    rw [div_le_div_iff₀ hu zero_lt_two]
    linarith

/-- Divided difference `ψ(x, y)` of `Real.exp`, extended continuously by `Real.exp x` on
the diagonal `x = y`. -/
noncomputable def expDivDiff (x y : ℝ) : ℝ :=
  if x = y then Real.exp x else (Real.exp x - Real.exp y) / (x - y)

theorem expDivDiff_le_avg (x y : ℝ) :
    expDivDiff x y ≤ (Real.exp x + Real.exp y) / 2 := by
  unfold expDivDiff
  split_ifs with h
  · subst h; linarith
  · exact exp_divided_diff_le_avg x y h

/-- Spectral formula for `NormedSpace.exp A` when `A` is a real symmetric matrix. -/
theorem exp_isHermitian_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    NormedSpace.exp A =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) *
        star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  let Uu : (Matrix (Fin n) (Fin n) ℝ)ˣ := Unitary.toUnits hA.eigenvectorUnitary
  have hspec : A = (Uu : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues *
      ((Uu⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) := by
    have h := hA.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Uu, Unitary.toUnits] using h
  have hexp_diag : NormedSpace.exp (Matrix.diagonal hA.eigenvalues) =
      Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) := by
    rw [Matrix.exp_diagonal, Pi.exp_def]
    congr 1
    funext i
    rw [← Real.exp_eq_exp_ℝ]
  calc
    NormedSpace.exp A
        = NormedSpace.exp ((Uu : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues *
            ((Uu⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ)) := by rw [← hspec]
    _ = (Uu : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (Matrix.diagonal hA.eigenvalues) *
            ((Uu⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) :=
          Matrix.exp_units_conj Uu (Matrix.diagonal hA.eigenvalues)
    _ = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) *
          star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hexp_diag]
          rfl

theorem exp_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).PosDef := by
  rw [exp_isHermitian_spectral hA]
  have hD : (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i))).PosDef :=
    Matrix.PosDef.diagonal (fun i => Real.exp_pos _)
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := hA.eigenvectorUnitary))).mpr hD

theorem trace_exp_eq_sum_exp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).trace = ∑ i : Fin n, Real.exp (hA.eigenvalues i) := by
  rw [exp_isHermitian_spectral hA, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, Matrix.trace_diagonal]

/-- Positivity of `Tr(exp A)` for any real symmetric matrix `A` on `Fin n` (`n > 0`). -/
theorem trace_exp_pos {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    0 < (NormedSpace.exp A).trace := by
  rw [trace_exp_eq_sum_exp hA]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)

/-- Trace of the product of two PSD real matrices is nonnegative. -/
theorem trace_posSemidef_mul_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.1.eigenvectorUnitary
  let Btilde : Matrix (Fin n) (Fin n) ℝ := star U * B * U
  have hBtilde : Btilde.PosSemidef := hB.conjTranspose_mul_mul_same U
  have htr : (A * B).trace = ∑ i : Fin n, hA.1.eigenvalues i * Btilde i i := by
    have hspec : A = U * Matrix.diagonal hA.1.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hA.1.spectral_theorem
    calc
      (A * B).trace = (U * Matrix.diagonal hA.1.eigenvalues * star U * B).trace := by
            conv_lhs => rw [hspec]
      _ = (U * (Matrix.diagonal hA.1.eigenvalues * star U * B)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal hA.1.eigenvalues * star U * B * U).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal hA.1.eigenvalues * Btilde).trace := by
            simp only [Btilde, Matrix.mul_assoc]
      _ = ∑ i : Fin n, hA.1.eigenvalues i * Btilde i i := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [htr]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hA.eigenvalues_nonneg i) hBtilde.diag_nonneg)

/-- Power-series evaluation of `Tr(exp A * C)` for any symmetric `A` and matrix `C`. -/
theorem hasSum_trace_pow_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    HasSum (fun m : ℕ => ((Nat.factorial m : ℝ)⁻¹) * (A ^ m * C).trace) ((NormedSpace.exp A * C).trace) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hA.eigenvalues
  let Ctilde : Matrix (Fin n) (Fin n) ℝ := star U * C * U
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hpow : ∀ m : ℕ, A ^ m = U * D ^ m * star U := by
    intro m
    induction m with
    | zero => simp [hUU]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      conv_lhs => arg 2; rw [hspec]
      calc
        U * D ^ m * star U * (U * D * star U)
            = U * D ^ m * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * star U := by
              rw [hUsU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have htr_pow : ∀ m : ℕ, (A ^ m * C).trace = ∑ i : Fin n, (hA.eigenvalues i) ^ m * Ctilde i i := by
    intro m
    calc
      (A ^ m * C).trace = (U * D ^ m * star U * C).trace := by rw [hpow m]
      _ = (U * (D ^ m * star U * C)).trace := by simp only [Matrix.mul_assoc]
      _ = (D ^ m * star U * C * U).trace := Matrix.trace_mul_comm _ _
      _ = (D ^ m * Ctilde).trace := by simp only [Ctilde, Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hA.eigenvalues i) ^ m) * Ctilde).trace := by
            simp only [D, Matrix.diagonal_pow]; rfl
      _ = ∑ i : Fin n, (hA.eigenvalues i) ^ m * Ctilde i i := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  have htr_exp : (NormedSpace.exp A * C).trace =
      ∑ i : Fin n, Real.exp (hA.eigenvalues i) * Ctilde i i := by
    calc
      (NormedSpace.exp A * C).trace
          = (U * Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * star U * C).trace := by
            rw [exp_isHermitian_spectral hA]
      _ = (U * (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * star U * C)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * star U * C * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * Ctilde).trace := by
            simp only [Ctilde, Matrix.mul_assoc]
      _ = ∑ i : Fin n, Real.exp (hA.eigenvalues i) * Ctilde i i := by
            simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  have hterm : ∀ i : Fin n,
      HasSum (fun m : ℕ => ((Nat.factorial m : ℝ)⁻¹) * (hA.eigenvalues i) ^ m * Ctilde i i)
        (Real.exp (hA.eigenvalues i) * Ctilde i i) := by
    intro i
    have hs : HasSum (fun m : ℕ => ((Nat.factorial m : ℝ)⁻¹) * (hA.eigenvalues i) ^ m)
        (Real.exp (hA.eigenvalues i)) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (hA.eigenvalues i)
    exact hs.mul_right (Ctilde i i)
  have hsum := hasSum_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hterm i)
  rw [htr_exp]
  refine hsum.congr_fun ?_
  intro m
  rw [htr_pow m, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Entrywise derivative of `t ↦ (A + t • B)^m`:
`d/dt ((A + t • B)^m)_{ij} = (∑_{k=0}^{m-1} (A + t • B)^k * B * (A + t • B)^{m-1-k})_{ij}`. -/
theorem hasDerivAt_affine_pow_entry {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (m : ℕ) (t : ℝ) (i j : Fin n),
      HasDerivAt (fun s : ℝ => ((A + s • B) ^ m) i j)
        ((∑ k ∈ Finset.range m, (A + t • B) ^ k * B * (A + t • B) ^ (m - 1 - k)) i j) t
  | 0, t, i, j => by
    simpa using hasDerivAt_const t ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
  | m + 1, t, i, j => by
    have hmul : ∀ r : Fin n,
        HasDerivAt (fun s : ℝ => ((A + s • B) ^ m) i r * (A + s • B) r j)
          (((∑ k ∈ Finset.range m, (A + t • B) ^ k * B * (A + t • B) ^ (m - 1 - k)) i r) *
              (A + t • B) r j +
            ((A + t • B) ^ m) i r * B r j) t := by
      intro r
      have h1 := hasDerivAt_affine_pow_entry A B m t i r
      have h2 : HasDerivAt (fun s : ℝ => (A + s • B) r j) (B r j) t := by
        have hlin : (fun s : ℝ => (A + s • B) r j) = fun s : ℝ => A r j + s * B r j := by
          funext s; simp
        rw [hlin]
        simpa [zero_add, one_mul] using
          (hasDerivAt_const t (A r j)).fun_add ((hasDerivAt_id' t).mul_const (B r j))
      exact h1.mul h2
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun r _ => hmul r)
    have hfun : (fun s : ℝ => ((A + s • B) ^ (m + 1)) i j) =
        fun s : ℝ => ∑ r : Fin n, ((A + s • B) ^ m) i r * (A + s • B) r j := by
      funext s; rw [pow_succ, Matrix.mul_apply]
    have hval : (∑ r : Fin n,
        (((∑ k ∈ Finset.range m, (A + t • B) ^ k * B * (A + t • B) ^ (m - 1 - k)) i r) *
            (A + t • B) r j +
          ((A + t • B) ^ m) i r * B r j)) =
        (∑ k ∈ Finset.range (m + 1), (A + t • B) ^ k * B * (A + t • B) ^ (m - k)) i j := by
      rw [Finset.sum_add_distrib, Finset.sum_range_succ, Matrix.add_apply]
      congr 1
      · change ((∑ k ∈ Finset.range m, (A + t • B) ^ k * B * (A + t • B) ^ (m - 1 - k)) *
            (A + t • B)) i j = _
        rw [Finset.sum_mul, Matrix.sum_apply, Matrix.sum_apply]
        apply Finset.sum_congr rfl
        intro k hk
        have hlt : k < m := Finset.mem_range.mp hk
        have hexp : m - 1 - k + 1 = m - k := by omega
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ, hexp, ← Matrix.mul_assoc]
      · change ((A + t • B) ^ m * B) i j = ((A + t • B) ^ m * B * (A + t • B) ^ (m - m)) i j
        simp
    rw [hfun]
    simpa [Nat.add_sub_cancel] using hval ▸ hsum

/-- Derivative of `t ↦ Tr((A + t • B)^m)` is `m * Tr((A + t • B)^(m - 1) * B)`. -/
theorem hasDerivAt_trace_affine_pow {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((A + s • B) ^ m).trace)
      ((m : ℝ) * ((A + t • B) ^ (m - 1) * B).trace) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hasDerivAt_affine_pow_entry A B m t i i)
  have hval : (∑ i : Fin n,
      (∑ k ∈ Finset.range m, (A + t • B) ^ k * B * (A + t • B) ^ (m - 1 - k)) i i) =
      (m : ℝ) * ((A + t • B) ^ (m - 1) * B).trace := by
    change (∑ k ∈ Finset.range m, (A + t • B) ^ k * B * (A + t • B) ^ (m - 1 - k)).trace = _
    rw [Matrix.trace_sum]
    have hconst : ∀ k ∈ Finset.range m,
        ((A + t • B) ^ k * B * (A + t • B) ^ (m - 1 - k)).trace =
          ((A + t • B) ^ (m - 1) * B).trace := by
      intro k hk
      have hlt : k < m := Finset.mem_range.mp hk
      rw [Matrix.trace_mul_cycle, ← pow_add,
        show m - 1 - k + k = m - 1 by omega]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simpa [Matrix.trace, Matrix.diag_apply, hval] using hsum

/-- First derivative of `t ↦ Tr(exp (A + t • B))` for real symmetric `A, B`. -/
theorem hasDerivAt_trace_exp {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (A + s • B)).trace)
      ((NormedSpace.exp (A + t • B) * B).trace) t := by
  -- Shift to s = 0 around A₀ = A + t • B.
  suffices h0 : ∀ {A₀ : Matrix (Fin n) (Fin n) ℝ}, A₀.IsHermitian →
      HasDerivAt (fun s : ℝ => (NormedSpace.exp (A₀ + s • B)).trace)
        ((NormedSpace.exp A₀ * B).trace) 0 by
    have hAt : (A + t • B).IsHermitian := hA.add (isHermitian_smul_real t hB)
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hcomp := (h0 hAt).comp_of_eq t hshift (sub_self t).symm
    have heq : (fun s : ℝ => (NormedSpace.exp ((A + t • B) + (s - t) • B)).trace) =
        fun s : ℝ => (NormedSpace.exp (A + s • B)).trace := by
      funext s; congr 2; ext i j; simp; ring
    simpa [Function.comp_def, heq, mul_one] using hcomp
  intro A₀ hA₀
  let g : ℕ → ℝ → ℝ := fun m s => ((Nat.factorial m : ℝ)⁻¹) * ((A₀ + s • B) ^ m).trace
  let g' : ℕ → ℝ → ℝ := fun m s =>
    match m with
    | 0 => 0
    | k + 1 => ((Nat.factorial k : ℝ)⁻¹) * ((A₀ + s • B) ^ k * B).trace
  set C : ℝ := frobNorm A₀ + frobNorm B
  let u : ℕ → ℝ := fun m =>
    match m with
    | 0 => 0
    | k + 1 => ((n : ℝ) * frobNorm B) * (C ^ k / (Nat.factorial k : ℝ))
  have hC_nn : 0 ≤ C := add_nonneg (frobNorm_nonneg A₀) (frobNorm_nonneg B)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hbase : Summable (fun k : ℕ => ((Nat.factorial k : ℝ)⁻¹) * C ^ k) := by
      simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) C
    refine (hbase.mul_left ((n : ℝ) * frobNorm B)).congr ?_
    intro k
    simp only [u, div_eq_inv_mul]
  have hderiv : ∀ m s, s ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (g m) (g' m s) s := by
    intro m s _
    cases m with
    | zero =>
      simpa [g, g'] using hasDerivAt_const s ((1 : Matrix (Fin n) (Fin n) ℝ).trace)
    | succ k =>
      have h1 : HasDerivAt (g (k + 1)) (((Nat.factorial (k + 1) : ℝ)⁻¹) *
          (((k + 1 : ℕ) : ℝ) * ((A₀ + s • B) ^ (k + 1 - 1) * B).trace)) s :=
        (hasDerivAt_trace_affine_pow A₀ B (k + 1) s).const_mul ((Nat.factorial (k + 1) : ℝ)⁻¹)
      have hfac : ((Nat.factorial (k + 1) : ℝ)⁻¹) * ((k + 1 : ℕ) : ℝ) = ((Nat.factorial k : ℝ)⁻¹) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
      rw [← mul_assoc, hfac, Nat.add_sub_cancel] at h1
      exact h1
  have hbound : ∀ m s, s ∈ Set.Ioo (-1 : ℝ) 1 → ‖g' m s‖ ≤ u m := by
    intro m s hs
    cases m with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial k))]
      have hX_le : frobNorm (A₀ + s • B) ≤ C := by
        have h1 := frobNorm_add_le A₀ (s • B)
        rw [frobNorm_smul] at h1
        have hs1 : |s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        have h2 : |s| * frobNorm B ≤ 1 * frobNorm B :=
          mul_le_mul_of_nonneg_right hs1 (frobNorm_nonneg B)
        linarith
      have htr := abs_trace_le_frobNorm ((A₀ + s • B) ^ k * B)
      have hmul := frobNorm_mul_le ((A₀ + s • B) ^ k) B
      have hpow := frobNorm_pow_le (A₀ + s • B) k
      have hpow2 : (frobNorm (A₀ + s • B)) ^ k ≤ C ^ k :=
        pow_le_pow_left₀ (frobNorm_nonneg _) hX_le k
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hcomb : |((A₀ + s • B) ^ k * B).trace| ≤ (n : ℝ) * frobNorm B * C ^ k := by
        calc
          |((A₀ + s • B) ^ k * B).trace|
              ≤ Real.sqrt (n : ℝ) * frobNorm ((A₀ + s • B) ^ k * B) := htr
          _ ≤ Real.sqrt (n : ℝ) * (frobNorm ((A₀ + s • B) ^ k) * frobNorm B) :=
                mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ) * (frobNorm (A₀ + s • B)) ^ k) * frobNorm B) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hpow (frobNorm_nonneg B)) (Real.sqrt_nonneg _)
          _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * frobNorm B * (frobNorm (A₀ + s • B)) ^ k := by
                ring
          _ = (n : ℝ) * frobNorm B * (frobNorm (A₀ + s • B)) ^ k := by rw [hsqn]
          _ ≤ (n : ℝ) * frobNorm B * C ^ k :=
                mul_le_mul_of_nonneg_left hpow2 (mul_nonneg (Nat.cast_nonneg n) (frobNorm_nonneg B))
      have hinv_nn : 0 ≤ ((Nat.factorial k : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
      calc
        ((Nat.factorial k : ℝ)⁻¹) * |((A₀ + s • B) ^ k * B).trace|
            ≤ ((Nat.factorial k : ℝ)⁻¹) * ((n : ℝ) * frobNorm B * C ^ k) :=
              mul_le_mul_of_nonneg_left hcomb hinv_nn
        _ = (n : ℝ) * frobNorm B * (C ^ k / (Nat.factorial k : ℝ)) := by ring
  have hg0 : Summable (fun m => g m 0) := by
    have hs := hasSum_trace_pow_mul hA₀ (1 : Matrix (Fin n) (Fin n) ℝ)
    simpa [g] using hs.summable
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hderiv hbound (by simp : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) hg0 (by simp : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
  have hfn_eq : ∀ s : ℝ, (∑' m : ℕ, g m s) = (NormedSpace.exp (A₀ + s • B)).trace := by
    intro s
    have hAs : (A₀ + s • B).IsHermitian := hA₀.add (isHermitian_smul_real s hB)
    have hs := hasSum_trace_pow_mul hAs (1 : Matrix (Fin n) (Fin n) ℝ)
    simpa [g] using hs.tsum_eq
  have hval_eq : (∑' m : ℕ, g' m 0) = (NormedSpace.exp A₀ * B).trace := by
    have hsumB := hasSum_trace_pow_mul hA₀ B
    have hsum_g' : Summable (fun m => g' m 0) := by
      rw [← summable_nat_add_iff 1]
      simpa [g'] using hsumB.summable
    rw [hsum_g'.tsum_eq_zero_add]
    simp only [g', zero_add, zero_smul, add_zero]
    exact hsumB.tsum_eq
  rw [hval_eq] at htsum_deriv
  exact htsum_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => (hfn_eq s).symm))

/-- Second derivative of `t ↦ Tr(exp (A + t • B))`, equal to
`∑_{a, b} B̃_{ab}² ψ(λ_a, λ_b)` in an eigenbasis of `A + t • B`. -/
theorem hasDerivAt_trace_exp_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    let At := A + t • B
    let hAt : At.IsHermitian := hA.add (isHermitian_smul_real t hB)
    let U : Matrix (Fin n) (Fin n) ℝ := hAt.eigenvectorUnitary
    let Btilde : Matrix (Fin n) (Fin n) ℝ := star U * B * U
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (A + s • B) * B).trace)
      (∑ a : Fin n, ∑ b : Fin n,
        (Btilde a b) ^ 2 * expDivDiff (hAt.eigenvalues a) (hAt.eigenvalues b)) t := by
  intro At hAt U Btilde
  -- Reduce to s = 0 around A₀ = At.
  suffices h0 : ∀ {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA₀ : A₀.IsHermitian),
      let U₀ : Matrix (Fin n) (Fin n) ℝ := hA₀.eigenvectorUnitary
      let B₀ : Matrix (Fin n) (Fin n) ℝ := star U₀ * B * U₀
      HasDerivAt (fun s : ℝ => (NormedSpace.exp (A₀ + s • B) * B).trace)
        (∑ a : Fin n, ∑ b : Fin n,
          (B₀ a b) ^ 2 * expDivDiff (hA₀.eigenvalues a) (hA₀.eigenvalues b)) 0 by
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hcomp := (h0 hAt).comp_of_eq t hshift (sub_self t).symm
    have heq : (fun s : ℝ => (NormedSpace.exp (At + (s - t) • B) * B).trace) =
        fun s : ℝ => (NormedSpace.exp (A + s • B) * B).trace := by
      funext s; congr 3; ext i j; simp [At]; ring
    simpa [Function.comp_def, heq, mul_one] using hcomp
  intro A₀ hA₀ U₀ B₀
  let f : ℕ → ℝ → ℝ := fun m s => ((Nat.factorial m : ℝ)⁻¹) * ((A₀ + s • B) ^ m * B).trace
  let f' : ℕ → ℝ → ℝ := fun m s =>
    match m with
    | 0 => 0
    | k + 1 =>
      ((Nat.factorial (k + 1) : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (k + 1),
          ((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j) * B).trace
  set C : ℝ := frobNorm A₀ + frobNorm B
  let u : ℕ → ℝ := fun m =>
    match m with
    | 0 => 0
    | k + 1 => ((n : ℝ) * (n : ℝ) * (frobNorm B) ^ 2) * (C ^ k / (Nat.factorial k : ℝ))
  have hC_nn : 0 ≤ C := add_nonneg (frobNorm_nonneg A₀) (frobNorm_nonneg B)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hbase : Summable (fun k : ℕ => ((Nat.factorial k : ℝ)⁻¹) * C ^ k) := by
      simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) C
    refine (hbase.mul_left ((n : ℝ) * (n : ℝ) * (frobNorm B) ^ 2)).congr ?_
    intro k
    simp only [u, div_eq_inv_mul]
  have hderiv : ∀ m s, s ∈ Set.Ioo (-1 : ℝ) 1 → HasDerivAt (f m) (f' m s) s := by
    intro m s _
    cases m with
    | zero =>
      simpa [f, f'] using hasDerivAt_const s B.trace
    | succ k =>
      have hentry : ∀ i j : Fin n,
          HasDerivAt (fun r : ℝ => ((A₀ + r • B) ^ (k + 1)) i j * B j i)
            (((∑ l ∈ Finset.range (k + 1),
                (A₀ + s • B) ^ l * B * (A₀ + s • B) ^ (k - l)) i j) * B j i) s := by
        intro i j
        have h := (hasDerivAt_affine_pow_entry A₀ B (k + 1) s i j).mul_const (B j i)
        simpa [Nat.add_sub_cancel] using h
      have htr_d := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hentry i j))
      have hfn : (fun r : ℝ => ((A₀ + r • B) ^ (k + 1) * B).trace) =
          fun r : ℝ => ∑ i : Fin n, ∑ j : Fin n, ((A₀ + r • B) ^ (k + 1)) i j * B j i := by
        funext r; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      have hval : (∑ i : Fin n, ∑ j : Fin n,
          ((∑ l ∈ Finset.range (k + 1),
              (A₀ + s • B) ^ l * B * (A₀ + s • B) ^ (k - l)) i j) * B j i) =
          ∑ l ∈ Finset.range (k + 1),
            ((A₀ + s • B) ^ l * B * (A₀ + s • B) ^ (k - l) * B).trace := by
        change ((∑ l ∈ Finset.range (k + 1),
            (A₀ + s • B) ^ l * B * (A₀ + s • B) ^ (k - l)) * B).trace = _
        rw [Finset.sum_mul, Matrix.trace_sum]
      rw [← hfn, hval] at htr_d
      exact htr_d.const_mul ((Nat.factorial (k + 1) : ℝ)⁻¹)
  have hbound : ∀ m s, s ∈ Set.Ioo (-1 : ℝ) 1 → ‖f' m s‖ ≤ u m := by
    intro m s hs
    cases m with
    | zero => simp [f', u]
    | succ k =>
      simp only [f', u, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial (k + 1)))]
      have hX_le : frobNorm (A₀ + s • B) ≤ C := by
        have h1 := frobNorm_add_le A₀ (s • B)
        rw [frobNorm_smul] at h1
        have hs1 : |s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        have h2 : |s| * frobNorm B ≤ 1 * frobNorm B :=
          mul_le_mul_of_nonneg_right hs1 (frobNorm_nonneg B)
        linarith
      have hterm_le : ∀ j ∈ Finset.range (k + 1),
          |((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j) * B).trace| ≤
            (n : ℝ) * (n : ℝ) * (frobNorm B) ^ 2 * C ^ k := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 := abs_trace_le_frobNorm ((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j) * B)
        have h2 := frobNorm_mul_le ((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j)) B
        have h3 := frobNorm_mul_le ((A₀ + s • B) ^ j * B) ((A₀ + s • B) ^ (k - j))
        have h4 := frobNorm_mul_le ((A₀ + s • B) ^ j) B
        have hp1 := frobNorm_pow_le (A₀ + s • B) j
        have hp2 := frobNorm_pow_le (A₀ + s • B) (k - j)
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        have hsn_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          by_cases hn0 : n = 0
          · subst hn0; simp
          · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
            have : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
            rwa [Real.sqrt_sq (Nat.cast_nonneg n)] at this
        have hpow_comb : (frobNorm (A₀ + s • B)) ^ j * (frobNorm (A₀ + s • B)) ^ (k - j) ≤ C ^ k := by
          rw [← pow_add, Nat.add_sub_of_le hjk]
          exact pow_le_pow_left₀ (frobNorm_nonneg _) hX_le k
        have hfn_le : frobNorm ((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j) * B) ≤
            (n : ℝ) * (frobNorm B) ^ 2 * C ^ k := by
          calc
            frobNorm ((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j) * B)
                ≤ frobNorm ((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j)) * frobNorm B := h2
            _ ≤ (frobNorm ((A₀ + s • B) ^ j * B) * frobNorm ((A₀ + s • B) ^ (k - j))) *
                  frobNorm B :=
                mul_le_mul_of_nonneg_right h3 (frobNorm_nonneg B)
            _ ≤ ((frobNorm ((A₀ + s • B) ^ j) * frobNorm B) *
                  frobNorm ((A₀ + s • B) ^ (k - j))) * frobNorm B :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h4 (frobNorm_nonneg _)) (frobNorm_nonneg B)
            _ ≤ (((Real.sqrt (n : ℝ) * (frobNorm (A₀ + s • B)) ^ j) * frobNorm B) *
                  (Real.sqrt (n : ℝ) * (frobNorm (A₀ + s • B)) ^ (k - j))) * frobNorm B := by
                have ha := mul_le_mul_of_nonneg_right hp1 (frobNorm_nonneg B)
                have ha_nn : 0 ≤ (Real.sqrt (n : ℝ) * (frobNorm (A₀ + s • B)) ^ j) * frobNorm B :=
                  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (frobNorm_nonneg _) _))
                    (frobNorm_nonneg B)
                have hb := mul_le_mul ha hp2 (frobNorm_nonneg _) ha_nn
                exact mul_le_mul_of_nonneg_right hb (frobNorm_nonneg B)
            _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (frobNorm B) ^ 2 *
                  ((frobNorm (A₀ + s • B)) ^ j * (frobNorm (A₀ + s • B)) ^ (k - j)) := by ring
            _ = (n : ℝ) * (frobNorm B) ^ 2 *
                  ((frobNorm (A₀ + s • B)) ^ j * (frobNorm (A₀ + s • B)) ^ (k - j)) := by rw [hsqn]
            _ ≤ (n : ℝ) * (frobNorm B) ^ 2 * C ^ k :=
                mul_le_mul_of_nonneg_left hpow_comb (by positivity)
        calc
          |((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j) * B).trace|
              ≤ Real.sqrt (n : ℝ) *
                  frobNorm ((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j) * B) := h1
          _ ≤ Real.sqrt (n : ℝ) * ((n : ℝ) * (frobNorm B) ^ 2 * C ^ k) :=
                mul_le_mul_of_nonneg_left hfn_le (Real.sqrt_nonneg _)
          _ ≤ (n : ℝ) * ((n : ℝ) * (frobNorm B) ^ 2 * C ^ k) :=
                mul_le_mul_of_nonneg_right hsn_le (by positivity)
          _ = (n : ℝ) * (n : ℝ) * (frobNorm B) ^ 2 * C ^ k := by ring
      have hsum_abs : |∑ j ∈ Finset.range (k + 1),
          ((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j) * B).trace| ≤
          ((k + 1 : ℕ) : ℝ) * ((n : ℝ) * (n : ℝ) * (frobNorm B) ^ 2 * C ^ k) := by
        calc
          |∑ j ∈ Finset.range (k + 1),
              ((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j) * B).trace|
              ≤ ∑ j ∈ Finset.range (k + 1),
                  |((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j) * B).trace| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range (k + 1),
                ((n : ℝ) * (n : ℝ) * (frobNorm B) ^ 2 * C ^ k) :=
                Finset.sum_le_sum hterm_le
          _ = ((k + 1 : ℕ) : ℝ) * ((n : ℝ) * (n : ℝ) * (frobNorm B) ^ 2 * C ^ k) := by
                simp [Finset.sum_const, nsmul_eq_mul]
      have hfac : ((Nat.factorial (k + 1) : ℝ)⁻¹) * ((k + 1 : ℕ) : ℝ) = ((Nat.factorial k : ℝ)⁻¹) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
      calc
        ((Nat.factorial (k + 1) : ℝ)⁻¹) * |∑ j ∈ Finset.range (k + 1),
            ((A₀ + s • B) ^ j * B * (A₀ + s • B) ^ (k - j) * B).trace|
            ≤ ((Nat.factorial (k + 1) : ℝ)⁻¹) *
                (((k + 1 : ℕ) : ℝ) * ((n : ℝ) * (n : ℝ) * (frobNorm B) ^ 2 * C ^ k)) :=
              mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = (((Nat.factorial (k + 1) : ℝ)⁻¹) * ((k + 1 : ℕ) : ℝ)) *
              ((n : ℝ) * (n : ℝ) * (frobNorm B) ^ 2 * C ^ k) := by ring
        _ = ((Nat.factorial k : ℝ)⁻¹) * ((n : ℝ) * (n : ℝ) * (frobNorm B) ^ 2 * C ^ k) := by rw [hfac]
        _ = (n : ℝ) * (n : ℝ) * (frobNorm B) ^ 2 * (C ^ k / (Nat.factorial k : ℝ)) := by ring
  have hf0 : Summable (fun m => f m 0) := by
    simpa [f] using (hasSum_trace_pow_mul hA₀ B).summable
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hderiv hbound (by simp : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) hf0 (by simp : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
  have hfn_eq : ∀ s : ℝ, (∑' m : ℕ, f m s) = (NormedSpace.exp (A₀ + s • B) * B).trace := by
    intro s
    have hAs : (A₀ + s • B).IsHermitian := hA₀.add (isHermitian_smul_real s hB)
    simpa [f] using (hasSum_trace_pow_mul hAs B).tsum_eq
  -- Evaluate ∑' m, f' m 0 in the eigenbasis of A₀.
  have hval_eq : (∑' m : ℕ, f' m 0) =
      ∑ a : Fin n, ∑ b : Fin n,
        (B₀ a b) ^ 2 * expDivDiff (hA₀.eigenvalues a) (hA₀.eigenvalues b) := by
    have hB0_symm : ∀ a b : Fin n, B₀ b a = B₀ a b := by
      have hH : B₀.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U₀ hB
      have hS : B₀ᵀ = B₀ := Matrix.isHermitian_iff_isSymm.mp hH
      intro a b
      exact congr_fun (congr_fun hS a) b
    have hUU₀ : U₀ * star U₀ = 1 := Unitary.coe_mul_star_self _
    have hUsU₀ : star U₀ * U₀ = 1 := Unitary.coe_star_mul_self _
    let D₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hA₀.eigenvalues
    have hspec : A₀ = U₀ * D₀ * star U₀ := by
      simpa [U₀, D₀, Unitary.conjStarAlgAut_apply] using hA₀.spectral_theorem
    have hpow : ∀ r : ℕ, A₀ ^ r = U₀ * D₀ ^ r * star U₀ := by
      intro r
      induction r with
      | zero => simp [hUU₀]
      | succ r ih =>
        rw [pow_succ, pow_succ, ih]
        conv_lhs => arg 2; rw [hspec]
        calc
          U₀ * D₀ ^ r * star U₀ * (U₀ * D₀ * star U₀)
              = U₀ * D₀ ^ r * (star U₀ * U₀) * D₀ * star U₀ := by simp only [Matrix.mul_assoc]
          _ = U₀ * (D₀ ^ r * D₀) * star U₀ := by
                rw [hUsU₀]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have htr_term : ∀ j r : ℕ,
        (A₀ ^ j * B * A₀ ^ r * B).trace =
          ∑ a : Fin n, ∑ b : Fin n,
            (B₀ a b) ^ 2 * (hA₀.eigenvalues a) ^ j * (hA₀.eigenvalues b) ^ r := by
      intro j r
      calc
        (A₀ ^ j * B * A₀ ^ r * B).trace
            = (U₀ * D₀ ^ j * star U₀ * B * (U₀ * D₀ ^ r * star U₀) * B).trace := by
              rw [hpow j, hpow r]
        _ = (U₀ * (D₀ ^ j * star U₀ * B * U₀ * D₀ ^ r * star U₀ * B)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (D₀ ^ j * star U₀ * B * U₀ * D₀ ^ r * star U₀ * B * U₀).trace :=
              Matrix.trace_mul_comm _ _
        _ = (D₀ ^ j * B₀ * D₀ ^ r * B₀).trace := by
              simp only [B₀, Matrix.mul_assoc]
        _ = ∑ a : Fin n, ∑ b : Fin n,
              (B₀ a b) ^ 2 * (hA₀.eigenvalues a) ^ j * (hA₀.eigenvalues b) ^ r := by
              simp only [D₀, Matrix.diagonal_pow, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                Matrix.diagonal_apply, Pi.pow_apply]
              apply Finset.sum_congr rfl
              intro a _
              have hinner : ∀ x : Fin n,
                  (∑ y : Fin n,
                    (∑ z : Fin n, (if a = z then (hA₀.eigenvalues a) ^ j else 0) * B₀ z y) *
                    (if y = x then (hA₀.eigenvalues y) ^ r else 0)) * B₀ x a =
                  (B₀ a x) ^ 2 * (hA₀.eigenvalues a) ^ j * (hA₀.eigenvalues x) ^ r := by
                intro x
                rw [Finset.sum_eq_single x]
                · simp only [↓reduceIte]
                  rw [Finset.sum_eq_single a]
                  · simp only [↓reduceIte, hB0_symm a x]; ring
                  · intro z _ hza; simp [Ne.symm hza]
                  · intro h; exact absurd (Finset.mem_univ a) h
                · intro y _ hyx; simp [hyx]
                · intro h; exact absurd (Finset.mem_univ x) h
              exact Finset.sum_congr rfl (fun x _ => hinner x)
    -- Scalar series identity for each pair (a, b).
    have hscalar_series : ∀ x y : ℝ,
        HasSum (fun k : ℕ => ((Nat.factorial (k + 1) : ℝ)⁻¹) * ∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j))
          (expDivDiff x y) := by
      intro x y
      by_cases hxy : x = y
      · subst hxy
        simp only [expDivDiff]
        have hs : HasSum (fun k : ℕ => ((Nat.factorial k : ℝ)⁻¹) * x ^ k) (Real.exp x) := by
          rw [Real.exp_eq_exp_ℝ]
          simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
        refine hs.congr_fun ?_
        intro k
        have hgs : ∑ j ∈ Finset.range (k + 1), x ^ j * x ^ (k - j) = ((k + 1 : ℕ) : ℝ) * x ^ k := by
          simpa [Nat.add_sub_cancel] using geom_sum₂_self x (k + 1)
        rw [hgs, Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
      · simp only [expDivDiff, if_neg hxy]
        have hsx : HasSum (fun m : ℕ => ((Nat.factorial m : ℝ)⁻¹) * x ^ m) (Real.exp x) := by
          rw [Real.exp_eq_exp_ℝ]
          simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
        have hsy : HasSum (fun m : ℕ => ((Nat.factorial m : ℝ)⁻¹) * y ^ m) (Real.exp y) := by
          rw [Real.exp_eq_exp_ℝ]
          simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) y
        have hsub : HasSum (fun m : ℕ => ((Nat.factorial m : ℝ)⁻¹) * (x ^ m - y ^ m))
            (Real.exp x - Real.exp y) := by
          refine (hsx.sub hsy).congr_fun (fun m => by ring)
        have hshift : HasSum (fun k : ℕ => ((Nat.factorial (k + 1) : ℝ)⁻¹) * (x ^ (k + 1) - y ^ (k + 1)))
            (Real.exp x - Real.exp y) := by
          have h0 : ((Nat.factorial 0 : ℝ)⁻¹) * (x ^ 0 - y ^ 0) = 0 := by simp
          have h1 := (hasSum_nat_add_iff' 1).mpr hsub
          simpa [Finset.sum_range_one, h0] using h1
        have hdiv := hshift.div_const (x - y)
        refine hdiv.congr_fun ?_
        intro k
        have hgeom : (∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j)) * (x - y) =
            x ^ (k + 1) - y ^ (k + 1) := by
          simpa [Nat.add_sub_cancel] using (Commute.all x y).geom_sum₂_mul (k + 1)
        have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
        rw [← hgeom]
        field_simp [hne]
    have hsum_all : HasSum
        (fun k : ℕ =>
          ∑ a : Fin n, ∑ b : Fin n,
            (B₀ a b) ^ 2 *
              (((Nat.factorial (k + 1) : ℝ)⁻¹) *
                ∑ j ∈ Finset.range (k + 1),
                  (hA₀.eigenvalues a) ^ j * (hA₀.eigenvalues b) ^ (k - j)))
        (∑ a : Fin n, ∑ b : Fin n,
          (B₀ a b) ^ 2 * expDivDiff (hA₀.eigenvalues a) (hA₀.eigenvalues b)) :=
      hasSum_sum (fun a _ => hasSum_sum (fun b _ =>
        (hscalar_series (hA₀.eigenvalues a) (hA₀.eigenvalues b)).mul_left ((B₀ a b) ^ 2)))
    have hf'_succ : ∀ k : ℕ, f' (k + 1) 0 =
        ∑ a : Fin n, ∑ b : Fin n,
          (B₀ a b) ^ 2 *
            (((Nat.factorial (k + 1) : ℝ)⁻¹) *
              ∑ j ∈ Finset.range (k + 1),
                (hA₀.eigenvalues a) ^ j * (hA₀.eigenvalues b) ^ (k - j)) := by
      intro k
      simp only [f', zero_smul, add_zero]
      simp_rw [htr_term]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.range (k + 1))]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hsum_f' : Summable (fun m => f' m 0) := by
      rw [← summable_nat_add_iff 1]
      exact hsum_all.summable.congr (fun k => (hf'_succ k).symm)
    rw [hsum_f'.tsum_eq_zero_add]
    have h0 : f' 0 0 = 0 := rfl
    rw [h0, zero_add]
    exact (hsum_all.congr_fun hf'_succ).tsum_eq
  rw [hval_eq] at htsum_deriv
  exact htsum_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => (hfn_eq s).symm))

/-- Upper bound on the second derivative of `t ↦ Tr(exp (A + t • B))`:
`∑_{a, b} B̃_{ab}² ψ(λ_a, λ_b) ≤ Tr(exp A * B²)`. -/
theorem trace_exp_second_deriv_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    let Btilde : Matrix (Fin n) (Fin n) ℝ := star U * B * U
    ∑ a : Fin n, ∑ b : Fin n,
      (Btilde a b) ^ 2 * expDivDiff (hA.eigenvalues a) (hA.eigenvalues b) ≤
      (NormedSpace.exp A * (B * B)).trace := by
  intro U Btilde
  have hBtilde_symm : ∀ a b : Fin n, Btilde b a = Btilde a b := by
    have hH : Btilde.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U hB
    have hS : Btildeᵀ = Btilde := Matrix.isHermitian_iff_isSymm.mp hH
    intro a b
    exact congr_fun (congr_fun hS a) b
  have htr_eq : (NormedSpace.exp A * (B * B)).trace =
      ∑ a : Fin n, Real.exp (hA.eigenvalues a) * ∑ b : Fin n, (Btilde a b) ^ 2 := by
    calc
      (NormedSpace.exp A * (B * B)).trace
          = (U * Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * star U * (B * B)).trace := by
            rw [exp_isHermitian_spectral hA]
      _ = (U * (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * star U * (B * B))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * star U * (B * B) * U).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * (Btilde * Btilde)).trace := by
            have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
            have hBB : Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * star U * (B * B) * U =
                Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * (Btilde * Btilde) := by
              calc
                Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * star U * (B * B) * U
                    = Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) *
                        (star U * B * (U * star U) * B * U) := by
                      rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
                _ = Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * (Btilde * Btilde) := by
                      simp only [Btilde, Matrix.mul_assoc]
            rw [hBB]
      _ = ∑ a : Fin n, Real.exp (hA.eigenvalues a) * ∑ b : Fin n, (Btilde a b) ^ 2 := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_eq_single a]
            · simp only [↓reduceIte]
              congr 1
              apply Finset.sum_congr rfl
              intro b _
              rw [hBtilde_symm a b]; ring
            · intro c _ hca; simp [Ne.symm hca]
            · intro h; exact absurd (Finset.mem_univ a) h
  calc
    ∑ a : Fin n, ∑ b : Fin n,
        (Btilde a b) ^ 2 * expDivDiff (hA.eigenvalues a) (hA.eigenvalues b)
        ≤ ∑ a : Fin n, ∑ b : Fin n,
            (Btilde a b) ^ 2 * ((Real.exp (hA.eigenvalues a) + Real.exp (hA.eigenvalues b)) / 2) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
            mul_le_mul_of_nonneg_left (expDivDiff_le_avg _ _) (sq_nonneg _)))
    _ = (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, (Btilde a b) ^ 2 * Real.exp (hA.eigenvalues a)) +
        (1 / 2 : ℝ) * (∑ a : Fin n, ∑ b : Fin n, (Btilde a b) ^ 2 * Real.exp (hA.eigenvalues b)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro b _
          ring
    _ = ∑ a : Fin n, Real.exp (hA.eigenvalues a) * ∑ b : Fin n, (Btilde a b) ^ 2 := by
          have hswap : ∑ a : Fin n, ∑ b : Fin n, (Btilde a b) ^ 2 * Real.exp (hA.eigenvalues b) =
              ∑ a : Fin n, ∑ b : Fin n, (Btilde a b) ^ 2 * Real.exp (hA.eigenvalues a) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            rw [hBtilde_symm a b]
          rw [hswap]
          have hpull : ∑ a : Fin n, ∑ b : Fin n, (Btilde a b) ^ 2 * Real.exp (hA.eigenvalues a) =
              ∑ a : Fin n, Real.exp (hA.eigenvalues a) * ∑ b : Fin n, (Btilde a b) ^ 2 := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _; ring
          linarith
    _ = (NormedSpace.exp A * (B * B)).trace := htr_eq.symm

/-- Elementary 2nd-order Taylor upper bound via two applications of MVT:
if `h` has first derivative `h'` and `h'` has derivative `h'' ≤ C` everywhere on `ℝ`, then
`h 1 ≤ h 0 + h' 0 + (1 / 2) * C`. -/
theorem second_deriv_le_taylor_one {h h' h'' : ℝ → ℝ} {C : ℝ}
    (hh : ∀ t, HasDerivAt h (h' t) t)
    (hh' : ∀ t, HasDerivAt h' (h'' t) t)
    (hbound : ∀ t, h'' t ≤ C) :
    h 1 ≤ h 0 + h' 0 + (1 / 2 : ℝ) * C := by
  let φ : ℝ → ℝ := fun t => h 0 + h' 0 * t + (1 / 2 : ℝ) * C * t ^ 2 - h t
  let φ' : ℝ → ℝ := fun t => h' 0 + C * t - h' t
  let φ'' : ℝ → ℝ := fun t => C - h'' t
  have hd1 : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => h 0 + h' 0 * s) (h' 0) t := by
      simpa [zero_add, mul_one] using
        (hasDerivAt_const t (h 0)).fun_add ((hasDerivAt_id' t).const_mul (h' 0))
    have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * C * s ^ 2) (C * t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2' := hsq.const_mul ((1 / 2 : ℝ) * C)
      rw [show (1 / 2 : ℝ) * C * (2 * t) = C * t by ring] at h2'
      exact h2'
    exact (h1.fun_add h2).fun_sub (hh t)
  have hd2 : ∀ t, HasDerivAt φ' (φ'' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => h' 0 + C * s) C t := by
      simpa [zero_add, mul_one] using
        (hasDerivAt_const t (h' 0)).fun_add ((hasDerivAt_id' t).const_mul C)
    exact h1.fun_sub (hh' t)
  have hmono' : Monotone φ' := monotone_of_hasDerivAt_nonneg hd2 (fun t => by simp [φ'']; linarith [hbound t])
  have hφ'_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ' t := by
    intro t ht
    have h0 : φ' 0 = 0 := by simp [φ']
    have := hmono' ht.1
    linarith
  have hmono : MonotoneOn φ (Set.Icc 0 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t _ => (hd1 t).continuousAt.continuousWithinAt)
      (fun t _ => (hd1 t).hasDerivWithinAt)
      (fun t ht => hφ'_nn t (interior_subset ht))
  have h01 := hmono (by simp : (0 : ℝ) ∈ Set.Icc 0 1) (by simp : (1 : ℝ) ∈ Set.Icc 0 1) zero_le_one
  simp only [φ, mul_zero, zero_pow two_ne_zero, add_zero, sub_self, mul_one, one_pow] at h01
  linarith

/-- Equivalence between operator-norm bound `‖B v‖₂ ≤ r ‖v‖₂` and `B² ⪯ r² I` for symmetric `B`. -/
theorem opNormSq_iff_sq_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsHermitian) {r : ℝ} :
    (∀ v : Fin n → ℝ, (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ r ^ 2 * (v ⬝ᵥ v)) ↔
      (r ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - B * B).PosSemidef := by
  have hHerm : (r ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - B * B).IsHermitian := by
    have h1 : (r ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
      isHermitian_smul_real (r ^ 2) Matrix.isHermitian_one
    have h2 : (B * B).IsHermitian := by
      have h := Matrix.isHermitian_conjTranspose_mul_self B
      rwa [hB.eq] at h
    exact h1.sub h2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨hHerm, fun v => ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have hBv : v ⬝ᵥ ((B * B) *ᵥ v) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.isHermitian_iff_isSymm.mp hB]
    rw [hBv]
    linarith [h v]
  · rintro ⟨_, hpsd⟩ v
    have h := hpsd v
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at h
    have hBv : v ⬝ᵥ ((B * B) *ᵥ v) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.isHermitian_iff_isSymm.mp hB]
    rw [hBv] at h
    linarith

/-- **Subspace Log-Trace-Exp Quadratic Upper Bound (THEORY.md §4.3, without Golden–Thompson)**:
For any nonzero symmetric idempotent `P_U`, real symmetric `A, B` with `P_U A P_U = A` and
`P_U B P_U = B`, and `B² ⪯ r² I`,
`log Tr(P_U exp(A + B) P_U) ≤ log Tr(P_U exp(A) P_U) + Tr(P_U exp(A) P_U B) / Tr(P_U exp(A) P_U) + (1/2) r²`. -/
theorem log_trace_proj_exp_add_le {n : ℕ} {P_U A B : Matrix (Fin n) (Fin n) ℝ}
    (hP_herm : P_U.IsHermitian) (hP_idem : P_U * P_U = P_U) (hP_ne : P_U ≠ 0)
    (hA_herm : A.IsHermitian) (hB_herm : B.IsHermitian)
    (hPA : P_U * A * P_U = A) (hPB : P_U * B * P_U = B)
    {r : ℝ} (hB_bound : (r ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - B * B).PosSemidef) :
    Real.log (P_U * NormedSpace.exp (A + B) * P_U).trace ≤
      Real.log (P_U * NormedSpace.exp A * P_U).trace +
        ((P_U * NormedSpace.exp A * P_U) * B).trace / (P_U * NormedSpace.exp A * P_U).trace +
        (1 / 2 : ℝ) * r ^ 2 := by
  -- Helper: if P_U X P_U = X and P_U² = P_U, then P_U X = X = X P_U.
  have hP_left : ∀ {X : Matrix (Fin n) (Fin n) ℝ}, P_U * X * P_U = X → P_U * X = X := by
    intro X hX; nth_rw 1 [← hX]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_idem, hX]
  have hP_right : ∀ {X : Matrix (Fin n) (Fin n) ℝ}, P_U * X * P_U = X → X * P_U = X := by
    intro X hX; nth_rw 1 [← hX]; rw [Matrix.mul_assoc, hP_idem, hX]
  -- For any symmetric X with P_U X P_U = X, P_U exp(X) P_U = exp(X) - (1 - P_U).
  have hexp_proj : ∀ {X : Matrix (Fin n) (Fin n) ℝ}, X.IsHermitian → P_U * X * P_U = X →
      (P_U * NormedSpace.exp X * P_U).trace = (NormedSpace.exp X).trace - (1 - P_U).trace := by
    intro X hX hPX
    have hPX_l := hP_left hPX
    have hPX_r := hP_right hPX
    have hpow_l : ∀ m : ℕ, 1 ≤ m → P_U * X ^ m = X ^ m := by
      intro m hm
      cases m with
      | zero => omega
      | succ k => rw [pow_succ', ← Matrix.mul_assoc, hPX_l]
    have htr_P : (P_U * NormedSpace.exp X * P_U).trace = (NormedSpace.exp X * P_U).trace := by
      rw [Matrix.mul_assoc P_U, Matrix.trace_mul_comm, Matrix.mul_assoc (NormedSpace.exp X), hP_idem]
    have hsum1 := hasSum_trace_pow_mul hX P_U
    have hsum2 := hasSum_trace_pow_mul hX (1 : Matrix (Fin n) (Fin n) ℝ)
    have hdiff := hsum2.sub hsum1
    have hzero_tail : ∀ m : ℕ, 1 ≤ m →
        ((Nat.factorial m : ℝ)⁻¹) * (X ^ m * 1).trace - ((Nat.factorial m : ℝ)⁻¹) * (X ^ m * P_U).trace = 0 := by
      intro m hm
      rw [Matrix.mul_one, Matrix.trace_mul_comm (X ^ m) P_U, hpow_l m hm, sub_self]
    have htsum_eq : (NormedSpace.exp X * 1).trace - (NormedSpace.exp X * P_U).trace =
        (1 - P_U).trace := by
      rw [← hdiff.tsum_eq, hdiff.summable.tsum_eq_zero_add]
      have htail0 : ∑' k : ℕ,
          (((Nat.factorial (k + 1) : ℝ)⁻¹) * (X ^ (k + 1) * 1).trace -
            ((Nat.factorial (k + 1) : ℝ)⁻¹) * (X ^ (k + 1) * P_U).trace) = 0 := by
        have hfun : (fun k : ℕ =>
            (((Nat.factorial (k + 1) : ℝ)⁻¹) * (X ^ (k + 1) * 1).trace -
              ((Nat.factorial (k + 1) : ℝ)⁻¹) * (X ^ (k + 1) * P_U).trace)) = fun _ => (0 : ℝ) :=
          funext (fun k => hzero_tail (k + 1) (Nat.succ_pos k))
        rw [hfun, tsum_zero]
      rw [htail0, add_zero]
      simp [Matrix.trace_sub]
    rw [Matrix.mul_one] at htsum_eq
    linarith
  have htr_proj_pos : ∀ {X : Matrix (Fin n) (Fin n) ℝ}, X.IsHermitian →
      0 < (P_U * NormedSpace.exp X * P_U).trace := by
    intro X hX
    have hW_psd : (P_U * NormedSpace.exp X * P_U).PosSemidef := by
      have h := (exp_posDef hX).posSemidef.conjTranspose_mul_mul_same P_U
      rwa [hP_herm.eq] at h
    have hW_ne : P_U * NormedSpace.exp X * P_U ≠ 0 := by
      intro h0
      have hex : ∃ v : Fin n → ℝ, P_U *ᵥ v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hP_ne
        ext i j
        have := congr_fun (hall (Pi.single j 1)) i
        simpa [Matrix.mulVec_single_one] using this
      obtain ⟨v, hv⟩ := hex
      have hpos := (exp_posDef hX).dotProduct_mulVec_pos hv
      have hzero : star (P_U *ᵥ v) ⬝ᵥ (NormedSpace.exp X *ᵥ (P_U *ᵥ v)) = 0 := by
        calc
          star (P_U *ᵥ v) ⬝ᵥ (NormedSpace.exp X *ᵥ (P_U *ᵥ v))
              = (P_U *ᵥ v) ⬝ᵥ (NormedSpace.exp X *ᵥ (P_U *ᵥ v)) := by rw [star_trivial]
          _ = v ⬝ᵥ (P_Uᵀ *ᵥ (NormedSpace.exp X *ᵥ (P_U *ᵥ v))) := by
                rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                  dotProduct_comm]
          _ = v ⬝ᵥ ((P_U * NormedSpace.exp X * P_U) *ᵥ v) := by
                rw [Matrix.isHermitian_iff_isSymm.mp hP_herm, Matrix.mulVec_mulVec,
                  Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.zero_mulVec, dotProduct_zero]
      linarith
    exact lt_of_le_of_ne hW_psd.trace_nonneg (Ne.symm (mt hW_psd.trace_eq_zero_iff.mp hW_ne))
  -- Define g_U(t) = Tr(P_U exp(A + t B) P_U) and h(t) = log g_U(t).
  let gU : ℝ → ℝ := fun t => (P_U * NormedSpace.exp (A + t • B) * P_U).trace
  let gU' : ℝ → ℝ := fun t => (NormedSpace.exp (A + t • B) * B).trace
  let h : ℝ → ℝ := fun t => Real.log (gU t)
  let h' : ℝ → ℝ := fun t => gU' t / gU t
  have hAt_herm : ∀ t : ℝ, (A + t • B).IsHermitian := fun t =>
    hA_herm.add (isHermitian_smul_real t hB_herm)
  have hAt_proj : ∀ t : ℝ, P_U * (A + t • B) * P_U = A + t • B := fun t => by
    rw [Matrix.mul_add, Matrix.add_mul, hPA, Matrix.mul_smul, Matrix.smul_mul, hPB]
  have hgU_eq : ∀ t : ℝ, gU t = (NormedSpace.exp (A + t • B)).trace - (1 - P_U).trace := fun t =>
    hexp_proj (hAt_herm t) (hAt_proj t)
  have hgU_pos : ∀ t : ℝ, 0 < gU t := fun t => htr_proj_pos (hAt_herm t)
  have hgU_deriv : ∀ t : ℝ, HasDerivAt gU (gU' t) t := by
    intro t
    have hd := (hasDerivAt_trace_exp hA_herm hB_herm t).sub_const (1 - P_U).trace
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => hgU_eq s))
  -- Compute derivative of gU' and h'
  let gU'' : ℝ → ℝ := fun t =>
    let hAt := hAt_herm t
    let U : Matrix (Fin n) (Fin n) ℝ := hAt.eigenvectorUnitary
    let Btilde : Matrix (Fin n) (Fin n) ℝ := star U * B * U
    ∑ a : Fin n, ∑ b : Fin n,
      (Btilde a b) ^ 2 * expDivDiff (hAt.eigenvalues a) (hAt.eigenvalues b)
  let h'' : ℝ → ℝ := fun t => (gU'' t * gU t - gU' t * gU' t) / (gU t) ^ 2
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t =>
    (hgU_deriv t).log (ne_of_gt (hgU_pos t))
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (h'' t) t := by
    intro t
    have hd1 : HasDerivAt gU' (gU'' t) t := hasDerivAt_trace_exp_mul hA_herm hB_herm t
    exact hd1.div (hgU_deriv t) (ne_of_gt (hgU_pos t))
  have hh''_le : ∀ t : ℝ, h'' t ≤ r ^ 2 := by
    intro t
    have hstep1 : gU'' t ≤ (NormedSpace.exp (A + t • B) * (B * B)).trace :=
      trace_exp_second_deriv_le (hAt_herm t) hB_herm
    -- Replace exp(A + t B) * B² by (P_U exp(A + t B) P_U) * B² since P_U B = B = B P_U.
    have hstep2 : (NormedSpace.exp (A + t • B) * (B * B)).trace =
        ((P_U * NormedSpace.exp (A + t • B) * P_U) * (B * B)).trace := by
      have hPB_l := hP_left hPB
      have hPB_r := hP_right hPB
      calc
        (NormedSpace.exp (A + t • B) * (B * B)).trace
            = (NormedSpace.exp (A + t • B) * ((P_U * B) * (B * P_U))).trace := by
              rw [hPB_l, hPB_r]
        _ = (NormedSpace.exp (A + t • B) * P_U * (B * B) * P_U).trace := by
              simp only [Matrix.mul_assoc]
        _ = (P_U * (NormedSpace.exp (A + t • B) * P_U * (B * B))).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((P_U * NormedSpace.exp (A + t • B) * P_U) * (B * B)).trace := by
              simp only [Matrix.mul_assoc]
    have hW_psd : (P_U * NormedSpace.exp (A + t • B) * P_U).PosSemidef := by
      have h := (exp_posDef (hAt_herm t)).posSemidef.conjTranspose_mul_mul_same P_U
      rwa [hP_herm.eq] at h
    have htr_nn := trace_posSemidef_mul_nonneg hW_psd hB_bound
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul] at htr_nn
    have hgU''_le : gU'' t ≤ r ^ 2 * gU t := by
      simp only [gU]
      linarith
    have hpos := hgU_pos t
    simp only [h'']
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    nlinarith [sq_nonneg (gU' t)]
  have htay := second_deriv_le_taylor_one hh_deriv hh'_deriv hh''_le
  -- Simplify h 1, h 0, h' 0
  have hB_tr0 : ((P_U * NormedSpace.exp A * P_U) * B).trace = (NormedSpace.exp A * B).trace := by
    have hPB_l := hP_left hPB
    have hPB_r := hP_right hPB
    calc
      ((P_U * NormedSpace.exp A * P_U) * B).trace
          = (P_U * (NormedSpace.exp A * (P_U * B))).trace := by simp only [Matrix.mul_assoc]
      _ = ((NormedSpace.exp A * B) * P_U).trace := by rw [hPB_l, Matrix.trace_mul_comm]
      _ = (NormedSpace.exp A * (B * P_U)).trace := by simp only [Matrix.mul_assoc]
      _ = (NormedSpace.exp A * B).trace := by rw [hPB_r]
  simpa [h, h', gU, gU', hB_tr0] using htay

/-- **Full-Space Log-Trace-Exp Quadratic Upper Bound (THEORY.md §4.3)**:
`log Tr(exp (A + B)) ≤ log Tr(exp A) + Tr(exp A * B) / Tr(exp A) + (1/2) r²`
whenever `A, B` are real symmetric and `B² ⪯ r² I` (`n > 0`). -/
theorem log_trace_exp_add_le {n : ℕ} (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {r : ℝ} (hB_bound : (r ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - B * B).PosSemidef) :
    Real.log (NormedSpace.exp (A + B)).trace ≤
      Real.log (NormedSpace.exp A).trace +
        (NormedSpace.exp A * B).trace / (NormedSpace.exp A).trace +
        (1 / 2 : ℝ) * r ^ 2 := by
  have h1_ne : (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
    intro h0
    have := congr_fun (congr_fun h0 ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
  have h := log_trace_proj_exp_add_le Matrix.isHermitian_one (Matrix.mul_one _) h1_ne
    hA hB (by simp) (by simp) hB_bound
  simpa using h

/-- Helper: if `A` is symmetric and `-I ⪯ A ⪯ I` (i.e. `(1 + A).PosSemidef` and
`(1 - A).PosSemidef`), then `A² ⪯ I` (i.e. `(1 - A * A).PosSemidef`). -/
theorem one_sub_sq_posSemidef_of_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian)
    (hlo : ((1 : Matrix (Fin n) (Fin n) ℝ) + A).PosSemidef)
    (hhi : ((1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - A * A).PosSemidef := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * star U := by
    simp [Matrix.diagonal_one, hUU]
  have hlo_eig : ∀ i : Fin n, -1 ≤ hA.eigenvalues i := by
    have hdiag : (U * Matrix.diagonal (fun i => 1 + hA.eigenvalues i) * star U).PosSemidef := by
      have heq : (1 : Matrix (Fin n) (Fin n) ℝ) + A =
          U * Matrix.diagonal (fun i => 1 + hA.eigenvalues i) * star U := by
        rw [h1]
        conv_lhs => arg 2; rw [hspec]
        rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
      rwa [← heq]
    have hD := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := hA.eigenvectorUnitary))).mp hdiag
    intro i
    have := Matrix.posSemidef_diagonal_iff.mp hD i
    linarith
  have hhi_eig : ∀ i : Fin n, hA.eigenvalues i ≤ 1 := by
    have hdiag : (U * Matrix.diagonal (fun i => 1 - hA.eigenvalues i) * star U).PosSemidef := by
      have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - A =
          U * Matrix.diagonal (fun i => 1 - hA.eigenvalues i) * star U := by
        rw [h1]
        conv_lhs => arg 2; rw [hspec]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
      rwa [← heq]
    have hD := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := hA.eigenvectorUnitary))).mp hdiag
    intro i
    have := Matrix.posSemidef_diagonal_iff.mp hD i
    linarith
  have hsq_eq : (1 : Matrix (Fin n) (Fin n) ℝ) - A * A =
      U * Matrix.diagonal (fun i => 1 - (hA.eigenvalues i) ^ 2) * star U := by
    have hAA : A * A = U * Matrix.diagonal (fun i => (hA.eigenvalues i) ^ 2) * star U := by
      conv_lhs => rw [hspec]
      calc
        U * Matrix.diagonal hA.eigenvalues * star U * (U * Matrix.diagonal hA.eigenvalues * star U)
            = U * Matrix.diagonal hA.eigenvalues * (star U * U) *
                Matrix.diagonal hA.eigenvalues * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues) * star U := by
              rw [hUsU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hA.eigenvalues i) ^ 2) * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [← sq]
    rw [h1, hAA, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hsq_eq]
  refine (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := hA.eigenvectorUnitary))).mpr ?_
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  nlinarith [hlo_eig i, hhi_eig i]

/-- **MMWU Regret Theorem (THEORY.md §4.3, without Golden–Thompson)**:
For symmetric matrices `M : Fin T → Matrix (Fin n) (Fin n) ℝ` supported on a nonzero
symmetric idempotent projection `P_U` (`P_U M_t P_U = M_t`) with `M_t² ⪯ I`, step `η > 0`,
density matrices `Q_t = (P_U exp(-η ∑_{s < t} M_s) P_U) / Tr(...)`, and any PSD `Q*` with
`Tr(Q*) = 1` and `P_U Q* P_U = Q*`:
`(1 / T) ∑_t Tr(M_t Q_t) ≤ (1 / T) ∑_t Tr(M_t Q*) + η / 2 + log n / (η T)`. -/
theorem mmwu_regret {n T : ℕ} (hT : 0 < T)
    {P_U : Matrix (Fin n) (Fin n) ℝ}
    (hP_herm : P_U.IsHermitian) (hP_idem : P_U * P_U = P_U) (hP_ne : P_U ≠ 0)
    (M : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (hM_herm : ∀ t, (M t).IsHermitian)
    (hM_proj : ∀ t, P_U * M t * P_U = M t)
    (hM_norm : ∀ t, ((1 : Matrix (Fin n) (Fin n) ℝ) - M t * M t).PosSemidef)
    {η : ℝ} (hη : 0 < η)
    {QStar : Matrix (Fin n) (Fin n) ℝ}
    (hQ_psd : QStar.PosSemidef) (hQ_tr : QStar.trace = 1) (hQ_proj : P_U * QStar * P_U = QStar) :
    let W : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k =>
      P_U * NormedSpace.exp ((-η) • ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < k), M s) * P_U
    let Q : Fin T → Matrix (Fin n) (Fin n) ℝ := fun t =>
      ((W t.val).trace)⁻¹ • W t.val
    (1 / (T : ℝ)) * ∑ t : Fin T, (M t * Q t).trace ≤
      (1 / (T : ℝ)) * ∑ t : Fin T, (M t * QStar).trace + η / 2 +
        Real.log (n : ℝ) / (η * (T : ℝ)) := by
  intro W Q
  let S : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k =>
    ∑ s ∈ Finset.univ.filter (fun s : Fin T => s.val < k), M s
  have hS_herm : ∀ k, (S k).IsHermitian := fun k =>
    isSelfAdjoint_sum _ (fun s _ => hM_herm s)
  have hS_proj : ∀ k, P_U * S k * P_U = S k := fun k => by
    simp only [S, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun s _ => hM_proj s)
  -- Step potential inequality: log Tr(W (k + 1)) ≤ log Tr(W k) - η Tr(M_k Q_k) + η² / 2.
  have hstep : ∀ (k : ℕ) (hk : k < T),
      Real.log (W (k + 1)).trace ≤
        Real.log (W k).trace - η * (M ⟨k, hk⟩ * Q ⟨k, hk⟩).trace + (1 / 2 : ℝ) * η ^ 2 := by
    intro k hk
    have hS_succ : S (k + 1) = S k + M ⟨k, hk⟩ := by
      unfold S
      have hins : Finset.univ.filter (fun s : Fin T => s.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun s : Fin T => s.val < k)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k, hk⟩ : Fin T) ∉ Finset.univ.filter (fun s : Fin T => s.val < k) := by
        simp
      rw [hins, Finset.sum_insert hnot, add_comm]
    have hA_eq : (-η) • S (k + 1) = (-η) • S k + (-η) • M ⟨k, hk⟩ := by
      rw [hS_succ, smul_add]
    have hbound : (η ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
        ((-η) • M ⟨k, hk⟩) * ((-η) • M ⟨k, hk⟩)).PosSemidef := by
      have heq : η ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
          ((-η) • M ⟨k, hk⟩) * ((-η) • M ⟨k, hk⟩) =
          η ^ 2 • ((1 : Matrix (Fin n) (Fin n) ℝ) - M ⟨k, hk⟩ * M ⟨k, hk⟩) := by
        rw [smul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 2; ring
      rw [heq]
      exact (hM_norm ⟨k, hk⟩).smul (sq_nonneg η)
    have hlog := log_trace_proj_exp_add_le hP_herm hP_idem hP_ne
      (isHermitian_smul_real (-η) (hS_herm k))
      (isHermitian_smul_real (-η) (hM_herm ⟨k, hk⟩))
      (by rw [Matrix.mul_smul, Matrix.smul_mul, hS_proj k])
      (by rw [Matrix.mul_smul, Matrix.smul_mul, hM_proj ⟨k, hk⟩])
      hbound
    have htr_eq : ((W k) * ((-η) • M ⟨k, hk⟩)).trace / (W k).trace =
        -η * (M ⟨k, hk⟩ * Q ⟨k, hk⟩).trace := by
      simp only [Q, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_comm (M ⟨k, hk⟩) (W k)]
      ring
    have hW1 : W (k + 1) = P_U * NormedSpace.exp ((-η) • S k + (-η) • M ⟨k, hk⟩) * P_U := by
      simp only [W, ← hA_eq, S]
    rw [hW1]
    have hlog' : Real.log (P_U * NormedSpace.exp ((-η) • S k + (-η) • M ⟨k, hk⟩) * P_U).trace ≤
        Real.log (W k).trace + (W k * (-η) • M ⟨k, hk⟩).trace / (W k).trace + (1 / 2 : ℝ) * η ^ 2 :=
      hlog
    linarith [htr_eq]
  -- Telescope from k = 0 to k = T.
  have htele : ∀ k : ℕ, k ≤ T →
      Real.log (W k).trace ≤
        Real.log (W 0).trace -
          η * ∑ t ∈ Finset.univ.filter (fun s : Fin T => s.val < k), (M t * Q t).trace +
          (k : ℝ) * ((1 / 2 : ℝ) * η ^ 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hkT
      have hk : k < T := Nat.lt_of_succ_le hkT
      have h1 := ih (le_of_lt hk)
      have h2 := hstep k hk
      have hins : Finset.univ.filter (fun s : Fin T => s.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun s : Fin T => s.val < k)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k, hk⟩ : Fin T) ∉ Finset.univ.filter (fun s : Fin T => s.val < k) := by simp
      rw [hins, Finset.sum_insert hnot]
      push_cast
      linarith
  have hteleT := htele T le_rfl
  have hfiltT : Finset.univ.filter (fun s : Fin T => s.val < T) = Finset.univ := by
    ext s; simp
  rw [hfiltT] at hteleT
  -- Bound log Tr(W 0) = log Tr(P_U) ≤ log n.
  have hW0_le : Real.log (W 0).trace ≤ Real.log (n : ℝ) := by
    have hW0_eq : W 0 = P_U := by
      simp [W, NormedSpace.exp_zero, hP_idem]
    rw [hW0_eq]
    have hP_psd : P_U.PosSemidef := by
      have : P_U = P_Uᴴ * P_U := by rw [hP_herm.eq, hP_idem]
      rw [this]
      exact Matrix.posSemidef_conjTranspose_mul_self P_U
    have hP_pos : 0 < P_U.trace :=
      lt_of_le_of_ne hP_psd.trace_nonneg (Ne.symm (mt hP_psd.trace_eq_zero_iff.mp hP_ne))
    have h1mP_psd : ((1 : Matrix (Fin n) (Fin n) ℝ) - P_U).PosSemidef := by
      have hidem : (1 - P_U)ᴴ * (1 - P_U) = 1 - P_U := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hP_idem]
        abel
      rw [← hidem]
      exact Matrix.posSemidef_conjTranspose_mul_self (1 - P_U)
    have htr_le : P_U.trace ≤ (n : ℝ) := by
      have hnn := h1mP_psd.trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at hnn
      linarith
    exact Real.log_le_log hP_pos htr_le
  -- Lower bound log Tr(W T) ≥ -η * ∑ t, Tr(M t * QStar) via Jensen on exp.
  have hlower : -η * ∑ t : Fin T, (M t * QStar).trace ≤ Real.log (W T).trace := by
    set AT : Matrix (Fin n) (Fin n) ℝ := (-η) • S T
    have hAT_herm : AT.IsHermitian := isHermitian_smul_real (-η) (hS_herm T)
    let U : Matrix (Fin n) (Fin n) ℝ := hAT_herm.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
    let Qtilde : Matrix (Fin n) (Fin n) ℝ := star U * QStar * U
    have hQt_psd : Qtilde.PosSemidef := hQ_psd.conjTranspose_mul_mul_same U
    have hq_nn : ∀ i : Fin n, 0 ≤ Qtilde i i := fun i => hQt_psd.diag_nonneg
    have hq_sum : ∑ i : Fin n, Qtilde i i = 1 := by
      have htr : Qtilde.trace = QStar.trace := by
        simp only [Qtilde]
        rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
      rw [hQ_tr] at htr
      exact htr
    have hAT_Q : (AT * QStar).trace = ∑ i : Fin n, Qtilde i i * hAT_herm.eigenvalues i := by
      have hspec : AT = U * Matrix.diagonal hAT_herm.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply] using hAT_herm.spectral_theorem
      calc
        (AT * QStar).trace = (U * Matrix.diagonal hAT_herm.eigenvalues * star U * QStar).trace := by
          conv_lhs => rw [hspec]
        _ = (U * (Matrix.diagonal hAT_herm.eigenvalues * star U * QStar)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal hAT_herm.eigenvalues * star U * QStar * U).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal hAT_herm.eigenvalues * Qtilde).trace := by
              simp only [Qtilde, Matrix.mul_assoc]
        _ = ∑ i : Fin n, Qtilde i i * hAT_herm.eigenvalues i := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_eq_single i]
              · simp [mul_comm]
              · intro j _ hji; simp [Ne.symm hji]
              · intro h; exact absurd (Finset.mem_univ i) h
    have hexp_Q : (NormedSpace.exp AT * QStar).trace =
        ∑ i : Fin n, Qtilde i i * Real.exp (hAT_herm.eigenvalues i) := by
      calc
        (NormedSpace.exp AT * QStar).trace
            = (U * Matrix.diagonal (fun i => Real.exp (hAT_herm.eigenvalues i)) * star U * QStar).trace := by
              rw [exp_isHermitian_spectral hAT_herm]
        _ = (U * (Matrix.diagonal (fun i => Real.exp (hAT_herm.eigenvalues i)) * star U * QStar)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => Real.exp (hAT_herm.eigenvalues i)) * star U * QStar * U).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i => Real.exp (hAT_herm.eigenvalues i)) * Qtilde).trace := by
              simp only [Qtilde, Matrix.mul_assoc]
        _ = ∑ i : Fin n, Qtilde i i * Real.exp (hAT_herm.eigenvalues i) := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_eq_single i]
              · simp [mul_comm]
              · intro j _ hji; simp [Ne.symm hji]
              · intro h; exact absurd (Finset.mem_univ i) h
    have hjensen : Real.exp (AT * QStar).trace ≤ (NormedSpace.exp AT * QStar).trace := by
      rw [hAT_Q, hexp_Q]
      simpa [smul_eq_mul] using
        convexOn_exp.map_sum_le (fun i _ => hq_nn i) hq_sum (fun i _ => Set.mem_univ _)
    -- Compare (exp AT * QStar).trace = (W T * QStar).trace ≤ (W T).trace since QStar ≤ 1.
    have hWT_Q : (NormedSpace.exp AT * QStar).trace = (W T * QStar).trace := by
      change (NormedSpace.exp AT * QStar).trace = ((P_U * NormedSpace.exp AT * P_U) * QStar).trace
      calc
        (NormedSpace.exp AT * QStar).trace
            = (NormedSpace.exp AT * (P_U * QStar * P_U)).trace := by rw [hQ_proj]
        _ = (NormedSpace.exp AT * P_U * QStar * P_U).trace := by simp only [Matrix.mul_assoc]
        _ = (P_U * (NormedSpace.exp AT * P_U * QStar)).trace := Matrix.trace_mul_comm _ _
        _ = ((P_U * NormedSpace.exp AT * P_U) * QStar).trace := by simp only [Matrix.mul_assoc]
    have h1mQ : ((1 : Matrix (Fin n) (Fin n) ℝ) - QStar).PosSemidef := by
      let UQ : Matrix (Fin n) (Fin n) ℝ := hQ_psd.1.eigenvectorUnitary
      have hUUQ : UQ * star UQ = 1 := Unitary.coe_mul_star_self _
      have hspecQ : QStar = UQ * Matrix.diagonal hQ_psd.1.eigenvalues * star UQ := by
        simpa [UQ, Unitary.conjStarAlgAut_apply] using hQ_psd.1.spectral_theorem
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = UQ * Matrix.diagonal (fun _ => (1 : ℝ)) * star UQ := by
        simp [Matrix.diagonal_one, hUUQ]
      have heig_le : ∀ i : Fin n, hQ_psd.1.eigenvalues i ≤ 1 := by
        intro i
        have hsum_eig : ∑ j : Fin n, hQ_psd.1.eigenvalues j = 1 := by
          have := hQ_psd.1.trace_eq_sum_eigenvalues
          simpa [hQ_tr] using this.symm
        calc
          hQ_psd.1.eigenvalues i ≤ ∑ j : Fin n, hQ_psd.1.eigenvalues j :=
            Finset.single_le_sum (fun j _ => hQ_psd.eigenvalues_nonneg j) (Finset.mem_univ i)
          _ = 1 := hsum_eig
      have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - QStar =
          UQ * Matrix.diagonal (fun i => 1 - hQ_psd.1.eigenvalues i) * star UQ := by
        rw [h1]
        conv_lhs => arg 2; rw [hspecQ]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
      rw [heq]
      refine (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
        (Unitary.isUnit_coe (U := hQ_psd.1.eigenvectorUnitary))).mpr ?_
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      linarith [heig_le i]
    have hWT_psd : (W T).PosSemidef := by
      have h := (exp_posDef hAT_herm).posSemidef.conjTranspose_mul_mul_same P_U
      rwa [hP_herm.eq] at h
    have hle_WT : (W T * QStar).trace ≤ (W T).trace := by
      have hnn := trace_posSemidef_mul_nonneg hWT_psd h1mQ
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub] at hnn
      linarith
    have hexp_le_WT : Real.exp (AT * QStar).trace ≤ (W T).trace :=
      hjensen.trans (hWT_Q.le.trans hle_WT)
    have hAT_sum : (AT * QStar).trace = -η * ∑ t : Fin T, (M t * QStar).trace := by
      simp only [AT, S, hfiltT, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul,
        Matrix.trace_sum, smul_eq_mul]
    rw [← hAT_sum]
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le_WT
    rwa [Real.log_exp] at hlog
  -- Combine lower bound, telescoping upper bound, and hW0_le; divide by η * T.
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hηT_pos : 0 < η * (T : ℝ) := mul_pos hη hT_pos
  have hcomb : η * ∑ t : Fin T, (M t * Q t).trace ≤
      η * ∑ t : Fin T, (M t * QStar).trace + (T : ℝ) * ((1 / 2 : ℝ) * η ^ 2) +
        Real.log (n : ℝ) := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hηT_pos)
  have hlhs : (η * ∑ t : Fin T, (M t * Q t).trace) / (η * (T : ℝ)) =
      (1 / (T : ℝ)) * ∑ t : Fin T, (M t * Q t).trace := by
    field_simp [ne_of_gt hη, ne_of_gt hT_pos]
  have hrhs : (η * ∑ t : Fin T, (M t * QStar).trace + (T : ℝ) * ((1 / 2 : ℝ) * η ^ 2) +
      Real.log (n : ℝ)) / (η * (T : ℝ)) =
      (1 / (T : ℝ)) * ∑ t : Fin T, (M t * QStar).trace + η / 2 +
        Real.log (n : ℝ) / (η * (T : ℝ)) := by
    field_simp [ne_of_gt hη, ne_of_gt hT_pos]
  linarith

/-! ## Part 2: Elementary Rademacher JL + Anti-Concentration (THEORY.md §4.4) -/

/-- Rademacher sign `±1` of a Boolean bit. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform expectation over `ξ ∈ {±1}^d` (represented as `Fin d → Bool`). -/
noncomputable def radExpect {d : ℕ} (F : (Fin d → Bool) → ℝ) : ℝ :=
  (∑ ξ : Fin d → Bool, F ξ) / (2 : ℝ) ^ d

/-- Uniform probability over `ξ ∈ {±1}^d`. -/
noncomputable def radProb {d : ℕ} (P : (Fin d → Bool) → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ d

/-- Rademacher linear form `⟨v, ξ⟩ = ∑_i v_i ξ_i`. -/
def radDot {d : ℕ} (v : Fin d → ℝ) (ξ : Fin d → Bool) : ℝ :=
  ∑ i : Fin d, v i * radSign (ξ i)

/-- Uniform expectation over `k` independent Rademacher vectors `G : Fin k → Fin d → Bool`. -/
noncomputable def radMatExpect {k d : ℕ} (F : (Fin k → Fin d → Bool) → ℝ) : ℝ :=
  (∑ G : Fin k → Fin d → Bool, F G) / ((2 : ℝ) ^ d) ^ k

/-- Uniform probability over `k` independent Rademacher vectors `G : Fin k → Fin d → Bool`. -/
noncomputable def radMatProb {k d : ℕ} (P : (Fin k → Fin d → Bool) → Prop)
    [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / ((2 : ℝ) ^ d) ^ k

private def finSuccEquiv (d : ℕ) (α : Type*) : (Fin (d + 1) → α) ≃ (Fin d → α) × α where
  toFun f := (fun i => f i.castSucc, f (Fin.last d))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext
    · simp
    · simp

theorem radExpect_zero (F : (Fin 0 → Bool) → ℝ) : radExpect F = F Fin.elim0 := by
  unfold radExpect
  have h : ∑ ξ : Fin 0 → Bool, F ξ = F Fin.elim0 := by
    rw [Finset.sum_eq_single Fin.elim0]
    · intro ξ _ hne; exact absurd (Subsingleton.elim ξ Fin.elim0) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h, pow_zero, div_one]

theorem radExpect_succ {d : ℕ} (F : (Fin (d + 1) → Bool) → ℝ) :
    radExpect F =
      (radExpect (fun ξ => F (Fin.snoc ξ true)) +
        radExpect (fun ξ => F (Fin.snoc ξ false))) / 2 := by
  unfold radExpect
  have hsum : ∑ ξ : Fin (d + 1) → Bool, F ξ =
      (∑ ξ : Fin d → Bool, F (Fin.snoc ξ true)) + (∑ ξ : Fin d → Bool, F (Fin.snoc ξ false)) := by
    rw [← Fintype.sum_equiv (finSuccEquiv d Bool).symm
      (fun p => F (Fin.snoc p.1 p.2)) F (fun _ => rfl)]
    rw [Fintype.sum_prod_type_right]
    simp only [Fintype.sum_bool]
  rw [hsum, pow_succ]
  ring

theorem radExpect_const {d : ℕ} (c : ℝ) : radExpect (fun _ : Fin d → Bool => c) = c := by
  unfold radExpect
  have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  field_simp [hne]

theorem radExpect_add {d : ℕ} (F G : (Fin d → Bool) → ℝ) :
    radExpect (fun ξ => F ξ + G ξ) = radExpect F + radExpect G := by
  simp [radExpect, Finset.sum_add_distrib, add_div]

theorem radExpect_mul_const {d : ℕ} (F : (Fin d → Bool) → ℝ) (c : ℝ) :
    radExpect (fun ξ => F ξ * c) = radExpect F * c := by
  simp [radExpect, ← Finset.sum_mul, mul_div_right_comm]

theorem radExpect_const_mul {d : ℕ} (c : ℝ) (F : (Fin d → Bool) → ℝ) :
    radExpect (fun ξ => c * F ξ) = c * radExpect F := by
  simp [radExpect, ← Finset.mul_sum, mul_div_assoc]

theorem radExpect_le {d : ℕ} {F G : (Fin d → Bool) → ℝ} (h : ∀ ξ, F ξ ≤ G ξ) :
    radExpect F ≤ radExpect G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ξ _ => h ξ)) (by positivity)

theorem radExpect_nonneg {d : ℕ} {F : (Fin d → Bool) → ℝ} (h : ∀ ξ, 0 ≤ F ξ) :
    0 ≤ radExpect F :=
  div_nonneg (Finset.sum_nonneg (fun ξ _ => h ξ)) (by positivity)

theorem radProb_eq_expect {d : ℕ} (P : (Fin d → Bool) → Prop) [DecidablePred P] :
    radProb P = radExpect (fun ξ => if P ξ then (1 : ℝ) else 0) := by
  simp [radProb, radExpect]

theorem radMatExpect_prod {k d : ℕ} (f : (Fin d → Bool) → ℝ) :
    radMatExpect (fun G : Fin k → Fin d → Bool => ∏ j : Fin k, f (G j)) = (radExpect f) ^ k := by
  induction k with
  | zero =>
    unfold radMatExpect
    simp
  | succ k ih =>
    unfold radMatExpect
    have hsum : ∑ G : Fin (k + 1) → Fin d → Bool, ∏ j : Fin (k + 1), f (G j) =
        (∑ G : Fin k → Fin d → Bool, ∏ j : Fin k, f (G j)) * (∑ ξ : Fin d → Bool, f ξ) := by
      rw [← Fintype.sum_equiv (finSuccEquiv k (Fin d → Bool)).symm
        (fun p => ∏ j : Fin (k + 1), f ((finSuccEquiv k (Fin d → Bool)).symm p j))
        (fun G => ∏ j : Fin (k + 1), f (G j))
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [finSuccEquiv, Equiv.coe_fn_symm_mk, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum, pow_succ, pow_succ, mul_div_mul_comm]
    unfold radMatExpect at ih
    rw [ih]
    rfl

theorem radMat_markov {k d : ℕ} {F : (Fin k → Fin d → Bool) → ℝ}
    (hF : ∀ G, 0 ≤ F G) {a : ℝ} (ha : 0 < a)
    (P : (Fin k → Fin d → Bool) → Prop) [DecidablePred P]
    (hP : ∀ G, P G → a ≤ F G) :
    radMatProb P ≤ radMatExpect F / a := by
  unfold radMatProb radMatExpect
  have hden : 0 < ((2 : ℝ) ^ d) ^ k := by positivity
  rw [div_div, div_le_div_iff₀ hden (mul_pos hden ha)]
  have hsum : a * ((Finset.univ.filter P).card : ℝ) ≤ ∑ G : Fin k → Fin d → Bool, F G := by
    calc
      a * ((Finset.univ.filter P).card : ℝ)
          = ∑ _G ∈ Finset.univ.filter P, a := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ G ∈ Finset.univ.filter P, F G :=
            Finset.sum_le_sum (fun G hG => hP G (Finset.mem_filter.mp hG).2)
      _ ≤ ∑ G : Fin k → Fin d → Bool, F G :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun G _ _ => hF G)
  nlinarith

/-- **Sub-Gaussian MGF bound for Rademacher vectors**:
`E[exp(t ⟨v, ξ⟩)] ≤ exp(t² ‖v‖₂² / 2)`. -/
theorem rademacher_mgf_le {d : ℕ} (v : Fin d → ℝ) (t : ℝ) :
    radExpect (fun ξ => Real.exp (t * radDot v ξ)) ≤
      Real.exp (t ^ 2 * (∑ i : Fin d, (v i) ^ 2) / 2) := by
  induction d with
  | zero =>
    rw [radExpect_zero]
    simp [radDot]
  | succ d ih =>
    rw [radExpect_succ]
    let v' : Fin d → ℝ := fun i => v i.castSucc
    have hdot_t : ∀ ξ, radDot v (Fin.snoc ξ true) = radDot v' ξ + v (Fin.last d) := by
      intro ξ; simp [radDot, v', Fin.sum_univ_castSucc, radSign]
    have hdot_f : ∀ ξ, radDot v (Fin.snoc ξ false) = radDot v' ξ - v (Fin.last d) := by
      intro ξ; simp [radDot, v', Fin.sum_univ_castSucc, radSign]; ring
    have h1 : radExpect (fun ξ => Real.exp (t * radDot v (Fin.snoc ξ true))) =
        radExpect (fun ξ => Real.exp (t * radDot v' ξ)) * Real.exp (t * v (Fin.last d)) := by
      rw [← radExpect_mul_const]
      congr 1; funext ξ; rw [hdot_t, mul_add, Real.exp_add]
    have h2 : radExpect (fun ξ => Real.exp (t * radDot v (Fin.snoc ξ false))) =
        radExpect (fun ξ => Real.exp (t * radDot v' ξ)) * Real.exp (-(t * v (Fin.last d))) := by
      rw [← radExpect_mul_const]
      congr 1; funext ξ; rw [hdot_f, mul_sub, sub_eq_add_neg, Real.exp_add]
    rw [h1, h2]
    have hfac : (radExpect (fun ξ => Real.exp (t * radDot v' ξ)) * Real.exp (t * v (Fin.last d)) +
        radExpect (fun ξ => Real.exp (t * radDot v' ξ)) * Real.exp (-(t * v (Fin.last d)))) / 2 =
        radExpect (fun ξ => Real.exp (t * radDot v' ξ)) * Real.cosh (t * v (Fin.last d)) := by
      rw [Real.cosh_eq]; ring
    rw [hfac]
    have hcosh : Real.cosh (t * v (Fin.last d)) ≤ Real.exp ((t * v (Fin.last d)) ^ 2 / 2) :=
      Real.cosh_le_exp_half_sq (t * v (Fin.last d))
    have hnn : 0 ≤ radExpect (fun ξ => Real.exp (t * radDot v' ξ)) :=
      radExpect_nonneg (fun _ => le_of_lt (Real.exp_pos _))
    have hmul := mul_le_mul (ih v') hcosh (le_of_lt (Real.cosh_pos _)) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    rw [Fin.sum_univ_castSucc]
    refine hmul.trans_eq ?_
    congr 1
    simp only [v']
    ring

/-- Exact second moment of a Rademacher linear form: `E[⟨v, ξ⟩²] = ‖v‖₂²`. -/
theorem rademacher_second_moment {d : ℕ} (v : Fin d → ℝ) :
    radExpect (fun ξ => (radDot v ξ) ^ 2) = ∑ i : Fin d, (v i) ^ 2 := by
  induction d with
  | zero =>
    rw [radExpect_zero]; simp [radDot]
  | succ d ih =>
    rw [radExpect_succ]
    let v' : Fin d → ℝ := fun i => v i.castSucc
    have havg : (radExpect (fun ξ => (radDot v (Fin.snoc ξ true)) ^ 2) +
        radExpect (fun ξ => (radDot v (Fin.snoc ξ false)) ^ 2)) / 2 =
        radExpect (fun ξ => (radDot v' ξ) ^ 2 + (v (Fin.last d)) ^ 2) := by
      rw [← radExpect_add, div_eq_mul_inv, ← radExpect_mul_const]
      congr 1; funext ξ
      simp only [radDot, v', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, radSign,
        ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
      ring
    rw [havg, radExpect_add, radExpect_const, ih v', Fin.sum_univ_castSucc]

/-- Fourth moment bound: `E[⟨v, ξ⟩⁴] ≤ 3 ‖v‖₂⁴`. -/
theorem rademacher_fourth_moment_le {d : ℕ} (v : Fin d → ℝ) :
    radExpect (fun ξ => (radDot v ξ) ^ 4) ≤ 3 * (∑ i : Fin d, (v i) ^ 2) ^ 2 := by
  induction d with
  | zero =>
    rw [radExpect_zero]; simp [radDot]
  | succ d ih =>
    rw [radExpect_succ]
    let v' : Fin d → ℝ := fun i => v i.castSucc
    set c : ℝ := v (Fin.last d)
    have havg : (radExpect (fun ξ => (radDot v (Fin.snoc ξ true)) ^ 4) +
        radExpect (fun ξ => (radDot v (Fin.snoc ξ false)) ^ 4)) / 2 =
        radExpect (fun ξ => (radDot v' ξ) ^ 4 + 6 * c ^ 2 * (radDot v' ξ) ^ 2 + c ^ 4) := by
      rw [← radExpect_add, div_eq_mul_inv, ← radExpect_mul_const]
      congr 1; funext ξ
      simp only [radDot, v', c, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, radSign,
        ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
      ring
    rw [havg, radExpect_add, radExpect_add, radExpect_const_mul, radExpect_const,
      rademacher_second_moment v', Fin.sum_univ_castSucc]
    have hih := ih v'
    have hpow4 : 0 ≤ c ^ 4 := by positivity
    nlinarith

/-- Helper: `2^m * m! ≤ (2 * m)!` for all `m : ℕ`. -/
private theorem two_pow_mul_fact_le_double_fact : ∀ m : ℕ, 2 ^ m * Nat.factorial m ≤ Nat.factorial (2 * m)
  | 0 => by simp
  | m + 1 => by
    have ih := two_pow_mul_fact_le_double_fact m
    have h1 : Nat.factorial (2 * (m + 1)) = (2 * m + 2) * (2 * m + 1) * Nat.factorial (2 * m) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have h2 : 2 ^ (m + 1) * Nat.factorial (m + 1) = (2 * m + 2) * (2 ^ m * Nat.factorial m) := by
      rw [pow_succ, Nat.factorial_succ]; ring
    rw [h1, h2]
    calc
      (2 * m + 2) * (2 ^ m * Nat.factorial m) ≤ (2 * m + 2) * Nat.factorial (2 * m) := Nat.mul_le_mul_left _ ih
      _ ≤ (2 * m + 2) * ((2 * m + 1) * Nat.factorial (2 * m)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      _ = (2 * m + 2) * (2 * m + 1) * Nat.factorial (2 * m) := by ring

/-- Even-power binomial average:
`((a + c)^(2m) + (a - c)^(2m)) / 2 = ∑_{k=0}^m C(2m, 2k) a^(2k) c^(2(m-k))`. -/
private theorem even_pow_avg (a c : ℝ) (m : ℕ) :
    ((a + c) ^ (2 * m) + (a - c) ^ (2 * m)) / 2 =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (2 * m) (2 * k) : ℝ) * a ^ (2 * k) * c ^ (2 * (m - k)) := by
  have h1 := add_pow a c (2 * m)
  have h2 := add_pow a (-c) (2 * m)
  rw [← sub_eq_add_neg] at h2
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.sum_div]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 1)) (fun j => Even j)]
  have hodd : ∑ j ∈ (Finset.range (2 * m + 1)).filter (fun j => ¬ Even j),
      (a ^ j * c ^ (2 * m - j) * (Nat.choose (2 * m) j : ℝ) +
        a ^ j * (-c) ^ (2 * m - j) * (Nat.choose (2 * m) j : ℝ)) / 2 = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hlt : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have hne : ¬ Even j := (Finset.mem_filter.mp hj).2
    have hodd_rem : ∃ q : ℕ, 2 * m - j = 2 * q + 1 := by
      rw [Nat.not_even_iff_odd] at hne
      obtain ⟨r, hr⟩ := hne
      exact ⟨m - r - 1, by omega⟩
    obtain ⟨q, hq⟩ := hodd_rem
    have hneg : (-c) ^ (2 * q + 1) = -(c ^ (2 * q + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]; ring
    rw [hq, hneg]
    ring
  rw [hodd, add_zero]
  refine Finset.sum_bij (fun j _ => j / 2) ?_ ?_ ?_ ?_
  · intro j hj
    have hlt : j < 2 * m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ hdiv
    obtain ⟨r₁, hr₁⟩ := (Finset.mem_filter.mp hj₁).2
    obtain ⟨r₂, hr₂⟩ := (Finset.mem_filter.mp hj₂).2
    omega
  · intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨2 * k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, by omega⟩⟩, by omega⟩
  · intro j hj
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
    have hj_eq : j = 2 * k := by omega
    have hjdiv : j / 2 = k := by omega
    have hkm : k ≤ m := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      omega
    have hrem : 2 * m - 2 * k = 2 * (m - k) := by omega
    have hneg : (-c) ^ (2 * (m - k)) = c ^ (2 * (m - k)) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    rw [hjdiv, hj_eq, hrem, hneg]
    ring

/-- **Gaussian-dominated `2m`-th moment bound for Rademacher sums**:
`E[⟨v, ξ⟩^(2m)] ≤ ((2m)! / (2^m m!)) * (‖v‖₂²)^m`. -/
theorem rademacher_even_moment_le {d : ℕ} (v : Fin d → ℝ) :
    ∀ m : ℕ,
      radExpect (fun ξ => (radDot v ξ) ^ (2 * m)) ≤
        ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))) * (∑ i : Fin d, (v i) ^ 2) ^ m := by
  induction d with
  | zero =>
    intro m
    rw [radExpect_zero]
    cases m with
    | zero => simp [radDot]
    | succ m => simp [radDot]
  | succ d ih =>
    intro m
    rw [radExpect_succ]
    let v' : Fin d → ℝ := fun i => v i.castSucc
    set c : ℝ := v (Fin.last d)
    set A : ℝ := ∑ i : Fin d, (v' i) ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have havg : (radExpect (fun ξ => (radDot v (Fin.snoc ξ true)) ^ (2 * m)) +
        radExpect (fun ξ => (radDot v (Fin.snoc ξ false)) ^ (2 * m))) / 2 =
        radExpect (fun ξ =>
          ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (2 * m) (2 * k) : ℝ) * (radDot v' ξ) ^ (2 * k) * c ^ (2 * (m - k))) := by
      rw [← radExpect_add, div_eq_mul_inv, ← radExpect_mul_const]
      congr 1; funext ξ
      have h1 : radDot v (Fin.snoc ξ true) = radDot v' ξ + c := by
        simp [radDot, v', c, Fin.sum_univ_castSucc, radSign]
      have h2 : radDot v (Fin.snoc ξ false) = radDot v' ξ - c := by
        simp [radDot, v', c, Fin.sum_univ_castSucc, radSign]; ring
      rw [h1, h2, ← even_pow_avg (radDot v' ξ) c m]
      ring
    rw [havg]
    have hpull : radExpect (fun ξ =>
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (2 * m) (2 * k) : ℝ) * (radDot v' ξ) ^ (2 * k) * c ^ (2 * (m - k))) =
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (2 * m) (2 * k) : ℝ) * c ^ (2 * (m - k)) *
            radExpect (fun ξ => (radDot v' ξ) ^ (2 * k)) := by
      unfold radExpect
      rw [Finset.sum_comm, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      have : ∑ ξ : Fin d → Bool,
          (Nat.choose (2 * m) (2 * k) : ℝ) * (radDot v' ξ) ^ (2 * k) * c ^ (2 * (m - k)) =
          (Nat.choose (2 * m) (2 * k) : ℝ) * c ^ (2 * (m - k)) *
            ∑ ξ : Fin d → Bool, (radDot v' ξ) ^ (2 * k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ξ _; ring
      rw [this, mul_div_assoc]
    rw [hpull]
    have hterm_le : ∀ k ∈ Finset.range (m + 1),
        (Nat.choose (2 * m) (2 * k) : ℝ) * c ^ (2 * (m - k)) *
          radExpect (fun ξ => (radDot v' ξ) ^ (2 * k)) ≤
        ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))) *
          (A ^ k * (c ^ 2) ^ (m - k) * (Nat.choose m k : ℝ)) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : radExpect (fun ξ => (radDot v' ξ) ^ (2 * k)) ≤
          ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) * A ^ k := ih v' k
      have hge1 : (1 : ℝ) ≤ (Nat.factorial (2 * (m - k)) : ℝ) / ((2 : ℝ) ^ (m - k) * (Nat.factorial (m - k) : ℝ)) := by
        rw [one_le_div (by positivity)]
        exact_mod_cast two_pow_mul_fact_le_double_fact (m - k)
      have hcomb : (Nat.choose (2 * m) (2 * k) : ℝ) *
          ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) *
          ((Nat.factorial (2 * (m - k)) : ℝ) / ((2 : ℝ) ^ (m - k) * (Nat.factorial (m - k) : ℝ))) =
          ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))) * (Nat.choose m k : ℝ) := by
        have hc1 : (Nat.choose (2 * m) (2 * k) : ℝ) * (Nat.factorial (2 * k) : ℝ) * (Nat.factorial (2 * (m - k)) : ℝ) =
            (Nat.factorial (2 * m) : ℝ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := 2 * k) (by omega)
          have hsub : 2 * m - 2 * k = 2 * (m - k) := by omega
          rw [hsub] at h
          exact_mod_cast h
        have hc2 : (Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ) = (Nat.factorial m : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
        have hpow2 : (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) = (2 : ℝ) ^ m := by
          rw [← pow_add, Nat.add_sub_of_le hkm]
        have hne1 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
        have hne2 : (2 : ℝ) ^ (m - k) ≠ 0 := pow_ne_zero (m - k) two_ne_zero
        have hne3 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
        have hne4 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hne5 : (Nat.factorial (m - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
        have hne6 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [hne1, hne2, hne3, hne4, hne5, hne6]
        calc
          (Nat.choose (2 * m) (2 * k) : ℝ) * (Nat.factorial (2 * k) : ℝ) * (Nat.factorial (2 * (m - k)) : ℝ) *
              (2 : ℝ) ^ m * (Nat.factorial m : ℝ)
              = (Nat.factorial (2 * m) : ℝ) * (2 : ℝ) ^ m * (Nat.factorial m : ℝ) := by rw [hc1]
          _ = (Nat.factorial (2 * m) : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (m - k)) *
                ((Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ)) := by rw [hpow2, hc2]
          _ = (2 : ℝ) ^ k * (Nat.factorial k : ℝ) * (2 : ℝ) ^ (m - k) *
                (Nat.factorial (m - k) : ℝ) * (Nat.factorial (2 * m) : ℝ) *
                (Nat.choose m k : ℝ) := by ring
      have hc2_eq : c ^ (2 * (m - k)) = (c ^ 2) ^ (m - k) := by rw [pow_mul]
      have hnn : 0 ≤ (Nat.choose (2 * m) (2 * k) : ℝ) * (c ^ 2) ^ (m - k) := by positivity
      calc
        (Nat.choose (2 * m) (2 * k) : ℝ) * c ^ (2 * (m - k)) *
            radExpect (fun ξ => (radDot v' ξ) ^ (2 * k))
            ≤ (Nat.choose (2 * m) (2 * k) : ℝ) * (c ^ 2) ^ (m - k) *
                (((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) * A ^ k) := by
              rw [hc2_eq]; exact mul_le_mul_of_nonneg_left h1 hnn
        _ ≤ (Nat.choose (2 * m) (2 * k) : ℝ) * (c ^ 2) ^ (m - k) *
              (((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) * A ^ k) *
              ((Nat.factorial (2 * (m - k)) : ℝ) / ((2 : ℝ) ^ (m - k) * (Nat.factorial (m - k) : ℝ))) :=
              le_mul_of_one_le_right (by positivity) hge1
        _ = ((Nat.choose (2 * m) (2 * k) : ℝ) *
              ((Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ))) *
              ((Nat.factorial (2 * (m - k)) : ℝ) / ((2 : ℝ) ^ (m - k) * (Nat.factorial (m - k) : ℝ)))) *
              (A ^ k * (c ^ 2) ^ (m - k)) := by ring
        _ = ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))) *
              (A ^ k * (c ^ 2) ^ (m - k) * (Nat.choose m k : ℝ)) := by rw [hcomb]; ring
    calc
      ∑ k ∈ Finset.range (m + 1),
          (Nat.choose (2 * m) (2 * k) : ℝ) * c ^ (2 * (m - k)) *
            radExpect (fun ξ => (radDot v' ξ) ^ (2 * k))
          ≤ ∑ k ∈ Finset.range (m + 1),
              ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))) *
                (A ^ k * (c ^ 2) ^ (m - k) * (Nat.choose m k : ℝ)) :=
            Finset.sum_le_sum hterm_le
      _ = ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))) *
            ∑ k ∈ Finset.range (m + 1), A ^ k * (c ^ 2) ^ (m - k) * (Nat.choose m k : ℝ) :=
            (Finset.mul_sum _ _ _).symm
      _ = ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))) * (A + c ^ 2) ^ m := by
            rw [← add_pow]
      _ = ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))) * (∑ i : Fin (d + 1), (v i) ^ 2) ^ m := by
            rw [Fin.sum_univ_castSucc]

/-- Negative-exponent MGF bound for `S² - 1`: for `0 ≤ lam` and `‖v‖₂² = 1`,
`E[exp(-lam * (⟨v, ξ⟩² - 1))] ≤ exp(2 * lam²)`. -/
theorem rademacher_sq_mgf_neg_le {d : ℕ} {v : Fin d → ℝ}
    (hv : ∑ i : Fin d, (v i) ^ 2 = 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    radExpect (fun ξ => Real.exp (-lam * ((radDot v ξ) ^ 2 - 1))) ≤ Real.exp (2 * lam ^ 2) := by
  have hexp_neg_le : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    let φ : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
    let φ' : ℝ → ℝ := fun x => -1 + x + Real.exp (-x)
    have hd : ∀ x : ℝ, HasDerivAt φ (φ' x) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (-1 + x) x := by
        have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
        have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
          have hb' := (hasDerivAt_pow 2 x).div_const 2
          rw [show (2 : ℕ) * x ^ (2 - 1) / 2 = x by
            simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring] at hb'
          exact hb'
        exact ha.fun_add hb
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
        have h2' := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg' x)
        simpa [Function.comp_def] using h2'
      have h3 := h1.fun_sub h2
      rw [show -1 + x - -Real.exp (-x) = φ' x by simp only [φ']; ring] at h3
      exact h3
    have hmono : Monotone φ := monotone_of_hasDerivAt_nonneg hd (fun x => by
      change (0 : ℝ) ≤ -1 + x + Real.exp (-x)
      linarith [Real.add_one_le_exp (-x)])
    intro x hx
    have h0 : φ 0 = 0 := by simp [φ]
    have := hmono hx
    dsimp only [φ] at h0 this
    linarith
  have h1 : radExpect (fun ξ => Real.exp (-(lam * (radDot v ξ) ^ 2))) ≤
      1 - lam + (3 / 2 : ℝ) * lam ^ 2 := by
    calc
      radExpect (fun ξ => Real.exp (-(lam * (radDot v ξ) ^ 2)))
          ≤ radExpect (fun ξ =>
              1 - lam * (radDot v ξ) ^ 2 + (lam * (radDot v ξ) ^ 2) ^ 2 / 2) :=
            radExpect_le (fun ξ => hexp_neg_le _ (mul_nonneg hlam (sq_nonneg _)))
      _ = radExpect (fun _ => (1 : ℝ)) +
          radExpect (fun ξ => (-lam) * (radDot v ξ) ^ 2) +
          radExpect (fun ξ => (lam ^ 2 / 2) * (radDot v ξ) ^ 4) := by
            rw [← radExpect_add, ← radExpect_add]
            congr 1; funext ξ; ring
      _ = 1 - lam * radExpect (fun ξ => (radDot v ξ) ^ 2) +
          (lam ^ 2 / 2) * radExpect (fun ξ => (radDot v ξ) ^ 4) := by
            rw [radExpect_const, radExpect_const_mul, radExpect_const_mul]; ring
      _ ≤ 1 - lam * 1 + (lam ^ 2 / 2) * (3 * 1 ^ 2) := by
            rw [rademacher_second_moment v, hv]
            have h4 := rademacher_fourth_moment_le v
            rw [hv] at h4
            nlinarith [sq_nonneg lam]
      _ = 1 - lam + (3 / 2 : ℝ) * lam ^ 2 := by ring
  have hrew : radExpect (fun ξ => Real.exp (-lam * ((radDot v ξ) ^ 2 - 1))) =
      Real.exp lam * radExpect (fun ξ => Real.exp (-(lam * (radDot v ξ) ^ 2))) := by
    rw [← radExpect_const_mul]
    congr 1; funext ξ; rw [← Real.exp_add]; congr 1; ring
  rw [hrew]
  have h2 : 1 - lam + (3 / 2 : ℝ) * lam ^ 2 ≤ Real.exp (-lam + 2 * lam ^ 2) := by
    have ha := Real.add_one_le_exp (-lam + 2 * lam ^ 2)
    nlinarith [sq_nonneg lam]
  calc
    Real.exp lam * radExpect (fun ξ => Real.exp (-(lam * (radDot v ξ) ^ 2)))
        ≤ Real.exp lam * Real.exp (-lam + 2 * lam ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (le_of_lt (Real.exp_pos lam))
    _ = Real.exp (2 * lam ^ 2) := by rw [← Real.exp_add]; congr 1; ring

/-- Positive-exponent MGF bound for `S² - 1`: for `0 ≤ lam ≤ 1/4` and `‖v‖₂² = 1`,
`E[exp(lam * (⟨v, ξ⟩² - 1))] ≤ exp(2 * lam²)`. -/
theorem rademacher_sq_mgf_pos_le {d : ℕ} {v : Fin d → ℝ}
    (hv : ∑ i : Fin d, (v i) ^ 2 = 1) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam4 : lam ≤ 1 / 4) :
    radExpect (fun ξ => Real.exp (lam * ((radDot v ξ) ^ 2 - 1))) ≤ Real.exp (2 * lam ^ 2) := by
  -- Expand E[exp(lam * S²)] as ∑' m, (lam^m / m!) * E[S^(2m)].
  have hseries : HasSum (fun m : ℕ => ((Nat.factorial m : ℝ)⁻¹) * lam ^ m *
      radExpect (fun ξ => (radDot v ξ) ^ (2 * m)))
      (radExpect (fun ξ => Real.exp (lam * (radDot v ξ) ^ 2))) := by
    unfold radExpect
    have hxi : ∀ ξ : Fin d → Bool,
        HasSum (fun m : ℕ => ((Nat.factorial m : ℝ)⁻¹) * lam ^ m * (radDot v ξ) ^ (2 * m))
          (Real.exp (lam * (radDot v ξ) ^ 2)) := by
      intro ξ
      have hs : HasSum (fun m : ℕ => ((Nat.factorial m : ℝ)⁻¹) * (lam * (radDot v ξ) ^ 2) ^ m)
          (Real.exp (lam * (radDot v ξ) ^ 2)) := by
        rw [Real.exp_eq_exp_ℝ]
        simpa [smul_eq_mul] using
          NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (lam * (radDot v ξ) ^ 2)
      refine hs.congr_fun (fun m => by rw [mul_pow, ← pow_mul]; ring)
    have hsum := (hasSum_sum (fun ξ (_ : ξ ∈ (Finset.univ : Finset (Fin d → Bool))) => hxi ξ)).div_const
      ((2 : ℝ) ^ d)
    refine hsum.congr_fun ?_
    intro m
    rw [← Finset.mul_sum, mul_div_assoc]
  -- Bound each coefficient a_m = (2m)! / (2^m * (m!)^2).
  let a : ℕ → ℝ := fun m => (Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)
  have ha_ge : ∀ m : ℕ, 2 ≤ m → a m ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (m - 2) := by
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction j with
    | zero =>
      simp only [a, zero_add]
      norm_num [Nat.factorial]
    | succ j ih =>
      set r : ℕ := j + 2
      have hratio : a (r + 1) ≤ 2 * a r := by
        simp only [a]
        have h2r : (Nat.factorial (2 * (r + 1)) : ℝ) = ((2 * r + 2 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) * (Nat.factorial (2 * r) : ℝ) := by
          have : Nat.factorial (2 * (r + 1)) = (2 * r + 2) * (2 * r + 1) * Nat.factorial (2 * r) := by
            rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
            ring
          exact_mod_cast this
        have hden : (2 : ℝ) ^ (r + 1) * (Nat.factorial (r + 1) : ℝ) ^ 2 =
            2 * ((r + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ r * (Nat.factorial r : ℝ) ^ 2) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_pow]; ring
        rw [h2r, hden]
        have hpos1 : (0 : ℝ) < (2 : ℝ) ^ r * (Nat.factorial r : ℝ) ^ 2 := by positivity
        have hpos2 : (0 : ℝ) < 2 * ((r + 1 : ℕ) : ℝ) ^ 2 := by positivity
        rw [div_le_iff₀ (mul_pos hpos2 hpos1)]
        have hcancel : 2 * ((Nat.factorial (2 * r) : ℝ) / ((2 : ℝ) ^ r * (Nat.factorial r : ℝ) ^ 2)) *
            (2 * ((r + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ r * (Nat.factorial r : ℝ) ^ 2)) =
            4 * ((r + 1 : ℕ) : ℝ) ^ 2 * (Nat.factorial (2 * r) : ℝ) := by
          field_simp [ne_of_gt hpos1]; ring
        rw [hcancel]
        have hcmp : ((2 * r + 2 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ≤ 4 * ((r + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith
        exact mul_le_mul_of_nonneg_right hcmp (Nat.cast_nonneg _)
      have hsub : j + 1 + 2 - 2 = (j + 2 - 2) + 1 := by omega
      have hstep : a (j + 1 + 2) = a (r + 1) := rfl
      have hih : a r ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (r - 2) := ih (by omega)
      rw [hstep, hsub, pow_succ']
      linarith [hih, hratio]
  -- Majorant series b_m: b_0 = 1, b_1 = lam, b_{j+2} = (3/2) * lam^2 * (2 * lam)^j.
  let b : ℕ → ℝ := fun m =>
    match m with
    | 0 => 1
    | 1 => lam
    | j + 2 => (3 / 2 : ℝ) * lam ^ 2 * (2 * lam) ^ j
  have h2lam_lt : 2 * lam < 1 := by linarith
  have h2lam_nn : 0 ≤ 2 * lam := by linarith
  have hb_sum : HasSum b (1 + lam + (3 / 2 : ℝ) * lam ^ 2 * (1 - 2 * lam)⁻¹) := by
    have hgeom : HasSum (fun j : ℕ => (3 / 2 : ℝ) * lam ^ 2 * (2 * lam) ^ j)
        ((3 / 2 : ℝ) * lam ^ 2 * (1 - 2 * lam)⁻¹) :=
      (hasSum_geometric_of_lt_one h2lam_nn h2lam_lt).mul_left ((3 / 2 : ℝ) * lam ^ 2)
    refine (hasSum_nat_add_iff' (f := b) 2).mp ?_
    have hsub : 1 + lam + (3 / 2 : ℝ) * lam ^ 2 * (1 - 2 * lam)⁻¹ -
        ∑ i ∈ Finset.range 2, b i = (3 / 2 : ℝ) * lam ^ 2 * (1 - 2 * lam)⁻¹ := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [b]
      ring
    rw [hsub]
    exact hgeom
  have hterm_le : ∀ m : ℕ,
      ((Nat.factorial m : ℝ)⁻¹) * lam ^ m * radExpect (fun ξ => (radDot v ξ) ^ (2 * m)) ≤ b m := by
    intro m
    have hmom := rademacher_even_moment_le v m
    rw [hv, one_pow, mul_one] at hmom
    have hstep1 : ((Nat.factorial m : ℝ)⁻¹) * lam ^ m * radExpect (fun ξ => (radDot v ξ) ^ (2 * m)) ≤
        a m * lam ^ m := by
      have hnn : 0 ≤ ((Nat.factorial m : ℝ)⁻¹) * lam ^ m := by positivity
      calc
        ((Nat.factorial m : ℝ)⁻¹) * lam ^ m * radExpect (fun ξ => (radDot v ξ) ^ (2 * m))
            ≤ ((Nat.factorial m : ℝ)⁻¹) * lam ^ m * ((Nat.factorial (2 * m) : ℝ) / ((2 : ℝ) ^ m * (Nat.factorial m : ℝ))) :=
              mul_le_mul_of_nonneg_left hmom hnn
        _ = a m * lam ^ m := by simp only [a]; ring
    cases m with
    | zero =>
      refine hstep1.trans_eq ?_
      simp [a, b]
    | succ m =>
      cases m with
      | zero =>
        refine hstep1.trans_eq ?_
        simp [a, b, Nat.factorial]
      | succ j =>
        have ha2 := ha_ge (j + 2) (by omega)
        have hsub : j + 2 - 2 = j := by omega
        rw [hsub] at ha2
        calc
          (Nat.factorial (j + 2) : ℝ)⁻¹ * lam ^ (j + 2) * radExpect (fun ξ => (radDot v ξ) ^ (2 * (j + 2)))
              ≤ a (j + 2) * lam ^ (j + 2) := hstep1
          _ ≤ ((3 / 2 : ℝ) * (2 : ℝ) ^ j) * lam ^ (j + 2) :=
                mul_le_mul_of_nonneg_right ha2 (pow_nonneg hlam0 _)
          _ = b (j + 2) := by simp only [b, mul_pow, pow_add]; ring
  have hbound1 : radExpect (fun ξ => Real.exp (lam * (radDot v ξ) ^ 2)) ≤
      1 + lam + (3 / 2 : ℝ) * lam ^ 2 * (1 - 2 * lam)⁻¹ :=
    hasSum_le hterm_le hseries hb_sum
  have hquad_exp : ∀ u : ℝ, 0 ≤ u → 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    let φ : ℝ → ℝ := fun u => Real.exp u - (1 + u + u ^ 2 / 2)
    let φ' : ℝ → ℝ := fun u => Real.exp u - (1 + u)
    have hd : ∀ u : ℝ, HasDerivAt φ (φ' u) u := by
      intro u
      have h1 : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 / 2) (1 + u) u := by
        have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
          simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
        have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u := by
          have hb' := (hasDerivAt_pow 2 u).div_const 2
          rw [show (2 : ℕ) * u ^ (2 - 1) / 2 = u by
            simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring] at hb'
          exact hb'
        exact ha.fun_add hb
      exact (Real.hasDerivAt_exp u).fun_sub h1
    have hmono : Monotone φ := monotone_of_hasDerivAt_nonneg hd (fun u => by
      change (0 : ℝ) ≤ Real.exp u - (1 + u)
      linarith [Real.add_one_le_exp u])
    intro u hu
    have h0 : φ 0 = 0 := by simp [φ]
    have := hmono hu
    dsimp only [φ] at h0 this
    linarith
  have h1m2_pos : 0 < 1 - 2 * lam := by linarith
  have hbound2 : (3 / 2 : ℝ) * lam ^ 2 * (1 - 2 * lam)⁻¹ ≤ (5 / 2 : ℝ) * lam ^ 2 + 2 * lam ^ 3 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h1m2_pos]
    have hpoly : 6 * lam + 8 * lam ^ 2 ≤ 2 := by nlinarith
    nlinarith [sq_nonneg lam]
  have hbound3 : 1 + lam + (3 / 2 : ℝ) * lam ^ 2 * (1 - 2 * lam)⁻¹ ≤
      Real.exp (lam + 2 * lam ^ 2) := by
    have hq := hquad_exp (lam + 2 * lam ^ 2) (by positivity)
    have hpow4 : 0 ≤ lam ^ 4 := by positivity
    linarith
  have hrew : radExpect (fun ξ => Real.exp (lam * ((radDot v ξ) ^ 2 - 1))) =
      Real.exp (-lam) * radExpect (fun ξ => Real.exp (lam * (radDot v ξ) ^ 2)) := by
    rw [← radExpect_const_mul]
    congr 1; funext ξ; rw [← Real.exp_add]; congr 1; ring
  rw [hrew]
  calc
    Real.exp (-lam) * radExpect (fun ξ => Real.exp (lam * (radDot v ξ) ^ 2))
        ≤ Real.exp (-lam) * Real.exp (lam + 2 * lam ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound1.trans hbound3) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (2 * lam ^ 2) := by rw [← Real.exp_add]; congr 1; ring

/-- **Rademacher JL single-vector Chernoff concentration (THEORY.md §4.4)**:
For `k > 0`, unit vector `‖v‖₂² = 1`, and `0 < ζ ≤ 1`:
`Pr[ |(1 / k) ∑_j ⟨v, ξ_j⟩² - 1| > ζ ] ≤ 2 * exp(-k ζ² / 8)`. -/
theorem rademacher_jl_single {k d : ℕ} (hk : 0 < k) {v : Fin d → ℝ}
    (hv : ∑ i : Fin d, (v i) ^ 2 = 1) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    radMatProb (k := k) (d := d)
      (fun G => ζ < |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2) - 1|) ≤
      2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set lam : ℝ := ζ / 4
  have hlam0 : 0 ≤ lam := by simp only [lam]; linarith
  have hlam4 : lam ≤ 1 / 4 := by simp only [lam]; linarith
  -- Upper tail: (1/k) ∑ S_j^2 - 1 > ζ
  have hupper : radMatProb (k := k) (d := d)
      (fun G => ζ < (1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2) - 1) ≤
      Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := by
    let F : (Fin k → Fin d → Bool) → ℝ := fun G =>
      ∏ j : Fin k, Real.exp (lam * ((radDot v (G j)) ^ 2 - 1))
    have hF_nn : ∀ G, 0 ≤ F G := fun G =>
      Finset.prod_nonneg (fun j _ => le_of_lt (Real.exp_pos _))
    have hmark := radMat_markov hF_nn (Real.exp_pos ((k : ℝ) * lam * ζ))
      (fun G => ζ < (1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2) - 1) (by
        intro G hG
        have hsum_gt : (k : ℝ) * ζ < ∑ j : Fin k, ((radDot v (G j)) ^ 2 - 1) := by
          have h1 : ∑ j : Fin k, ((radDot v (G j)) ^ 2 - 1) =
              (∑ j : Fin k, (radDot v (G j)) ^ 2) - (k : ℝ) := by
            simp [Finset.sum_sub_distrib]
          rw [h1]
          have hmul := (lt_div_iff₀' hk_pos).mp (by
            simpa [div_eq_inv_mul] using (show ζ + 1 < (1 / (k : ℝ)) * ∑ j : Fin k, (radDot v (G j)) ^ 2 by linarith))
          linarith
        have hprod_eq : F G = Real.exp (lam * ∑ j : Fin k, ((radDot v (G j)) ^ 2 - 1)) := by
          simp only [F, ← Real.exp_sum, Finset.mul_sum]
        rw [hprod_eq]
        apply Real.exp_le_exp.mpr
        have : (k : ℝ) * lam * ζ = lam * ((k : ℝ) * ζ) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (le_of_lt hsum_gt) hlam0)
    have hexp_prod : radMatExpect F ≤ Real.exp ((k : ℝ) * (2 * lam ^ 2)) := by
      simp only [F]
      rw [radMatExpect_prod (fun ξ => Real.exp (lam * ((radDot v ξ) ^ 2 - 1)))]
      calc
        (radExpect (fun ξ => Real.exp (lam * ((radDot v ξ) ^ 2 - 1)))) ^ k
            ≤ (Real.exp (2 * lam ^ 2)) ^ k :=
              pow_le_pow_left₀ (radExpect_nonneg (fun _ => le_of_lt (Real.exp_pos _)))
                (rademacher_sq_mgf_pos_le hv hlam0 hlam4) k
        _ = Real.exp ((k : ℝ) * (2 * lam ^ 2)) := (Real.exp_nat_mul _ k).symm
    calc
      radMatProb (k := k) (d := d)
          (fun G => ζ < (1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2) - 1)
          ≤ radMatExpect F / Real.exp ((k : ℝ) * lam * ζ) := hmark
      _ ≤ Real.exp ((k : ℝ) * (2 * lam ^ 2)) / Real.exp ((k : ℝ) * lam * ζ) :=
            div_le_div_of_nonneg_right hexp_prod (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := by
            rw [← Real.exp_sub]
            congr 1; simp only [lam]; ring
  -- Lower tail: 1 - (1/k) ∑ S_j^2 > ζ
  have hlower : radMatProb (k := k) (d := d)
      (fun G => ζ < 1 - (1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2)) ≤
      Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := by
    let F : (Fin k → Fin d → Bool) → ℝ := fun G =>
      ∏ j : Fin k, Real.exp (-lam * ((radDot v (G j)) ^ 2 - 1))
    have hF_nn : ∀ G, 0 ≤ F G := fun G =>
      Finset.prod_nonneg (fun j _ => le_of_lt (Real.exp_pos _))
    have hmark := radMat_markov hF_nn (Real.exp_pos ((k : ℝ) * lam * ζ))
      (fun G => ζ < 1 - (1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2)) (by
        intro G hG
        have hsum_gt : (k : ℝ) * ζ < -(∑ j : Fin k, ((radDot v (G j)) ^ 2 - 1)) := by
          have h1 : ∑ j : Fin k, ((radDot v (G j)) ^ 2 - 1) =
              (∑ j : Fin k, (radDot v (G j)) ^ 2) - (k : ℝ) := by
            simp [Finset.sum_sub_distrib]
          rw [h1]
          have hmul := (div_lt_iff₀' hk_pos).mp (by
            simpa [div_eq_inv_mul] using (show (1 / (k : ℝ)) * ∑ j : Fin k, (radDot v (G j)) ^ 2 < 1 - ζ by linarith))
          linarith
        have hprod_eq : F G = Real.exp (lam * (-(∑ j : Fin k, ((radDot v (G j)) ^ 2 - 1)))) := by
          simp only [F, ← Real.exp_sum, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, mul_neg]
        rw [hprod_eq]
        apply Real.exp_le_exp.mpr
        have : (k : ℝ) * lam * ζ = lam * ((k : ℝ) * ζ) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (le_of_lt hsum_gt) hlam0)
    have hexp_prod : radMatExpect F ≤ Real.exp ((k : ℝ) * (2 * lam ^ 2)) := by
      simp only [F]
      rw [radMatExpect_prod (fun ξ => Real.exp (-lam * ((radDot v ξ) ^ 2 - 1)))]
      calc
        (radExpect (fun ξ => Real.exp (-lam * ((radDot v ξ) ^ 2 - 1)))) ^ k
            ≤ (Real.exp (2 * lam ^ 2)) ^ k :=
              pow_le_pow_left₀ (radExpect_nonneg (fun _ => le_of_lt (Real.exp_pos _)))
                (rademacher_sq_mgf_neg_le hv hlam0) k
        _ = Real.exp ((k : ℝ) * (2 * lam ^ 2)) := (Real.exp_nat_mul _ k).symm
    calc
      radMatProb (k := k) (d := d)
          (fun G => ζ < 1 - (1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2))
          ≤ radMatExpect F / Real.exp ((k : ℝ) * lam * ζ) := hmark
      _ ≤ Real.exp ((k : ℝ) * (2 * lam ^ 2)) / Real.exp ((k : ℝ) * lam * ζ) :=
            div_le_div_of_nonneg_right hexp_prod (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := by
            rw [← Real.exp_sub]
            congr 1; simp only [lam]; ring
  -- Union bound over upper and lower tails.
  unfold radMatProb at hupper hlower ⊢
  have hsub : Finset.univ.filter
        (fun G : Fin k → Fin d → Bool =>
          ζ < |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2) - 1|) ⊆
      Finset.univ.filter
        (fun G : Fin k → Fin d → Bool =>
          ζ < (1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2) - 1) ∪
      Finset.univ.filter
        (fun G : Fin k → Fin d → Bool =>
          ζ < 1 - (1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2)) := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hG ⊢
    rcases lt_abs.mp hG with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have hcard : ((Finset.univ.filter
      (fun G : Fin k → Fin d → Bool =>
        ζ < |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2) - 1|)).card : ℝ) ≤
      ((Finset.univ.filter
        (fun G : Fin k → Fin d → Bool =>
          ζ < (1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2) - 1)).card : ℝ) +
      ((Finset.univ.filter
        (fun G : Fin k → Fin d → Bool =>
          ζ < 1 - (1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdiv := div_le_div_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ d) ^ k)
  rw [add_div] at hdiv
  linarith

/-- Scaled single-vector Rademacher JL concentration (including `u = 0`):
`Pr[ |(1/k) ∑_j ⟨u, ξ_j⟩² - ‖u‖₂²| > ζ ‖u‖₂² ] ≤ 2 * exp(-k ζ² / 8)`. -/
theorem rademacher_jl_single_vec {k d : ℕ} (hk : 0 < k) (u : Fin d → ℝ)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    radMatProb (k := k) (d := d)
      (fun G => ζ * (∑ i : Fin d, (u i) ^ 2) <
        |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot u (G j)) ^ 2) - (∑ i : Fin d, (u i) ^ 2)|) ≤
      2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := by
  set normU : ℝ := ∑ i : Fin d, (u i) ^ 2
  have hnn : 0 ≤ normU := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases h0 : normU = 0
  · have hu0 : ∀ i : Fin d, u i = 0 := fun i => by
      have hle : (u i) ^ 2 ≤ normU :=
        Finset.single_le_sum (fun r _ => sq_nonneg (u r)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (h0 ▸ hle) (sq_nonneg _))
    have hemp : Finset.univ.filter
        (fun G : Fin k → Fin d → Bool =>
          ζ * normU < |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot u (G j)) ^ 2) - normU|) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro G hG
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, mul_zero, sub_zero] at hG
      have hdot0 : ∀ j, radDot u (G j) = 0 := fun j => by
        simp [radDot, hu0]
      simp [hdot0] at hG
    unfold radMatProb
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hpos : 0 < normU := lt_of_le_of_ne hnn (Ne.symm h0)
    set s : ℝ := Real.sqrt normU
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = normU := Real.sq_sqrt hnn
    let v : Fin d → ℝ := fun i => u i / s
    have hv : ∑ i : Fin d, (v i) ^ 2 = 1 := by
      simp only [v, div_pow, ← Finset.sum_div, hs_sq]
      exact div_self (ne_of_gt hpos)
    have hdot : ∀ ξ : Fin d → Bool, (radDot u ξ) ^ 2 = normU * (radDot v ξ) ^ 2 := by
      intro ξ
      have hlin : radDot u ξ = s * radDot v ξ := by
        simp only [radDot, v, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [ne_of_gt hs_pos]
      rw [hlin, mul_pow, hs_sq]
    have hfilt_eq : Finset.univ.filter
        (fun G : Fin k → Fin d → Bool =>
          ζ * normU < |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot u (G j)) ^ 2) - normU|) =
        Finset.univ.filter
        (fun G : Fin k → Fin d → Bool =>
          ζ < |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2) - 1|) := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp_rw [hdot, ← Finset.mul_sum]
      have hfac : |(1 / (k : ℝ)) * (normU * ∑ j : Fin k, (radDot v (G j)) ^ 2) - normU| =
          |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot v (G j)) ^ 2) - 1| * normU := by
        conv_rhs => rw [← abs_of_pos hpos]
        rw [← abs_mul]
        congr 1; ring
      rw [hfac, mul_lt_mul_iff_left₀ hpos]
    unfold radMatProb
    rw [hfilt_eq]
    exact rademacher_jl_single hk hv hζ0 hζ1

/-- **Rademacher JL Union Bound Over All `n²` Pairs `x_a ± x_b` (THEORY.md §4.4)**:
For any `n` vectors `x : Fin n → Fin d → ℝ`, `k > 0`, and `0 < ζ ≤ 1`, the failure
probability that some pair `(a, b)` violates
`|(1/k) ∑_j ⟨x_a, ξ_j⟩ ⟨x_b, ξ_j⟩ - ⟨x_a, x_b⟩| ≤ (ζ / 2) (‖x_a‖₂² + ‖x_b‖₂²)`
is at most `4 n² exp(-k ζ² / 8)`. -/
theorem rademacher_jl_all_pairs {n k d : ℕ} (hk : 0 < k) (x : Fin n → Fin d → ℝ)
    {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    radMatProb (k := k) (d := d)
      (fun G => ∃ a b : Fin n,
        (ζ / 2) * ((∑ i : Fin d, (x a i) ^ 2) + (∑ i : Fin d, (x b i) ^ 2)) <
          |(1 / (k : ℝ)) * (∑ j : Fin k, radDot (x a) (G j) * radDot (x b) (G j)) -
            (∑ i : Fin d, x a i * x b i)|) ≤
      4 * (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := by
  let badAdd (a b : Fin n) : Finset (Fin k → Fin d → Bool) :=
    Finset.univ.filter (fun G =>
      let u := fun i => x a i + x b i
      ζ * (∑ i : Fin d, (u i) ^ 2) <
        |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot u (G j)) ^ 2) - (∑ i : Fin d, (u i) ^ 2)|)
  let badSub (a b : Fin n) : Finset (Fin k → Fin d → Bool) :=
    Finset.univ.filter (fun G =>
      let u := fun i => x a i - x b i
      ζ * (∑ i : Fin d, (u i) ^ 2) <
        |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot u (G j)) ^ 2) - (∑ i : Fin d, (u i) ^ 2)|)
  let badAll : Finset (Fin k → Fin d → Bool) :=
    (Finset.univ : Finset (Fin n × Fin n)).biUnion (fun p => badAdd p.1 p.2 ∪ badSub p.1 p.2)
  have hsub : Finset.univ.filter
      (fun G : Fin k → Fin d → Bool => ∃ a b : Fin n,
        (ζ / 2) * ((∑ i : Fin d, (x a i) ^ 2) + (∑ i : Fin d, (x b i) ^ 2)) <
          |(1 / (k : ℝ)) * (∑ j : Fin k, radDot (x a) (G j) * radDot (x b) (G j)) -
            (∑ i : Fin d, x a i * x b i)|) ⊆ badAll := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    obtain ⟨a, b, hab⟩ := hG
    by_contra hnot
    simp only [badAll, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
      badAdd, badSub, Finset.mem_filter, not_exists, not_or, not_lt] at hnot
    have ⟨hadd, hsub'⟩ := hnot (a, b)
    dsimp only at hadd hsub'
    -- Polarization + parallelogram law
    have hdot_add : ∀ ξ, radDot (fun i => x a i + x b i) ξ = radDot (x a) ξ + radDot (x b) ξ := by
      intro ξ; simp [radDot, add_mul, Finset.sum_add_distrib]
    have hdot_sub : ∀ ξ, radDot (fun i => x a i - x b i) ξ = radDot (x a) ξ - radDot (x b) ξ := by
      intro ξ; simp [radDot, sub_mul, Finset.sum_sub_distrib]
    have hpol : (1 / (k : ℝ)) * (∑ j : Fin k, radDot (x a) (G j) * radDot (x b) (G j)) -
        (∑ i : Fin d, x a i * x b i) =
        (1 / 4 : ℝ) *
          (((1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x a i + x b i) (G j)) ^ 2) -
              (∑ i : Fin d, (x a i + x b i) ^ 2)) -
           ((1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x a i - x b i) (G j)) ^ 2) -
              (∑ i : Fin d, (x a i - x b i) ^ 2))) := by
      simp_rw [hdot_add, hdot_sub]
      have h1 : ∑ j : Fin k, (radDot (x a) (G j) + radDot (x b) (G j)) ^ 2 -
          ∑ j : Fin k, (radDot (x a) (G j) - radDot (x b) (G j)) ^ 2 =
          4 * ∑ j : Fin k, radDot (x a) (G j) * radDot (x b) (G j) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have h2 : ∑ i : Fin d, (x a i + x b i) ^ 2 - ∑ i : Fin d, (x a i - x b i) ^ 2 =
          4 * ∑ i : Fin d, x a i * x b i := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      have h3 : (1 / (k : ℝ)) * (∑ j : Fin k, (radDot (x a) (G j) + radDot (x b) (G j)) ^ 2) -
          (1 / (k : ℝ)) * (∑ j : Fin k, (radDot (x a) (G j) - radDot (x b) (G j)) ^ 2) =
          (1 / (k : ℝ)) * (4 * ∑ j : Fin k, radDot (x a) (G j) * radDot (x b) (G j)) := by
        rw [← mul_sub, h1]
      linarith [h2, h3]
    have hpara : (∑ i : Fin d, (x a i + x b i) ^ 2) + (∑ i : Fin d, (x a i - x b i) ^ 2) =
        2 * ((∑ i : Fin d, (x a i) ^ 2) + (∑ i : Fin d, (x b i) ^ 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have habs : |(1 / (k : ℝ)) * (∑ j : Fin k, radDot (x a) (G j) * radDot (x b) (G j)) -
        (∑ i : Fin d, x a i * x b i)| ≤
        (1 / 4 : ℝ) * (|(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x a i + x b i) (G j)) ^ 2) -
            (∑ i : Fin d, (x a i + x b i) ^ 2)| +
          |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x a i - x b i) (G j)) ^ 2) -
            (∑ i : Fin d, (x a i - x b i) ^ 2)|) := by
      rw [hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
    have hcomb : (1 / 4 : ℝ) *
        (|(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x a i + x b i) (G j)) ^ 2) -
            (∑ i : Fin d, (x a i + x b i) ^ 2)| +
          |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x a i - x b i) (G j)) ^ 2) -
            (∑ i : Fin d, (x a i - x b i) ^ 2)|) ≤
        (ζ / 2) * ((∑ i : Fin d, (x a i) ^ 2) + (∑ i : Fin d, (x b i) ^ 2)) := by
      have h1 : (1 / 4 : ℝ) * (ζ * (∑ i : Fin d, (x a i + x b i) ^ 2) +
          ζ * (∑ i : Fin d, (x a i - x b i) ^ 2)) =
          (ζ / 2) * ((∑ i : Fin d, (x a i) ^ 2) + (∑ i : Fin d, (x b i) ^ 2)) := by
        rw [← mul_add, hpara]; ring
      linarith
    linarith
  have hcard : ((Finset.univ.filter
      (fun G : Fin k → Fin d → Bool => ∃ a b : Fin n,
        (ζ / 2) * ((∑ i : Fin d, (x a i) ^ 2) + (∑ i : Fin d, (x b i) ^ 2)) <
          |(1 / (k : ℝ)) * (∑ j : Fin k, radDot (x a) (G j) * radDot (x b) (G j)) -
            (∑ i : Fin d, x a i * x b i)|)).card : ℝ) ≤
      ∑ p : Fin n × Fin n, ((badAdd p.1 p.2).card : ℝ) + ∑ p : Fin n × Fin n, ((badSub p.1 p.2).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
    have h2 : ∑ p : Fin n × Fin n, (badAdd p.1 p.2 ∪ badSub p.1 p.2).card ≤
        ∑ p : Fin n × Fin n, ((badAdd p.1 p.2).card + (badSub p.1 p.2).card) :=
      Finset.sum_le_sum (fun p _ => Finset.card_union_le _ _)
    have h3 : (∑ p : Fin n × Fin n, ((badAdd p.1 p.2).card + (badSub p.1 p.2).card) : ℕ) =
        (∑ p : Fin n × Fin n, (badAdd p.1 p.2).card) + (∑ p : Fin n × Fin n, (badSub p.1 p.2).card) :=
      Finset.sum_add_distrib
    have hnat : (Finset.univ.filter
      (fun G : Fin k → Fin d → Bool => ∃ a b : Fin n,
        (ζ / 2) * ((∑ i : Fin d, (x a i) ^ 2) + (∑ i : Fin d, (x b i) ^ 2)) <
          |(1 / (k : ℝ)) * (∑ j : Fin k, radDot (x a) (G j) * radDot (x b) (G j)) -
            (∑ i : Fin d, x a i * x b i)|)).card ≤
        (∑ p : Fin n × Fin n, (badAdd p.1 p.2).card) + (∑ p : Fin n × Fin n, (badSub p.1 p.2).card) :=
      h1.trans (h2.trans_eq h3)
    exact_mod_cast hnat
  unfold radMatProb
  have hden_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ d) ^ k := by positivity
  calc
    ((Finset.univ.filter _).card : ℝ) / ((2 : ℝ) ^ d) ^ k
        ≤ ((∑ p : Fin n × Fin n, ((badAdd p.1 p.2).card : ℝ)) +
            (∑ p : Fin n × Fin n, ((badSub p.1 p.2).card : ℝ))) / ((2 : ℝ) ^ d) ^ k :=
          div_le_div_of_nonneg_right hcard hden_nn
    _ = (∑ p : Fin n × Fin n, ((badAdd p.1 p.2).card : ℝ) / ((2 : ℝ) ^ d) ^ k) +
        (∑ p : Fin n × Fin n, ((badSub p.1 p.2).card : ℝ) / ((2 : ℝ) ^ d) ^ k) := by
          rw [add_div, Finset.sum_div, Finset.sum_div]
    _ ≤ (∑ _p : Fin n × Fin n, 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8)) +
        (∑ _p : Fin n × Fin n, 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8)) := by
          apply add_le_add
          · exact Finset.sum_le_sum (fun p _ => rademacher_jl_single_vec hk (fun i => x p.1 i + x p.2 i) hζ0 hζ1)
          · exact Finset.sum_le_sum (fun p _ => rademacher_jl_single_vec hk (fun i => x p.1 i - x p.2 i) hζ0 hζ1)
    _ = 4 * (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Paley–Zygmund Anti-Concentration (`rademacher_paley_zygmund`)**:
For any unit vector `‖v‖₂² = 1`, `Pr[⟨v, ξ⟩² ≥ 1/2] ≥ 1 / 12`. -/
theorem rademacher_paley_zygmund {d : ℕ} {v : Fin d → ℝ}
    (hv : ∑ i : Fin d, (v i) ^ 2 = 1) :
    (1 / 12 : ℝ) ≤ radProb (fun ξ => 1 / 2 ≤ (radDot v ξ) ^ 2) := by
  let A : Finset (Fin d → Bool) := Finset.univ.filter (fun ξ => 1 / 2 ≤ (radDot v ξ) ^ 2)
  set p : ℝ := radProb (fun ξ => 1 / 2 ≤ (radDot v ξ) ^ 2)
  have hsplit : radExpect (fun ξ => (radDot v ξ) ^ 2) =
      radExpect (fun ξ => if 1 / 2 ≤ (radDot v ξ) ^ 2 then (radDot v ξ) ^ 2 else 0) +
      radExpect (fun ξ => if 1 / 2 ≤ (radDot v ξ) ^ 2 then 0 else (radDot v ξ) ^ 2) := by
    rw [← radExpect_add]
    congr 1; funext ξ; split_ifs <;> ring
  have hsmall :
      radExpect (fun ξ => if 1 / 2 ≤ (radDot v ξ) ^ 2 then 0 else (radDot v ξ) ^ 2) ≤ 1 / 2 := by
    calc
      radExpect (fun ξ => if 1 / 2 ≤ (radDot v ξ) ^ 2 then 0 else (radDot v ξ) ^ 2)
          ≤ radExpect (fun _ => (1 / 2 : ℝ)) := by
            apply radExpect_le
            intro ξ
            split_ifs with h
            · norm_num
            · linarith
      _ = 1 / 2 := radExpect_const _
  have hbig_ge : 1 / 2 ≤
      radExpect (fun ξ => if 1 / 2 ≤ (radDot v ξ) ^ 2 then (radDot v ξ) ^ 2 else 0) := by
    rw [rademacher_second_moment v, hv] at hsplit
    linarith
  -- Cauchy–Schwarz on the indicator * S^2
  have hcs_expect :
      (radExpect (fun ξ => if 1 / 2 ≤ (radDot v ξ) ^ 2 then (radDot v ξ) ^ 2 else 0)) ^ 2 ≤
        radExpect (fun ξ => (radDot v ξ) ^ 4) * p := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d → Bool))
      (fun ξ => (radDot v ξ) ^ 2) (fun ξ => if 1 / 2 ≤ (radDot v ξ) ^ 2 then (1 : ℝ) else 0)
    have hl : ∑ ξ : Fin d → Bool,
        (radDot v ξ) ^ 2 * (if 1 / 2 ≤ (radDot v ξ) ^ 2 then (1 : ℝ) else 0) =
        ∑ ξ : Fin d → Bool, if 1 / 2 ≤ (radDot v ξ) ^ 2 then (radDot v ξ) ^ 2 else 0 := by
      apply Finset.sum_congr rfl; intro ξ _; split_ifs <;> ring
    have hr1 : ∑ ξ : Fin d → Bool, ((radDot v ξ) ^ 2) ^ 2 = ∑ ξ : Fin d → Bool, (radDot v ξ) ^ 4 :=
      Finset.sum_congr rfl (fun ξ _ => by ring)
    have hr2 : ∑ ξ : Fin d → Bool, (if 1 / 2 ≤ (radDot v ξ) ^ 2 then (1 : ℝ) else 0) ^ 2 =
        (A.card : ℝ) := by
      have : ∀ ξ, (if 1 / 2 ≤ (radDot v ξ) ^ 2 then (1 : ℝ) else 0) ^ 2 =
          if 1 / 2 ≤ (radDot v ξ) ^ 2 then (1 : ℝ) else 0 := by
        intro ξ; split_ifs <;> norm_num
      simp_rw [this]
      simp [A]
    rw [hl, hr1, hr2] at hcs
    unfold radExpect
    simp only [p, radProb]
    rw [div_pow, ← mul_div_mul_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
  have h4 := rademacher_fourth_moment_le v
  rw [hv, one_pow, mul_one] at h4
  have hp_nn : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hsq_ge : (1 / 4 : ℝ) ≤ 3 * p := by
    have h1 : (1 / 4 : ℝ) ≤
        (radExpect (fun ξ => if 1 / 2 ≤ (radDot v ξ) ^ 2 then (radDot v ξ) ^ 2 else 0)) ^ 2 := by
      nlinarith
    have h2 : radExpect (fun ξ => (radDot v ξ) ^ 4) * p ≤ 3 * p :=
      mul_le_mul_of_nonneg_right h4 hp_nn
    linarith
  linarith

/-- **Chernoff Anti-Concentration for Top Eigenvector (`rademacher_anticoncentration`)**:
For `k` independent Rademacher columns `G : Fin k → Fin d → Bool` and any unit vector
`‖v‖₂² = 1`: `Pr[ ∑_j ⟨v, ξ_j⟩² < k / 48 ] ≤ exp(-k / 100)`. -/
theorem rademacher_anticoncentration {k d : ℕ} {v : Fin d → ℝ}
    (hv : ∑ i : Fin d, (v i) ^ 2 = 1) :
    radMatProb (k := k) (d := d)
      (fun G => (∑ j : Fin k, (radDot v (G j)) ^ 2) < (k : ℝ) / 48) ≤
      Real.exp (-(k : ℝ) / 100) := by
  let I : (Fin d → Bool) → ℝ := fun ξ => if 1 / 2 ≤ (radDot v ξ) ^ 2 then 1 else 0
  let t : ℝ := Real.log 2
  have ht_pos : 0 < t := Real.log_pos (by norm_num)
  have hexp_neg_t : Real.exp (-t) = 1 / 2 := by
    simp only [t, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hmgf_one : radExpect (fun ξ => Real.exp (-t * I ξ)) ≤ Real.exp (-(1 / 24 : ℝ)) := by
    set p : ℝ := radProb (fun ξ => 1 / 2 ≤ (radDot v ξ) ^ 2)
    have hp_ge : 1 / 12 ≤ p := rademacher_paley_zygmund hv
    have heval : radExpect (fun ξ => Real.exp (-t * I ξ)) = 1 - p / 2 := by
      have hpt : ∀ ξ, Real.exp (-t * I ξ) = 1 - (1 / 2 : ℝ) * I ξ := by
        intro ξ
        simp only [I]
        split_ifs with h
        · rw [mul_one, hexp_neg_t]; ring
        · rw [mul_zero, Real.exp_zero]; ring
      simp_rw [hpt]
      have hsub : radExpect (fun ξ => 1 - (1 / 2 : ℝ) * I ξ) =
          radExpect (d := d) (fun _ => (1 : ℝ)) + radExpect (fun ξ => (-(1 / 2 : ℝ)) * I ξ) := by
        rw [← radExpect_add]; congr 1; funext ξ; ring
      rw [hsub, radExpect_const, radExpect_const_mul]
      have hI : radExpect I = p := (radProb_eq_expect _).symm
      rw [hI]; ring
    rw [heval]
    have h1 := Real.add_one_le_exp (-p / 2)
    have h2 : Real.exp (-p / 2) ≤ Real.exp (-(1 / 24 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  let F : (Fin k → Fin d → Bool) → ℝ := fun G => ∏ j : Fin k, Real.exp (-t * I (G j))
  have hF_nn : ∀ G, 0 ≤ F G := fun G =>
    Finset.prod_nonneg (fun j _ => le_of_lt (Real.exp_pos _))
  have hmark := radMat_markov hF_nn (Real.exp_pos (-t * ((k : ℝ) / 24)))
    (fun G => (∑ j : Fin k, (radDot v (G j)) ^ 2) < (k : ℝ) / 48) (by
      intro G hG
      have hI_le : (1 / 2 : ℝ) * ∑ j : Fin k, I (G j) ≤ ∑ j : Fin k, (radDot v (G j)) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        simp only [I]
        split_ifs with h
        · linarith
        · rw [mul_zero]; exact sq_nonneg _
      have hsumI : ∑ j : Fin k, I (G j) < (k : ℝ) / 24 := by linarith
      have hprod : F G = Real.exp (-t * ∑ j : Fin k, I (G j)) := by
        simp only [F, ← Real.exp_sum, Finset.mul_sum]
      rw [hprod]
      apply Real.exp_le_exp.mpr
      nlinarith)
  have hexp_prod : radMatExpect F ≤ Real.exp (-(k : ℝ) / 24) := by
    simp only [F]
    rw [radMatExpect_prod (fun ξ => Real.exp (-t * I ξ))]
    calc
      (radExpect (fun ξ => Real.exp (-t * I ξ))) ^ k
          ≤ (Real.exp (-(1 / 24 : ℝ))) ^ k :=
            pow_le_pow_left₀ (radExpect_nonneg (fun _ => le_of_lt (Real.exp_pos _))) hmgf_one k
      _ = Real.exp ((k : ℝ) * (-(1 / 24 : ℝ))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-(k : ℝ) / 24) := by ring_nf
  have hlog2 : t < 76 / 100 := lt_trans Real.log_two_lt_d9 (by norm_num)
  calc
    radMatProb (k := k) (d := d)
        (fun G => (∑ j : Fin k, (radDot v (G j)) ^ 2) < (k : ℝ) / 48)
        ≤ radMatExpect F / Real.exp (-t * ((k : ℝ) / 24)) := hmark
    _ ≤ Real.exp (-(k : ℝ) / 24) / Real.exp (-t * ((k : ℝ) / 24)) :=
          div_le_div_of_nonneg_right hexp_prod (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(k : ℝ) * (1 - t) / 24) := by
          rw [← Real.exp_sub]; congr 1; ring
    _ ≤ Real.exp (-(k : ℝ) / 100) := by
          apply Real.exp_le_exp.mpr
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith

/-! ## Part 3: Taylor Approximation Error & Matrix-Exponential Sketch Stability -/

/-- Degree-`d` Taylor polynomial approximation `∑_{m=0}^d (1/m!) X^m` to `exp X`. -/
noncomputable def taylorExp {n : ℕ} (d : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ m ∈ Finset.range (d + 1), ((Nat.factorial m : ℝ)⁻¹) • X ^ m

/-- Scalar Taylor remainder bound on `[0, 1]`:
`0 ≤ exp x - ∑_{m=0}^d x^m / m! ≤ 2 / (d + 1)!`. -/
theorem real_exp_sub_taylor_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    0 ≤ Real.exp x - ∑ m ∈ Finset.range (d + 1), ((Nat.factorial m : ℝ)⁻¹) * x ^ m ∧
      Real.exp x - ∑ m ∈ Finset.range (d + 1), ((Nat.factorial m : ℝ)⁻¹) * x ^ m ≤
        2 / (Nat.factorial (d + 1) : ℝ) := by
  have hs : HasSum (fun m : ℕ => ((Nat.factorial m : ℝ)⁻¹) * x ^ m) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have htail : HasSum (fun j : ℕ => ((Nat.factorial (j + (d + 1)) : ℝ)⁻¹) * x ^ (j + (d + 1)))
      (Real.exp x - ∑ m ∈ Finset.range (d + 1), ((Nat.factorial m : ℝ)⁻¹) * x ^ m) :=
    (hasSum_nat_add_iff' (d + 1)).mpr hs
  have hfact_ge : ∀ j : ℕ, Nat.factorial (d + 1) * 2 ^ j ≤ Nat.factorial (j + (d + 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, show j + 1 + (d + 1) = (j + (d + 1)) + 1 by omega,
        Nat.factorial_succ]
      calc
        Nat.factorial (d + 1) * 2 ^ j * 2 ≤ Nat.factorial (j + (d + 1)) * 2 := Nat.mul_le_mul_right 2 ih
        _ = 2 * Nat.factorial (j + (d + 1)) := mul_comm _ _
        _ ≤ (j + (d + 1) + 1) * Nat.factorial (j + (d + 1)) := Nat.mul_le_mul_right _ (by omega)
  constructor
  · have hnn : ∀ j : ℕ, (0 : ℝ) ≤ ((Nat.factorial (j + (d + 1)) : ℝ)⁻¹) * x ^ (j + (d + 1)) := fun j => by
      positivity
    exact hasSum_le hnn hasSum_zero htail
  · have hgeom : HasSum (fun j : ℕ => ((Nat.factorial (d + 1) : ℝ)⁻¹) * (1 / 2 : ℝ) ^ j)
        (((Nat.factorial (d + 1) : ℝ)⁻¹) * (1 - 1 / 2 : ℝ)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ∀ j : ℕ,
        ((Nat.factorial (j + (d + 1)) : ℝ)⁻¹) * x ^ (j + (d + 1)) ≤
          ((Nat.factorial (d + 1) : ℝ)⁻¹) * (1 / 2 : ℝ) ^ j := by
      intro j
      have hxpow : x ^ (j + (d + 1)) ≤ 1 := pow_le_one₀ hx0 hx1
      have hinv : ((Nat.factorial (j + (d + 1)) : ℝ)⁻¹) ≤ ((Nat.factorial (d + 1) : ℝ) * (2 : ℝ) ^ j)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact_mod_cast hfact_ge j
      calc
        ((Nat.factorial (j + (d + 1)) : ℝ)⁻¹) * x ^ (j + (d + 1))
            ≤ ((Nat.factorial (j + (d + 1)) : ℝ)⁻¹) * 1 :=
              mul_le_mul_of_nonneg_left hxpow (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = ((Nat.factorial (j + (d + 1)) : ℝ)⁻¹) := mul_one _
        _ ≤ ((Nat.factorial (d + 1) : ℝ) * (2 : ℝ) ^ j)⁻¹ := hinv
        _ = ((Nat.factorial (d + 1) : ℝ)⁻¹) * (1 / 2 : ℝ) ^ j := by
              rw [mul_inv, one_div, inv_pow]
    have hsum_le := hasSum_le hle htail hgeom
    refine hsum_le.trans_eq ?_
    ring

/-- Spectral Frobenius operator bound: if `A` is symmetric with `|λ_i(A)| ≤ L` (`L ≥ 0`),
then `frobNorm (A * Y) ≤ L * frobNorm Y` for every `Y : Matrix (Fin n) (Fin k) ℝ`. -/
theorem frobNorm_mul_le_of_eig_le {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {L : ℝ} (hL : 0 ≤ L) (heig : ∀ i : Fin n, |hA.eigenvalues i| ≤ L)
    (Y : Matrix (Fin n) (Fin k) ℝ) :
    frobNorm (A * Y) ≤ L * frobNorm Y := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  let Ytilde : Matrix (Fin n) (Fin k) ℝ := star U * Y
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hU_frob : ∀ Z : Matrix (Fin n) (Fin k) ℝ, frobSq (U * Z) = frobSq Z := by
    intro Z
    rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose, Matrix.transpose_mul]
    have hUt : Uᵀ = star U := rfl
    rw [hUt]
    calc
      (U * Z * (Zᵀ * star U)).trace = (U * (Z * Zᵀ * star U)).trace := by
        simp only [Matrix.mul_assoc]
      _ = (Z * Zᵀ * star U * U).trace := Matrix.trace_mul_comm _ _
      _ = (Z * Zᵀ).trace := by
            rw [Matrix.mul_assoc (Z * Zᵀ), hUsU, Matrix.mul_one]
  have hUs_frob : frobSq Ytilde = frobSq Y := by
    rw [← hU_frob Ytilde]
    simp only [Ytilde, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hsq : frobSq (A * Y) ≤ L ^ 2 * frobSq Y := by
    have hAY : A * Y = U * (Matrix.diagonal hA.eigenvalues * Ytilde) := by
      conv_lhs => rw [hspec]
      simp only [Ytilde, Matrix.mul_assoc]
    rw [hAY, hU_frob, ← hUs_frob]
    unfold frobSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hent : (Matrix.diagonal hA.eigenvalues * Ytilde) i j = hA.eigenvalues i * Ytilde i j := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hent, mul_pow]
    have hsq_e : (hA.eigenvalues i) ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (hA.eigenvalues i)]) (heig i)
    exact mul_le_mul_of_nonneg_right hsq_e (sq_nonneg _)
  calc
    frobNorm (A * Y) = Real.sqrt (frobSq (A * Y)) := rfl
    _ ≤ Real.sqrt (L ^ 2 * frobSq Y) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (L ^ 2) * Real.sqrt (frobSq Y) := Real.sqrt_mul (sq_nonneg L) _
    _ = L * frobNorm Y := by rw [Real.sqrt_sq hL]; rfl

/-- **Taylor Degree-`d` Matrix-Exponential Error (THEORY.md §4.4)**:
If `0 ⪯ C ⪯ R • 1` (`R ≥ 0`) and `0 < b`, `R ≤ b`, then for `X = (1 / b) • C` and any
`Y : Matrix (Fin n) (Fin k) ℝ`:
`frobNorm ((exp X - taylorExp d X) * Y) ≤ (2 / (d + 1)!) * frobNorm Y`. -/
theorem taylorExp_error_frobNorm {n k : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC_psd : C.PosSemidef) {R b : ℝ} (_hR : 0 ≤ R) (hb : 0 < b) (hRb : R ≤ b)
    (hC_hi : (R • (1 : Matrix (Fin n) (Fin n) ℝ) - C).PosSemidef)
    (d : ℕ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    let X := (1 / b) • C
    frobNorm ((NormedSpace.exp X - taylorExp d X) * Y) ≤
      (2 / (Nat.factorial (d + 1) : ℝ)) * frobNorm Y := by
  intro X
  have hX_herm : X.IsHermitian := isHermitian_smul_real (1 / b) hC_psd.1
  let U : Matrix (Fin n) (Fin n) ℝ := hX_herm.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspecX : X = U * Matrix.diagonal hX_herm.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hX_herm.spectral_theorem
  have hX_psd : X.PosSemidef := hC_psd.smul (by positivity)
  have h1mX : ((1 : Matrix (Fin n) (Fin n) ℝ) - X).PosSemidef := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) - X =
        ((1 - R / b) • (1 : Matrix (Fin n) (Fin n) ℝ)) + (1 / b) • (R • 1 - C) := by
      simp only [X, smul_sub, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hb]
      ring
    rw [h1]
    have hcoeff : 0 ≤ 1 - R / b := by
      have : R / b ≤ 1 := (div_le_one hb).mpr hRb
      linarith
    exact (Matrix.PosSemidef.one.smul hcoeff).add (hC_hi.smul (by positivity))
  have heig_lo : ∀ i : Fin n, 0 ≤ hX_herm.eigenvalues i := fun i => hX_psd.eigenvalues_nonneg i
  have heig_hi : ∀ i : Fin n, hX_herm.eigenvalues i ≤ 1 := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * star U := by
      simp [Matrix.diagonal_one, hUU]
    have hdiag : (U * Matrix.diagonal (fun i => 1 - hX_herm.eigenvalues i) * star U).PosSemidef := by
      have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - X =
          U * Matrix.diagonal (fun i => 1 - hX_herm.eigenvalues i) * star U := by
        rw [h1]
        conv_lhs => arg 2; rw [hspecX]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
      rwa [← heq]
    have hD := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := hX_herm.eigenvectorUnitary))).mp hdiag
    intro i
    linarith [Matrix.posSemidef_diagonal_iff.mp hD i]
  have hpowX : ∀ m : ℕ, X ^ m = U * Matrix.diagonal (fun i => (hX_herm.eigenvalues i) ^ m) * star U := by
    intro m
    induction m with
    | zero => simp [Matrix.diagonal_one, hUU]
    | succ m ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [hspecX]
      calc
        U * Matrix.diagonal (fun i => (hX_herm.eigenvalues i) ^ m) * star U *
            (U * Matrix.diagonal hX_herm.eigenvalues * star U)
            = U * Matrix.diagonal (fun i => (hX_herm.eigenvalues i) ^ m) * (star U * U) *
                Matrix.diagonal hX_herm.eigenvalues * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (hX_herm.eigenvalues i) ^ m) *
                Matrix.diagonal hX_herm.eigenvalues) * star U := by
              rw [hUsU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hX_herm.eigenvalues i) ^ (m + 1)) * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [← pow_succ]
  let rem : Fin n → ℝ := fun i =>
    Real.exp (hX_herm.eigenvalues i) -
      ∑ m ∈ Finset.range (d + 1), ((Nat.factorial m : ℝ)⁻¹) * (hX_herm.eigenvalues i) ^ m
  have hdiff_eq : NormedSpace.exp X - taylorExp d X = U * Matrix.diagonal rem * star U := by
    have htay_eq : taylorExp d X =
        U * Matrix.diagonal (fun i => ∑ m ∈ Finset.range (d + 1),
          ((Nat.factorial m : ℝ)⁻¹) * (hX_herm.eigenvalues i) ^ m) * star U := by
      unfold taylorExp
      calc
        ∑ m ∈ Finset.range (d + 1), ((Nat.factorial m : ℝ)⁻¹) • X ^ m
            = ∑ m ∈ Finset.range (d + 1),
                U * (((Nat.factorial m : ℝ)⁻¹) •
                  Matrix.diagonal (fun i => (hX_herm.eigenvalues i) ^ m)) * star U := by
              apply Finset.sum_congr rfl
              intro m _
              rw [hpowX m, ← Matrix.smul_mul, ← Matrix.mul_smul]
        _ = U * (∑ m ∈ Finset.range (d + 1), ((Nat.factorial m : ℝ)⁻¹) •
              Matrix.diagonal (fun i => (hX_herm.eigenvalues i) ^ m)) * star U := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = U * Matrix.diagonal (fun i => ∑ m ∈ Finset.range (d + 1),
              ((Nat.factorial m : ℝ)⁻¹) * (hX_herm.eigenvalues i) ^ m) * star U := by
              congr 2
              ext i j
              simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
              by_cases hij : i = j
              · subst hij; simp
              · simp [hij]
    rw [exp_isHermitian_spectral hX_herm, htay_eq, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Matrix.diagonal_sub]
  -- Apply direct unitary invariance of Frobenius norm (avoiding re-diagonalization!).
  let Ytilde : Matrix (Fin n) (Fin k) ℝ := star U * Y
  have hU_frob : ∀ Z : Matrix (Fin n) (Fin k) ℝ, frobSq (U * Z) = frobSq Z := by
    intro Z
    rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose, Matrix.transpose_mul]
    have hUt : Uᵀ = star U := rfl
    rw [hUt]
    calc
      (U * Z * (Zᵀ * star U)).trace = (U * (Z * Zᵀ * star U)).trace := by
        simp only [Matrix.mul_assoc]
      _ = (Z * Zᵀ * star U * U).trace := Matrix.trace_mul_comm _ _
      _ = (Z * Zᵀ).trace := by
            rw [Matrix.mul_assoc (Z * Zᵀ), hUsU, Matrix.mul_one]
  have hUs_frob : frobSq Ytilde = frobSq Y := by
    rw [← hU_frob Ytilde]
    simp only [Ytilde, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  set err : ℝ := 2 / (Nat.factorial (d + 1) : ℝ)
  have herr_nn : 0 ≤ err := by positivity
  have hsq : frobSq ((NormedSpace.exp X - taylorExp d X) * Y) ≤ err ^ 2 * frobSq Y := by
    have hdiffY : (NormedSpace.exp X - taylorExp d X) * Y = U * (Matrix.diagonal rem * Ytilde) := by
      rw [hdiff_eq]; simp only [Ytilde, Matrix.mul_assoc]
    rw [hdiffY, hU_frob, ← hUs_frob]
    unfold frobSq
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hent : (Matrix.diagonal rem * Ytilde) i j = rem i * Ytilde i j := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hent, mul_pow]
    have hrem := real_exp_sub_taylor_le (heig_lo i) (heig_hi i) d
    have hsq_r : (rem i) ^ 2 ≤ err ^ 2 :=
      sq_le_sq' (by linarith [hrem.1]) hrem.2
    exact mul_le_mul_of_nonneg_right hsq_r (sq_nonneg _)
  calc
    frobNorm ((NormedSpace.exp X - taylorExp d X) * Y)
        = Real.sqrt (frobSq ((NormedSpace.exp X - taylorExp d X) * Y)) := rfl
    _ ≤ Real.sqrt (err ^ 2 * frobSq Y) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (err ^ 2) * Real.sqrt (frobSq Y) := Real.sqrt_mul (sq_nonneg err) _
    _ = err * frobNorm Y := by rw [Real.sqrt_sq herr_nn]; rfl

/-- **Segment Stability of `b`-Segment Matrix Exponential (THEORY.md §4.4)**:
If `0 ⪯ C ⪯ λ_max • 1` (`λ_max ≥ 0`), `b ≥ 1`, `E = exp ((1 / b) • C)`, and a sequence
`Y_0, ..., Y_b` satisfies per-segment error `frobNorm (Y_{s+1} - E * Y_s) ≤ δ_seg * frobNorm Y_s`
(note: per-segment scalar rescaling `α_s > 0` preserves this invariant identically when
unscaled by `∏_{r < s} α_r`), then:
`frobNorm (Y_b - exp C * Y_0) ≤ b * δ_seg * exp (λ_max + b * δ_seg) * frobNorm Y_0`. -/
theorem segment_exp_stability {n k : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC_psd : C.PosSemidef) {lamMax δ_seg : ℝ} (hlam : 0 ≤ lamMax) (hδ : 0 ≤ δ_seg)
    (hC_hi : (lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) - C).PosSemidef)
    {b : ℕ} (hb : 0 < b)
    (Y : ℕ → Matrix (Fin n) (Fin k) ℝ)
    (hstep : ∀ s < b,
      frobNorm (Y (s + 1) - NormedSpace.exp ((1 / (b : ℝ)) • C) * Y s) ≤ δ_seg * frobNorm (Y s)) :
    frobNorm (Y b - NormedSpace.exp C * Y 0) ≤
      (b : ℝ) * δ_seg * Real.exp (lamMax + (b : ℝ) * δ_seg) * frobNorm (Y 0) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  set E : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp ((1 / (b : ℝ)) • C)
  set L : ℝ := Real.exp (lamMax / (b : ℝ))
  have hL_ge1 : 1 ≤ L := Real.one_le_exp (div_nonneg hlam (le_of_lt hb_pos))
  have hL_pos : 0 < L := Real.exp_pos _
  -- Show frobNorm (E * Z) ≤ L * frobNorm Z for all Z.
  have hE_bound : ∀ Z : Matrix (Fin n) (Fin k) ℝ, frobNorm (E * Z) ≤ L * frobNorm Z := by
    intro Z
    have hX_herm : ((1 / (b : ℝ)) • C).IsHermitian :=
      isHermitian_smul_real (1 / (b : ℝ)) hC_psd.1
    let U : Matrix (Fin n) (Fin n) ℝ := hX_herm.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
    have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hspecX : (1 / (b : ℝ)) • C = U * Matrix.diagonal hX_herm.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hX_herm.spectral_theorem
    have heig_le : ∀ i : Fin n, hX_herm.eigenvalues i ≤ lamMax / (b : ℝ) := by
      have h1 : (lamMax / (b : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (b : ℝ)) • C =
          (1 / (b : ℝ)) • (lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) - C) := by
        rw [smul_sub, smul_smul]; congr 2; ring
      have hpsd : ((lamMax / (b : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (b : ℝ)) • C).PosSemidef := by
        rw [h1]; exact hC_hi.smul (by positivity)
      have hI : (lamMax / (b : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) =
          U * Matrix.diagonal (fun _ => lamMax / (b : ℝ)) * star U := by
        have : Matrix.diagonal (fun _ : Fin n => lamMax / (b : ℝ)) =
            (lamMax / (b : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      have hdiag : (U * Matrix.diagonal (fun i => lamMax / (b : ℝ) - hX_herm.eigenvalues i) * star U).PosSemidef := by
        have heq : (lamMax / (b : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (b : ℝ)) • C =
            U * Matrix.diagonal (fun i => lamMax / (b : ℝ) - hX_herm.eigenvalues i) * star U := by
          rw [hI]
          conv_lhs => arg 2; rw [hspecX]
          rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
        rwa [← heq]
      have hD := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
        (Unitary.isUnit_coe (U := hX_herm.eigenvectorUnitary))).mp hdiag
      intro i; linarith [Matrix.posSemidef_diagonal_iff.mp hD i]
    let Ztilde : Matrix (Fin n) (Fin k) ℝ := star U * Z
    have hU_frob : ∀ W : Matrix (Fin n) (Fin k) ℝ, frobSq (U * W) = frobSq W := by
      intro W
      rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose, Matrix.transpose_mul]
      have hUt : Uᵀ = star U := rfl
      rw [hUt]
      calc
        (U * W * (Wᵀ * star U)).trace = (U * (W * Wᵀ * star U)).trace := by
          simp only [Matrix.mul_assoc]
        _ = (W * Wᵀ * star U * U).trace := Matrix.trace_mul_comm _ _
        _ = (W * Wᵀ).trace := by
              rw [Matrix.mul_assoc (W * Wᵀ), hUsU, Matrix.mul_one]
    have hUs_frob : frobSq Ztilde = frobSq Z := by
      rw [← hU_frob Ztilde]
      simp only [Ztilde, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have hsq : frobSq (E * Z) ≤ L ^ 2 * frobSq Z := by
      have hEZ : E * Z = U * (Matrix.diagonal (fun i => Real.exp (hX_herm.eigenvalues i)) * Ztilde) := by
        simp only [E, exp_isHermitian_spectral hX_herm, Ztilde, U, Matrix.mul_assoc]
      rw [hEZ, hU_frob, ← hUs_frob]
      unfold frobSq
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hent : (Matrix.diagonal (fun r => Real.exp (hX_herm.eigenvalues r)) * Ztilde) i j =
          Real.exp (hX_herm.eigenvalues i) * Ztilde i j := by
        simp [Matrix.mul_apply, Matrix.diagonal_apply]
      rw [hent, mul_pow]
      have he : Real.exp (hX_herm.eigenvalues i) ≤ L := Real.exp_le_exp.mpr (heig_le i)
      have hsq_e : (Real.exp (hX_herm.eigenvalues i)) ^ 2 ≤ L ^ 2 :=
        sq_le_sq' (by linarith [Real.exp_pos (hX_herm.eigenvalues i)]) he
      exact mul_le_mul_of_nonneg_right hsq_e (sq_nonneg _)
    calc
      frobNorm (E * Z) = Real.sqrt (frobSq (E * Z)) := rfl
      _ ≤ Real.sqrt (L ^ 2 * frobSq Z) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (L ^ 2) * Real.sqrt (frobSq Z) := Real.sqrt_mul (sq_nonneg L) _
      _ = L * frobNorm Z := by rw [Real.sqrt_sq (le_of_lt hL_pos)]; rfl
  -- Induction 1: frobNorm (Y s) ≤ (L + δ_seg)^s * frobNorm (Y 0)
  have hgrow : ∀ s ≤ b, frobNorm (Y s) ≤ (L + δ_seg) ^ s * frobNorm (Y 0) := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have hlt : s < b := Nat.lt_of_succ_le hs
      have htri : frobNorm (Y (s + 1)) ≤ frobNorm (E * Y s) + frobNorm (Y (s + 1) - E * Y s) := by
        have : Y (s + 1) = E * Y s + (Y (s + 1) - E * Y s) := by abel
        nth_rw 1 [this]
        exact frobNorm_add_le _ _
      have h1 := hE_bound (Y s)
      have h2 := hstep s hlt
      have h3 := ih (le_of_lt hlt)
      rw [pow_succ']
      nlinarith
  -- Induction 2: frobNorm (Y s - E^s * Y 0) ≤ ((L + δ_seg)^s - L^s) * frobNorm (Y 0)
  have herr_ind : ∀ s ≤ b,
      frobNorm (Y s - E ^ s * Y 0) ≤ ((L + δ_seg) ^ s - L ^ s) * frobNorm (Y 0) := by
    intro s
    induction s with
    | zero => intro _; simp [frobNorm, frobSq]
    | succ s ih =>
      intro hs
      have hlt : s < b := Nat.lt_of_succ_le hs
      have hdecomp : Y (s + 1) - E ^ (s + 1) * Y 0 =
          E * (Y s - E ^ s * Y 0) + (Y (s + 1) - E * Y s) := by
        rw [pow_succ', Matrix.mul_sub, Matrix.mul_assoc]
        abel
      have htri := frobNorm_add_le (E * (Y s - E ^ s * Y 0)) (Y (s + 1) - E * Y s)
      rw [← hdecomp] at htri
      have h1 := hE_bound (Y s - E ^ s * Y 0)
      have h2 := hstep s hlt
      have h3 := ih (le_of_lt hlt)
      have h4 := hgrow s (le_of_lt hlt)
      have hcalc : L * (((L + δ_seg) ^ s - L ^ s) * frobNorm (Y 0)) +
          δ_seg * ((L + δ_seg) ^ s * frobNorm (Y 0)) =
          ((L + δ_seg) ^ (s + 1) - L ^ (s + 1)) * frobNorm (Y 0) := by
        rw [pow_succ', pow_succ']; ring
      nlinarith
  have hEb : E ^ b = NormedSpace.exp C := by
    simp only [E, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_one_div_cancel (ne_of_gt hb_pos), one_smul]
  have hLb : L ^ b = Real.exp lamMax := by
    simp only [L, ← Real.exp_nat_mul]
    congr 1; field_simp [ne_of_gt hb_pos]
  have hbound_pow : (L + δ_seg) ^ b - L ^ b ≤ (b : ℝ) * δ_seg * Real.exp (lamMax + (b : ℝ) * δ_seg) := by
    have hL_step : L + δ_seg ≤ L * Real.exp δ_seg := by
      have h1 : 1 + δ_seg ≤ Real.exp δ_seg := by linarith [Real.add_one_le_exp δ_seg]
      have h2 : L + δ_seg ≤ L * (1 + δ_seg) := by nlinarith
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos))
    have hpow_le : (L + δ_seg) ^ b ≤ L ^ b * Real.exp ((b : ℝ) * δ_seg) := by
      calc
        (L + δ_seg) ^ b ≤ (L * Real.exp δ_seg) ^ b := pow_le_pow_left₀ (by linarith) hL_step b
        _ = L ^ b * (Real.exp δ_seg) ^ b := mul_pow _ _ _
        _ = L ^ b * Real.exp ((b : ℝ) * δ_seg) := by rw [Real.exp_nat_mul]
    have hexp_sub : Real.exp ((b : ℝ) * δ_seg) - 1 ≤
        (b : ℝ) * δ_seg * Real.exp ((b : ℝ) * δ_seg) := by
      have h := Real.add_one_le_exp (-(b : ℝ) * δ_seg)
      have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (Real.exp_pos ((b : ℝ) * δ_seg)))
      have hc : Real.exp ((b : ℝ) * δ_seg) * Real.exp (-(b : ℝ) * δ_seg) = 1 := by
        rw [← Real.exp_add, show (b : ℝ) * δ_seg + -(b : ℝ) * δ_seg = 0 by ring, Real.exp_zero]
      linarith
    calc
      (L + δ_seg) ^ b - L ^ b ≤ L ^ b * (Real.exp ((b : ℝ) * δ_seg) - 1) := by linarith
      _ ≤ L ^ b * ((b : ℝ) * δ_seg * Real.exp ((b : ℝ) * δ_seg)) :=
            mul_le_mul_of_nonneg_left hexp_sub (pow_nonneg (le_of_lt hL_pos) b)
      _ = (b : ℝ) * δ_seg * (Real.exp lamMax * Real.exp ((b : ℝ) * δ_seg)) := by rw [hLb]; ring
      _ = (b : ℝ) * δ_seg * Real.exp (lamMax + (b : ℝ) * δ_seg) := by rw [← Real.exp_add]
  have hmain := herr_ind b le_rfl
  rw [hEb] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_right hbound_pow (frobNorm_nonneg (Y 0)))

/-- **Relative Frobenius-Norm Error under Anti-Concentration (THEORY.md §4.4)**:
Combining `segment_exp_stability` with top-eigenvector anti-concentration
`frobNorm Y₀ ≤ √(48 n) * √(∑_j (vᵀ Y₀)_j²)` and `δ_seg ≤ ζ / (1000 b √n)` gives
`frobNorm (Y_b - exp C * Y₀) ≤ (ζ / 8) * frobNorm (exp C * Y₀)`. -/
theorem segment_relative_frob_error {n k : ℕ} (hn : 0 < n) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC_psd : C.PosSemidef) {lamMax δ_seg ζ : ℝ} (hlam : 0 ≤ lamMax) (hδ : 0 ≤ δ_seg)
    (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hC_hi : (lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) - C).PosSemidef)
    {b : ℕ} (hb : 0 < b)
    (hδ_le : δ_seg ≤ ζ / (1000 * (b : ℝ) * Real.sqrt (n : ℝ)))
    (Y : ℕ → Matrix (Fin n) (Fin k) ℝ)
    (hstep : ∀ s < b,
      frobNorm (Y (s + 1) - NormedSpace.exp ((1 / (b : ℝ)) • C) * Y s) ≤ δ_seg * frobNorm (Y s))
    (hanti : frobNorm (Y 0) ≤
      Real.sqrt (48 * (n : ℝ)) * (Real.exp (-lamMax) * frobNorm (NormedSpace.exp C * Y 0))) :
    frobNorm (Y b - NormedSpace.exp C * Y 0) ≤
      (ζ / 8) * frobNorm (NormedSpace.exp C * Y 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hstab := segment_exp_stability hC_psd hlam hδ hC_hi hb Y hstep
  have hbδ_le : (b : ℝ) * δ_seg ≤ ζ / (1000 * Real.sqrt (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hδ_le (le_of_lt hb_pos)
    refine hmul.trans_eq ?_
    field_simp [ne_of_gt hb_pos]
  have hbδ_le1 : (b : ℝ) * δ_seg ≤ 1 / 1000 := by
    have hsn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      simpa using Real.sqrt_le_sqrt this
    have h1 : ζ / (1000 * Real.sqrt (n : ℝ)) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hbδ_le.trans h1
  have hexp_bδ : Real.exp ((b : ℝ) * δ_seg) ≤ 2 := by
    have h1 : Real.exp ((b : ℝ) * δ_seg) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact h1.trans h2
  have hsqrt48 : Real.sqrt (48 * (n : ℝ)) ≤ 7 * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    have h48 : Real.sqrt 48 ≤ 7 := by
      have : (48 : ℝ) ≤ 7 ^ 2 := by norm_num
      simpa using Real.sqrt_le_sqrt this
    exact mul_le_mul_of_nonneg_right h48 (Real.sqrt_nonneg _)
  have hcancel : Real.exp (lamMax + (b : ℝ) * δ_seg) * Real.exp (-lamMax) =
      Real.exp ((b : ℝ) * δ_seg) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    frobNorm (Y b - NormedSpace.exp C * Y 0)
        ≤ (b : ℝ) * δ_seg * Real.exp (lamMax + (b : ℝ) * δ_seg) * frobNorm (Y 0) := hstab
    _ ≤ (b : ℝ) * δ_seg * Real.exp (lamMax + (b : ℝ) * δ_seg) *
          (Real.sqrt (48 * (n : ℝ)) * (Real.exp (-lamMax) * frobNorm (NormedSpace.exp C * Y 0))) :=
          mul_le_mul_of_nonneg_left hanti (by positivity)
    _ = ((b : ℝ) * δ_seg * Real.sqrt (48 * (n : ℝ)) *
          (Real.exp (lamMax + (b : ℝ) * δ_seg) * Real.exp (-lamMax))) *
          frobNorm (NormedSpace.exp C * Y 0) := by ring
    _ = ((b : ℝ) * δ_seg * Real.sqrt (48 * (n : ℝ)) * Real.exp ((b : ℝ) * δ_seg)) *
          frobNorm (NormedSpace.exp C * Y 0) := by rw [hcancel]
    _ ≤ ((ζ / (1000 * Real.sqrt (n : ℝ))) * (7 * Real.sqrt (n : ℝ)) * 2) *
          frobNorm (NormedSpace.exp C * Y 0) := by
          apply mul_le_mul_of_nonneg_right _ (frobNorm_nonneg _)
          have h1 : (b : ℝ) * δ_seg * Real.sqrt (48 * (n : ℝ)) ≤
              (ζ / (1000 * Real.sqrt (n : ℝ))) * (7 * Real.sqrt (n : ℝ)) :=
            mul_le_mul hbδ_le hsqrt48 (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul h1 hexp_bδ (le_of_lt (Real.exp_pos _)) (by positivity)
    _ ≤ (ζ / 8) * frobNorm (NormedSpace.exp C * Y 0) := by
          have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
          have hsimp : (ζ / (1000 * Real.sqrt (n : ℝ))) * (7 * Real.sqrt (n : ℝ)) * 2 =
              (14 / 1000 : ℝ) * ζ := by field_simp [hsn_ne]; ring
          rw [hsimp]
          exact mul_le_mul_of_nonneg_right (by linarith) (frobNorm_nonneg _)

/-- **Normalized Gram Nuclear-Norm & Payoff Stability (THEORY.md §4.4)**:
If `frobNorm A > 0` and `frobNorm (B - A) ≤ η * frobNorm A` (`0 ≤ η < 1`), then the
normalized Gram matrices `X_A = (‖A‖_F²)⁻¹ A Aᵀ` and `X_B = (‖B‖_F²)⁻¹ B Bᵀ` satisfy:
1. `|(H * (X_B - X_A)).trace| ≤ 4 * η` for every symmetric `H` with `H² ⪯ I`, and
2. Nuclear norm bound `∑ i, |λ_i(X_B - X_A)| ≤ 4 * η`. -/
theorem gram_nuclear_norm_stability {n k : ℕ} {A B : Matrix (Fin n) (Fin k) ℝ}
    {η : ℝ} (_hη0 : 0 ≤ η) (hη1 : η < 1)
    (hA_pos : 0 < frobNorm A) (hdiff : frobNorm (B - A) ≤ η * frobNorm A) :
    let XA := (frobSq A)⁻¹ • (A * Aᵀ)
    let XB := (frobSq B)⁻¹ • (B * Bᵀ)
    (∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian →
      ((1 : Matrix (Fin n) (Fin n) ℝ) - H * H).PosSemidef →
      |(H * (XB - XA)).trace| ≤ 4 * η) ∧
    (∀ hDiff : (XB - XA).IsHermitian,
      ∑ i : Fin n, |hDiff.eigenvalues i| ≤ 4 * η) := by
  intro XA XB
  have hB_pos : 0 < frobNorm B := by
    have h1 := (abs_le.mp (abs_frobNorm_sub_le B A)).1
    nlinarith
  let Ahat : Matrix (Fin n) (Fin k) ℝ := (frobNorm A)⁻¹ • A
  let Bhat : Matrix (Fin n) (Fin k) ℝ := (frobNorm B)⁻¹ • B
  have hAhat_norm : frobNorm Ahat = 1 := by
    simp only [Ahat, frobNorm_smul, abs_of_pos (inv_pos.mpr hA_pos)]
    exact inv_mul_cancel₀ (ne_of_gt hA_pos)
  have hBhat_norm : frobNorm Bhat = 1 := by
    simp only [Bhat, frobNorm_smul, abs_of_pos (inv_pos.mpr hB_pos)]
    exact inv_mul_cancel₀ (ne_of_gt hB_pos)
  have hXA_eq : XA = Ahat * Ahatᵀ := by
    simp only [XA, Ahat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [← mul_inv, ← sq, frobNorm_sq]
  have hXB_eq : XB = Bhat * Bhatᵀ := by
    simp only [XB, Bhat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [← mul_inv, ← sq, frobNorm_sq]
  -- Unit-normalized perturbation bound: frobNorm (Bhat - Ahat) ≤ 2 * η.
  have hunit_diff : frobNorm (Bhat - Ahat) ≤ 2 * η := by
    have hsplit : Bhat - Ahat =
        (frobNorm A)⁻¹ • (B - A) + ((frobNorm B)⁻¹ - (frobNorm A)⁻¹) • B := by
      simp only [Bhat, Ahat, smul_sub, sub_smul]
      abel
    have htri := frobNorm_add_le ((frobNorm A)⁻¹ • (B - A)) (((frobNorm B)⁻¹ - (frobNorm A)⁻¹) • B)
    rw [← hsplit, frobNorm_smul, frobNorm_smul, abs_of_pos (inv_pos.mpr hA_pos)] at htri
    have hterm1 : (frobNorm A)⁻¹ * frobNorm (B - A) ≤ η := by
      rw [← div_eq_inv_mul, div_le_iff₀ hA_pos]
      linarith
    have hterm2 : |(frobNorm B)⁻¹ - (frobNorm A)⁻¹| * frobNorm B ≤ η := by
      have hrew : ((frobNorm B)⁻¹ - (frobNorm A)⁻¹) * frobNorm B =
          (frobNorm A - frobNorm B) / frobNorm A := by
        field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
      have habs_eq : |(frobNorm B)⁻¹ - (frobNorm A)⁻¹| * frobNorm B =
          |frobNorm A - frobNorm B| / frobNorm A := by
        calc
          |(frobNorm B)⁻¹ - (frobNorm A)⁻¹| * frobNorm B
              = |(frobNorm B)⁻¹ - (frobNorm A)⁻¹| * |frobNorm B| := by rw [abs_of_pos hB_pos]
          _ = |((frobNorm B)⁻¹ - (frobNorm A)⁻¹) * frobNorm B| := (abs_mul _ _).symm
          _ = |frobNorm A - frobNorm B| / frobNorm A := by rw [hrew, abs_div, abs_of_pos hA_pos]
      rw [habs_eq, div_le_iff₀ hA_pos]
      have hsymm : |frobNorm A - frobNorm B| = |frobNorm B - frobNorm A| := abs_sub_comm _ _
      rw [hsymm]
      exact (abs_frobNorm_sub_le B A).trans hdiff
    linarith
  have hpayoff : ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsHermitian →
      ((1 : Matrix (Fin n) (Fin n) ℝ) - H * H).PosSemidef →
      |(H * (XB - XA)).trace| ≤ 4 * η := by
    intro H hH_herm hH_norm
    -- Eigenvalues of H have |λ_i| ≤ 1.
    have hH_eig : ∀ i : Fin n, |hH_herm.eigenvalues i| ≤ 1 := by
      let UH : Matrix (Fin n) (Fin n) ℝ := hH_herm.eigenvectorUnitary
      have hUUH : UH * star UH = 1 := Unitary.coe_mul_star_self _
      have hUsUH : star UH * UH = 1 := Unitary.coe_star_mul_self _
      have hspecH : H = UH * Matrix.diagonal hH_herm.eigenvalues * star UH := by
        simpa [UH, Unitary.conjStarAlgAut_apply] using hH_herm.spectral_theorem
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = UH * Matrix.diagonal (fun _ => (1 : ℝ)) * star UH := by
        simp [Matrix.diagonal_one, hUUH]
      have hHH : H * H = UH * Matrix.diagonal (fun i => (hH_herm.eigenvalues i) ^ 2) * star UH := by
        conv_lhs => rw [hspecH]
        calc
          UH * Matrix.diagonal hH_herm.eigenvalues * star UH *
              (UH * Matrix.diagonal hH_herm.eigenvalues * star UH)
              = UH * Matrix.diagonal hH_herm.eigenvalues * (star UH * UH) *
                  Matrix.diagonal hH_herm.eigenvalues * star UH := by simp only [Matrix.mul_assoc]
          _ = UH * (Matrix.diagonal hH_herm.eigenvalues * Matrix.diagonal hH_herm.eigenvalues) * star UH := by
                rw [hUsUH]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = UH * Matrix.diagonal (fun i => (hH_herm.eigenvalues i) ^ 2) * star UH := by
                rw [Matrix.diagonal_mul_diagonal]; simp only [← sq]
      have hdiag : (UH * Matrix.diagonal (fun i => 1 - (hH_herm.eigenvalues i) ^ 2) * star UH).PosSemidef := by
        have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - H * H =
            UH * Matrix.diagonal (fun i => 1 - (hH_herm.eigenvalues i) ^ 2) * star UH := by
          rw [h1, hHH, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
        rwa [← heq]
      have hD := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
        (Unitary.isUnit_coe (U := hH_herm.eigenvectorUnitary))).mp hdiag
      intro i
      have hsq : (hH_herm.eigenvalues i) ^ 2 ≤ 1 := by linarith [Matrix.posSemidef_diagonal_iff.mp hD i]
      rw [← Real.sqrt_sq_eq_abs]
      simpa using Real.sqrt_le_sqrt hsq
    have hsplit : XB - XA = (Bhat - Ahat) * Bhatᵀ + Ahat * (Bhat - Ahat)ᵀ := by
      rw [hXB_eq, hXA_eq, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
      abel
    rw [hsplit, Matrix.mul_add, Matrix.trace_add]
    have h1 : |(H * ((Bhat - Ahat) * Bhatᵀ)).trace| ≤ 2 * η := by
      rw [← Matrix.mul_assoc]
      calc
        |(H * (Bhat - Ahat) * Bhatᵀ).trace|
            ≤ frobNorm (H * (Bhat - Ahat)) * frobNorm Bhat := frob_inner_le _ _
        _ ≤ (1 * frobNorm (Bhat - Ahat)) * 1 := by
              rw [hBhat_norm, mul_one, one_mul]
              simpa using frobNorm_mul_le_of_eig_le hH_herm zero_le_one hH_eig (Bhat - Ahat)
        _ ≤ 2 * η := by linarith
    have h2 : |(H * (Ahat * (Bhat - Ahat)ᵀ)).trace| ≤ 2 * η := by
      rw [← Matrix.mul_assoc]
      calc
        |(H * Ahat * (Bhat - Ahat)ᵀ).trace|
            ≤ frobNorm (H * Ahat) * frobNorm (Bhat - Ahat) := frob_inner_le _ _
        _ ≤ (1 * frobNorm Ahat) * (2 * η) :=
              mul_le_mul (frobNorm_mul_le_of_eig_le hH_herm zero_le_one hH_eig Ahat) hunit_diff
                (frobNorm_nonneg _) (by positivity)
        _ = 2 * η := by rw [hAhat_norm]; ring
    exact (abs_add_le _ _).trans (by linarith)
  refine ⟨hpayoff, ?_⟩
  intro hDiff
  let U : Matrix (Fin n) (Fin n) ℝ := hDiff.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  let sgn : Fin n → ℝ := fun i => if 0 ≤ hDiff.eigenvalues i then 1 else -1
  let H : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal sgn * star U
  have hH_herm : H.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp only [H, Matrix.transpose_mul, Matrix.diagonal_transpose]
    have hUt : Uᵀ = star U := rfl
    have hUst : (star U)ᵀ = U := Matrix.transpose_transpose U
    rw [hUt, hUst, Matrix.mul_assoc]
  have hHH_one : H * H = 1 := by
    simp only [H]
    calc
      U * Matrix.diagonal sgn * star U * (U * Matrix.diagonal sgn * star U)
          = U * Matrix.diagonal sgn * (star U * U) * Matrix.diagonal sgn * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal sgn * Matrix.diagonal sgn) * star U := by
            rw [hUsU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * 1 * star U := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 1; funext i; simp only [sgn]; split_ifs <;> norm_num
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hH_norm : ((1 : Matrix (Fin n) (Fin n) ℝ) - H * H).PosSemidef := by
    rw [hHH_one, sub_self]; exact Matrix.PosSemidef.zero
  have htr_abs : (H * (XB - XA)).trace = ∑ i : Fin n, |hDiff.eigenvalues i| := by
    have hspec : XB - XA = U * Matrix.diagonal hDiff.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hDiff.spectral_theorem
    calc
      (H * (XB - XA)).trace
          = (U * Matrix.diagonal sgn * star U *
              (U * Matrix.diagonal hDiff.eigenvalues * star U)).trace :=
            congrArg (fun M => (U * Matrix.diagonal sgn * star U * M).trace) hspec
      _ = (U * Matrix.diagonal sgn * (star U * U) *
              Matrix.diagonal hDiff.eigenvalues * star U).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (Matrix.diagonal sgn * Matrix.diagonal hDiff.eigenvalues) * star U).trace := by
            rw [hUsU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (star U * U * (Matrix.diagonal sgn * Matrix.diagonal hDiff.eigenvalues)).trace := by
            rw [Matrix.trace_mul_cycle]
      _ = (Matrix.diagonal (fun i => sgn i * hDiff.eigenvalues i)).trace := by
            rw [hUsU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = ∑ i : Fin n, |hDiff.eigenvalues i| := by
            rw [Matrix.trace_diagonal]
            apply Finset.sum_congr rfl
            intro i _
            simp only [sgn]
            split_ifs with h
            · rw [one_mul, abs_of_nonneg h]
            · push Not at h; rw [neg_one_mul, abs_of_neg h]
  have hbound := hpayoff H hH_herm hH_norm
  rw [htr_abs, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at hbound
  exact hbound

end Formalgo.Algorithms.DirectedSpectralCuts.Math
