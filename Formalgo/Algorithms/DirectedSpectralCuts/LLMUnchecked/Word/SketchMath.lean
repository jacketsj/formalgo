import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.MMWU
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.QOLReduction
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.SDDMath

set_option linter.all false

/-!
# Π-Space Rational Matrix-Exponential Sketcher: Mathematics (`SketchMath.lean`)

Pure-mathematics and integer-grid foundation for the compiled Word-RAM matrix-exponential
sketcher (THEORY.md §4.4, Lemma 5.3 / Theorem 5.1) connecting `SDDMath` / `SDDRegion` to
`MMWU.lean` and `QOLReduction.lean`:

1. **Π-space conjugation (`piProj`, `piShiftedOp`, `piCMat`)**:
   - `piProj π = I - 1 πᵀ = Π^{-1/2} P_U Π^{1/2}` (100% rational centering operator).
   - `piShiftedOp = piProj π * (Π + A_s)⁻¹ * Π * piProj π = Π^{-1/2} (P_U - M̃_s) Π^{1/2}`
     (100% rational SDD-solve operator — zero `√π` inside the exponential loop!).
   - `C_mat = (η/2) ∑_{s < t} (P_U - M̃_s)` satisfies `0 ⪯ C_mat ⪯ (η t / 2) • 1` and
     conjugates `taylorExp d ((1/b) • piCMat)` identically to `taylorExp d ((1/b) • C_mat)`.
2. **SDD energy-norm to Π-Frobenius operator accuracy**:
   - Since `M_s = Π + A_s ⪰ Π`, SDD energy error `‖ẑ - z*‖_{M_s} ≤ δ_sdd` directly gives
     `‖Π^{1/2}(ẑ - z*)‖₂ ≤ δ_sdd` with constant `1` (zero condition-number blowup!).
   - Iterative degree-`d` Taylor evaluation + per-segment dyadic rescaling satisfies
     `segment_exp_stability` with `δ_seg`.
3. **Startup integer `Nat.sqrt` approximation of `π(v)^{-1/2}`**:
   - `approxInvSqrtPiNum D_π π_num D_q v = Nat.sqrt ((D_q^2 * D_π) / π_num v)` achieves
     relative error `≤ 2 / D_q` with zero Newton iterations.
4. **All-pairs squared-distance + vertex-norm Rademacher JL & top-eigenvector anti-concentration**:
   - Direct union bound over `rademacher_jl_single_vec` (`x u - x v` and `x v`) +
     `rademacher_anticoncentration` (top eigenvector `v ∈ U` of `C_mat`) gives failure
     probability `≤ 5 n² exp(-k ζ² / 100)`.
   - Exact `e^{λ_max}` cancellation between startup perturbation, segment error, and
     top-eigenvector lower bound yields `frobNorm (B_approx - A_exact) ≤ (ζ / 4) * frobNorm A_exact`.
   - Combining `gram_nuclear_norm_stability` with `compressedLoss_grounded_expansion` yields
     the master payoff guarantee: simultaneously for EVERY `(x, d)` with `x ≥ 0, d ≥ 0`:
     `|(H_{x,d} * F̂).trace - (M̃_{x,d} * Q_t).trace| ≤ 4 * ζ`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Formalgo.Algorithms.DirectedSpectralCuts.Math
open scoped Matrix

/-! ## 1. Π-Space Centering Projection and Shifted SDD Operator -/

private theorem diag_mul_mul_diag_apply {n : ℕ} (a b : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) :
    (Matrix.diagonal a * M * Matrix.diagonal b) u v = a u * M u v * b v := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single v]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ u) h
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ v) h

private theorem one_sub_projU_posSemidef {n : ℕ} (π : ProbMeasure n) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - projU π).PosSemidef := by
  have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - projU π =
      Matrix.vecMulVec (fun v => Real.sqrt (π v)) (fun v => Real.sqrt (π v)) := by
    unfold projU; abel
  rw [heq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · intro z
    have hcalc : star z ⬝ᵥ
        (Matrix.vecMulVec (fun v => Real.sqrt (π v)) (fun v => Real.sqrt (π v)) *ᵥ z) =
        (∑ v : Fin n, Real.sqrt (π v) * z v) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hcalc]; exact sq_nonneg _

private theorem posSemidef_mul_transpose_self {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) :
    (B * Bᵀ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · intro z
    have hcalc : star z ⬝ᵥ ((B * Bᵀ) *ᵥ z) = ∑ j : Fin k, (∑ i : Fin n, z i * B i j) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        sq]
      calc ∑ i : Fin n, z i * ∑ l : Fin n, (∑ j : Fin k, B i j * B l j) * z l
          = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin k, z i * B i j * (z l * B l j) := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro l _
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ j : Fin k, ∑ i : Fin n, ∑ l : Fin n, z i * B i j * (z l * B l j) := by
            rw [Finset.sum_comm]
            trans ∑ l : Fin n, ∑ j : Fin k, ∑ i : Fin n, z i * B i j * (z l * B l j)
            · apply Finset.sum_congr rfl; intro l _; rw [Finset.sum_comm]
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
        _ = ∑ j : Fin k, (∑ i : Fin n, z i * B i j) * ∑ l : Fin n, z l * B l j := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
    rw [hcalc]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem exp_mulVec_of_eig {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsHermitian) {lam : ℝ} {v : Fin n → ℝ} (hv : C *ᵥ v = lam • v) :
    NormedSpace.exp C *ᵥ v = Real.exp lam • v := by
  let U : Matrix (Fin n) (Fin n) ℝ := hC.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : C = U * Matrix.diagonal hC.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hC.spectral_theorem
  let w : Fin n → ℝ := star U *ᵥ v
  have hDw : Matrix.diagonal hC.eigenvalues *ᵥ w = lam • w := by
    have h1 : star U *ᵥ (C *ᵥ v) = star U *ᵥ (lam • v) := congrArg (star U *ᵥ ·) hv
    rw [hspec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUsU,
      Matrix.one_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
    exact h1
  have hEw : Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) *ᵥ w = Real.exp lam • w := by
    ext i
    have hi := congr_fun hDw i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi ⊢
    by_cases hwi : w i = 0
    · simp [hwi]
    · have heq : hC.eigenvalues i = lam := mul_right_cancel₀ hwi hi
      rw [heq]
  rw [exp_isHermitian_spectral hC]
  change (U * Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) * star U) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change U *ᵥ (Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) *ᵥ w) = _
  rw [hEw, Matrix.mulVec_smul]
  dsimp only [w]
  rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]

private theorem exp_comm_of_comm {n : ℕ} {C P : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsHermitian) (hPC : P * C = C * P) :
    P * NormedSpace.exp C = NormedSpace.exp C * P := by
  let U : Matrix (Fin n) (Fin n) ℝ := hC.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : C = U * Matrix.diagonal hC.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hC.spectral_theorem
  let Pt : Matrix (Fin n) (Fin n) ℝ := star U * P * U
  have hPtD : Pt * Matrix.diagonal hC.eigenvalues = Matrix.diagonal hC.eigenvalues * Pt := by
    have h1 : star U * (P * C) * U = star U * (C * P) * U := by rw [hPC]
    rw [hspec] at h1
    have hL : star U * (P * (U * Matrix.diagonal hC.eigenvalues * star U)) * U =
        Pt * Matrix.diagonal hC.eigenvalues := by
      dsimp only [Pt]
      calc star U * (P * (U * Matrix.diagonal hC.eigenvalues * star U)) * U
          = (star U * P * U) * Matrix.diagonal hC.eigenvalues * (star U * U) := by
            simp only [Matrix.mul_assoc]
        _ = (star U * P * U) * Matrix.diagonal hC.eigenvalues := by
            rw [hUsU, Matrix.mul_one]
    have hR : star U * (U * Matrix.diagonal hC.eigenvalues * star U * P) * U =
        Matrix.diagonal hC.eigenvalues * Pt := by
      dsimp only [Pt]
      calc star U * (U * Matrix.diagonal hC.eigenvalues * star U * P) * U
          = (star U * U) * Matrix.diagonal hC.eigenvalues * (star U * P * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hC.eigenvalues * (star U * P * U) := by
            rw [hUsU, Matrix.one_mul]
    rw [hL, hR] at h1
    exact h1
  have hPtE : Pt * Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) =
      Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) * Pt := by
    ext i j
    have hij := congr_fun (congr_fun hPtD i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
    by_cases hp : Pt i j = 0
    · simp [hp]
    · have heq : hC.eigenvalues j = hC.eigenvalues i := by
        apply mul_left_cancel₀ hp
        linarith only [hij]
      rw [heq]; ring
  rw [exp_isHermitian_spectral hC]
  change P * (U * Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) * star U) =
    U * Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) * star U * P
  have hP_eq : P = U * Pt * star U := by
    dsimp only [Pt]
    calc P = (U * star U) * P * (U * star U) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * P * U) * star U := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hP_eq]
  conv_rhs => rw [hP_eq]
  calc U * Pt * star U * (U * Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) * star U)
      = U * Pt * (star U * U) * Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (Pt * Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i))) * star U := by
        rw [hUsU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) * Pt) * star U := by
        rw [hPtE]
    _ = U * Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) * (star U * U) * Pt * star U := by
        rw [hUsU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => Real.exp (hC.eigenvalues i)) * star U * (U * Pt * star U) := by
        simp only [Matrix.mul_assoc]

/-- Rational Π-space centering projection `𝒫 = I - 1 πᵀ`. -/
def piProj {n : ℕ} (π : ProbMeasure n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of fun _ j => π j

theorem piProj_mulVec {n : ℕ} (π : ProbMeasure n) (u : Fin n → ℝ) (v : Fin n) :
    (piProj π *ᵥ u) v = u v - ∑ w : Fin n, π w * u w := by
  rw [piProj, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]

/-- Exact Π-space conjugation: `Π^{1/2} 𝒫 Π^{-1/2} = P_U`. -/
theorem piSqrt_mul_piProj_mul_piInvSqrt {n : ℕ} (π : ProbMeasure n) :
    piSqrt π * piProj π * piInvSqrt π = projU π := by
  rw [piProj, projU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, piSqrt_mul_piInvSqrt]
  congr 1
  ext i j
  have hpj : 0 < π j := π.pos j
  have hsqj : Real.sqrt (π j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpj)
  rw [piSqrt, piInvSqrt, diag_mul_mul_diag_apply]
  simp only [Matrix.of_apply, Matrix.vecMulVec_apply]
  have hmul : π j * (Real.sqrt (π j))⁻¹ = Real.sqrt (π j) := by
    calc π j * (Real.sqrt (π j))⁻¹
        = (Real.sqrt (π j) * Real.sqrt (π j)) * (Real.sqrt (π j))⁻¹ := by
          rw [Real.mul_self_sqrt (le_of_lt hpj)]
      _ = Real.sqrt (π j) := by rw [mul_assoc, mul_inv_cancel₀ hsqj, mul_one]
  rw [mul_assoc, hmul]

/-- Exact Π-space conjugation: `Π^{-1/2} P_U Π^{1/2} = 𝒫`. -/
theorem piInvSqrt_mul_projU_mul_piSqrt {n : ℕ} (π : ProbMeasure n) :
    piInvSqrt π * projU π * piSqrt π = piProj π := by
  rw [← piSqrt_mul_piProj_mul_piInvSqrt π]
  calc
    piInvSqrt π * (piSqrt π * piProj π * piInvSqrt π) * piSqrt π
        = (piInvSqrt π * piSqrt π) * piProj π * (piInvSqrt π * piSqrt π) := by
          simp only [Matrix.mul_assoc]
    _ = piProj π := by rw [piInvSqrt_mul_piSqrt, Matrix.one_mul, Matrix.mul_one]

theorem piSqrt_mul_piProj {n : ℕ} (π : ProbMeasure n) :
    piSqrt π * piProj π = projU π * piSqrt π := by
  rw [← piSqrt_mul_piProj_mul_piInvSqrt π, Matrix.mul_assoc, Matrix.mul_assoc,
    piInvSqrt_mul_piSqrt, Matrix.mul_one]

theorem piProj_mul_self {n : ℕ} (π : ProbMeasure n) :
    piProj π * piProj π = piProj π := by
  rw [← piInvSqrt_mul_projU_mul_piSqrt π]
  calc
    piInvSqrt π * projU π * piSqrt π * (piInvSqrt π * projU π * piSqrt π)
        = piInvSqrt π * projU π * (piSqrt π * piInvSqrt π) * projU π * piSqrt π := by
          simp only [Matrix.mul_assoc]
    _ = piInvSqrt π * (projU π * projU π) * piSqrt π := by
          rw [piSqrt_mul_piInvSqrt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = piInvSqrt π * projU π * piSqrt π := by rw [projU_mul_self]

/-- Π-weighted squared Frobenius norm `‖Y‖_Π² = ‖Π^{1/2} Y‖_F² = ∑_v π(v) ∑_j Y(v, j)²`. -/
noncomputable def piFrobSq {n k : ℕ} (π : ProbMeasure n) (Y : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  frobSq (piSqrt π * Y)

/-- Π-weighted Frobenius norm `‖Y‖_Π = ‖Π^{1/2} Y‖_F`. -/
noncomputable def piFrobNorm {n k : ℕ} (π : ProbMeasure n) (Y : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  frobNorm (piSqrt π * Y)

theorem piFrobSq_eq_sum {n k : ℕ} (π : ProbMeasure n) (Y : Matrix (Fin n) (Fin k) ℝ) :
    piFrobSq π Y = ∑ v : Fin n, π v * ∑ j : Fin k, (Y v j) ^ 2 := by
  unfold piFrobSq frobSq
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have hent : (piSqrt π * Y) v j = Real.sqrt (π v) * Y v j := by
    simp [piSqrt, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hent, mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]

theorem piFrobNorm_piProj_mul_le {n k : ℕ} (π : ProbMeasure n) (Y : Matrix (Fin n) (Fin k) ℝ) :
    piFrobNorm π (piProj π * Y) ≤ piFrobNorm π Y := by
  unfold piFrobNorm
  rw [← Matrix.mul_assoc, piSqrt_mul_piProj, Matrix.mul_assoc]
  have hP_herm : (projU π).IsHermitian := projU_isHermitian π
  have hP_eig : ∀ i : Fin n, |hP_herm.eigenvalues i| ≤ 1 := by
    intro i
    -- `projU` is an orthogonal projection (`P² = P`), so eigenvalues are in `{0, 1}`.
    have hsq : projU π * projU π = projU π := projU_mul_self π
    let U : Matrix (Fin n) (Fin n) ℝ := hP_herm.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
    have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hspec : projU π = U * Matrix.diagonal hP_herm.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hP_herm.spectral_theorem
    have hP2 : projU π * projU π =
        U * Matrix.diagonal (fun j => (hP_herm.eigenvalues j) ^ 2) * star U := by
      conv_lhs => rw [hspec]
      calc U * Matrix.diagonal hP_herm.eigenvalues * star U *
              (U * Matrix.diagonal hP_herm.eigenvalues * star U)
          = U * Matrix.diagonal hP_herm.eigenvalues * (star U * U) *
              Matrix.diagonal hP_herm.eigenvalues * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal hP_herm.eigenvalues * Matrix.diagonal hP_herm.eigenvalues) * star U := by
              rw [hUsU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun j => (hP_herm.eigenvalues j) ^ 2) * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              have hfun : (fun j => hP_herm.eigenvalues j * hP_herm.eigenvalues j) =
                  (fun j => (hP_herm.eigenvalues j) ^ 2) := funext fun j => (sq _).symm
              rw [hfun]
    have hdiag_eq : Matrix.diagonal (fun j => (hP_herm.eigenvalues j) ^ 2) =
        Matrix.diagonal hP_herm.eigenvalues := by
      have h1 : star U * (projU π * projU π) * U = star U * projU π * U := by rw [hsq]
      rw [hP2] at h1
      conv_rhs at h1 => rw [hspec]
      simp only [← Matrix.mul_assoc, hUsU, Matrix.one_mul] at h1
      rw [Matrix.mul_assoc, hUsU, Matrix.mul_one, Matrix.mul_assoc, hUsU, Matrix.mul_one] at h1
      exact h1
    have hi : (hP_herm.eigenvalues i) ^ 2 = hP_herm.eigenvalues i := by
      have := congr_fun (congr_fun hdiag_eq i) i
      simpa [Matrix.diagonal_apply] using this
    have h01 : hP_herm.eigenvalues i = 0 ∨ hP_herm.eigenvalues i = 1 := by
      have : hP_herm.eigenvalues i * (hP_herm.eigenvalues i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    rcases h01 with h0 | h0 <;> simp [h0]
  simpa using frobNorm_mul_le_of_eig_le hP_herm (by norm_num) hP_eig (piSqrt π * Y)

/-- Shifted PSD loss operator in `U`-space for round `s`: `P_U - M̃_s`. -/
noncomputable def shiftedLossU {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  projU π - regLossMatrix G π σ ε₀ κ x d

/-- Rational Π-space shifted operator `𝒫 (Π + A_{x,d})⁻¹ Π 𝒫`. -/
noncomputable def piShiftedOp {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  piProj π * (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ * piDiag π * piProj π

/-- Exact conjugation identity: `Π^{1/2} (𝒫 (Π + A)⁻¹ Π 𝒫) Π^{-1/2} = P_U - M̃`. -/
theorem piSqrt_mul_piShiftedOp_mul_piInvSqrt {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ) :
    piSqrt π * piShiftedOp G π σ ε₀ κ x d * piInvSqrt π =
      shiftedLossU G π σ ε₀ κ x d := by
  unfold piShiftedOp shiftedLossU regLossMatrix
  rw [rawLossMatrix_eq_one_sub]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, projU_mul_self]
  have hL : piSqrt π * piProj π = projU π * piSqrt π := piSqrt_mul_piProj π
  have hR : piDiag π * piProj π * piInvSqrt π = piSqrt π * projU π := by
    calc piDiag π * piProj π * piInvSqrt π
        = (piSqrt π * piSqrt π) * piProj π * piInvSqrt π := by rw [piSqrt_mul_piSqrt]
      _ = piSqrt π * (piSqrt π * piProj π * piInvSqrt π) := by simp only [Matrix.mul_assoc]
      _ = piSqrt π * projU π := by rw [piSqrt_mul_piProj_mul_piInvSqrt]
  calc piSqrt π * (piProj π * (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ * piDiag π * piProj π) *
          piInvSqrt π
      = (piSqrt π * piProj π) * (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ *
          (piDiag π * piProj π * piInvSqrt π) := by simp only [Matrix.mul_assoc]
    _ = projU π * piSqrt π * (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ * (piSqrt π * projU π) := by
          rw [hL, hR]
    _ = projU π * (piSqrt π * (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ * piSqrt π) * projU π := by
          simp only [Matrix.mul_assoc]
    _ = projU π - (projU π -
          projU π * (piSqrt π * (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ * piSqrt π) * projU π) := by
          abel

theorem shiftedLossU_posSemidef {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) :
    (shiftedLossU G π σ ε₀ κ x d).PosSemidef :=
  regLossMatrix_le_projU G π hσ hε₀ hκ hx hd

theorem shiftedLossU_le_one {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) - shiftedLossU G π σ ε₀ κ x d).PosSemidef := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) - shiftedLossU G π σ ε₀ κ x d =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - projU π) + regLossMatrix G π σ ε₀ κ x d := by
    unfold shiftedLossU; abel
  rw [h1]
  exact (one_sub_projU_posSemidef π).add (regLossMatrix_posSemidef G π hσ hε₀ hκ hx hd)

/-- Accumulated PSD exponent in `U`-space: `C_t = (η / 2) ∑_{s < t} (P_U - M̃_s)`. -/
noncomputable def mmwuExpMatU {n m t : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ η : ℝ) (xs : Fin t → Fin m → ℝ) (ds : Fin t → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (η / 2) • ∑ s : Fin t, shiftedLossU G π σ ε₀ κ (xs s) (ds s)

/-- Accumulated rational Π-space exponent `𝒞_t = (η / 2) ∑_{s < t} 𝒫 (Π + A_s)⁻¹ Π 𝒫`. -/
noncomputable def mmwuExpMatPi {n m t : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ η : ℝ) (xs : Fin t → Fin m → ℝ) (ds : Fin t → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (η / 2) • ∑ s : Fin t, piShiftedOp G π σ ε₀ κ (xs s) (ds s)

theorem piSqrt_mul_mmwuExpMatPi_mul_piInvSqrt {n m t : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ η : ℝ) (xs : Fin t → Fin m → ℝ) (ds : Fin t → Fin n → ℝ) :
    piSqrt π * mmwuExpMatPi G π σ ε₀ κ η xs ds * piInvSqrt π =
      mmwuExpMatU G π σ ε₀ κ η xs ds := by
  unfold mmwuExpMatPi mmwuExpMatU
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro s _
  exact piSqrt_mul_piShiftedOp_mul_piInvSqrt G π σ ε₀ κ (xs s) (ds s)

theorem mmwuExpMatU_bounds {n m t : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ η : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ) (hη : 0 ≤ η)
    {xs : Fin t → Fin m → ℝ} {ds : Fin t → Fin n → ℝ}
    (hxs : ∀ s e, 0 ≤ xs s e) (hds : ∀ s v, 0 ≤ ds s v) :
    (mmwuExpMatU G π σ ε₀ κ η xs ds).PosSemidef ∧
    (((η * (t : ℝ) / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) -
      mmwuExpMatU G π σ ε₀ κ η xs ds).PosSemidef := by
  have hsum_psd : (∑ s : Fin t, shiftedLossU G π σ ε₀ κ (xs s) (ds s)).PosSemidef := by
    classical
    exact Finset.sum_induction (fun s : Fin t => shiftedLossU G π σ ε₀ κ (xs s) (ds s))
      (fun M : Matrix (Fin n) (Fin n) ℝ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
      (fun s _ => shiftedLossU_posSemidef G π hσ hε₀ hκ (hxs s) (hds s))
  have hsum_hi : ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      ∑ s : Fin t, shiftedLossU G π σ ε₀ κ (xs s) (ds s)).PosSemidef := by
    have hrew : (t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        ∑ s : Fin t, shiftedLossU G π σ ε₀ κ (xs s) (ds s) =
        ∑ s : Fin t, ((1 : Matrix (Fin n) (Fin n) ℝ) - shiftedLossU G π σ ε₀ κ (xs s) (ds s)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hrew]
    exact Finset.sum_induction
      (fun s : Fin t => (1 : Matrix (Fin n) (Fin n) ℝ) - shiftedLossU G π σ ε₀ κ (xs s) (ds s))
      (fun M : Matrix (Fin n) (Fin n) ℝ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero
      (fun s _ => shiftedLossU_le_one G π hσ hε₀ hκ (hxs s) (hds s))
  refine ⟨hsum_psd.smul (by linarith), ?_⟩
  have hrew2 : (η * (t : ℝ) / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      mmwuExpMatU G π σ ε₀ κ η xs ds =
      (η / 2) • ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        ∑ s : Fin t, shiftedLossU G π σ ε₀ κ (xs s) (ds s)) := by
    unfold mmwuExpMatU
    rw [smul_sub, smul_smul]; congr 2; ring
  rw [hrew2]
  exact hsum_hi.smul (by linarith)

/-- `C_t` commutes with `P_U` (`P_U * C_t = C_t` and `C_t * P_U = C_t`). -/
theorem projU_mul_mmwuExpMatU {n m t : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ η : ℝ) (xs : Fin t → Fin m → ℝ) (ds : Fin t → Fin n → ℝ) :
    projU π * mmwuExpMatU G π σ ε₀ κ η xs ds = mmwuExpMatU G π σ ε₀ κ η xs ds ∧
    mmwuExpMatU G π σ ε₀ κ η xs ds * projU π = mmwuExpMatU G π σ ε₀ κ η xs ds := by
  have h1 : ∀ s : Fin t,
      projU π * shiftedLossU G π σ ε₀ κ (xs s) (ds s) = shiftedLossU G π σ ε₀ κ (xs s) (ds s) ∧
      shiftedLossU G π σ ε₀ κ (xs s) (ds s) * projU π = shiftedLossU G π σ ε₀ κ (xs s) (ds s) := by
    intro s
    unfold shiftedLossU regLossMatrix
    constructor
    · rw [Matrix.mul_sub, projU_mul_self, ← Matrix.mul_assoc, ← Matrix.mul_assoc, projU_mul_self]
    · rw [Matrix.sub_mul, projU_mul_self, Matrix.mul_assoc, projU_mul_self]
  unfold mmwuExpMatU
  constructor
  · rw [Matrix.mul_smul, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun s _ => (h1 s).1
  · rw [Matrix.smul_mul, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun s _ => (h1 s).2

/-- Conjugation of matrix powers and `taylorExp`: `Π^{1/2} (𝒞^r Y) = C^r (Π^{1/2} Y)`. -/
theorem piSqrt_mul_pow_conj {n k : ℕ} (π : ProbMeasure n)
    {C_pi C_U : Matrix (Fin n) (Fin n) ℝ}
    (hconj : piSqrt π * C_pi * piInvSqrt π = C_U) (r : ℕ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    piSqrt π * (C_pi ^ r * Y) = C_U ^ r * (piSqrt π * Y) := by
  have h1 : piSqrt π * C_pi = C_U * piSqrt π := by
    rw [← hconj, Matrix.mul_assoc, piInvSqrt_mul_piSqrt, Matrix.mul_one]
  induction r generalizing Y with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (piSqrt π),
      h1, Matrix.mul_assoc C_U, ih]

theorem piSqrt_mul_taylorExp_conj {n k : ℕ} (π : ProbMeasure n)
    {X_pi X_U : Matrix (Fin n) (Fin n) ℝ}
    (hconj : piSqrt π * X_pi * piInvSqrt π = X_U) (d : ℕ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    piSqrt π * (taylorExp d X_pi * Y) = taylorExp d X_U * (piSqrt π * Y) := by
  unfold taylorExp
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro r _
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, piSqrt_mul_pow_conj π hconj r Y]

/-! ## 2. SDD Energy Error → Π-Frobenius Operator Error & Iterative Taylor Evaluation -/

/-- Because `M = Π + A_{x,d} ⪰ Π`, the `M`-energy norm directly dominates the `Π`-norm with
constant `1`: `∑ v, π v * (e v)² ≤ energySq M e`. -/
theorem piNormSq_le_energySq_regLaplacian {n m : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v)
    (e : Fin n → ℝ) :
    ∑ v : Fin n, π v * (e v) ^ 2 ≤ energySq (piDiag π + regLaplacian G σ ε₀ κ x d) e := by
  rw [piDiag_add_regLaplacian_eq_grounded G π, energySq, groundedLaplacian_quadForm]
  have h1 : ∑ v : Fin n, π v * (e v) ^ 2 ≤
      ∑ v : Fin n, (π v + (ε₀ / κ) * d v) * (e v) ^ 2 := by
    apply Finset.sum_le_sum; intro v _
    have hnn : 0 ≤ (ε₀ / κ) * d v * (e v) ^ 2 := mul_nonneg (mul_nonneg (div_nonneg hε₀ (le_of_lt hκ)) (hd v)) (sq_nonneg _)
    linarith
  have h2 : 0 ≤ ∑ a : Fin m, ((1 / σ) * x a) * (e (G.tail a) - e (G.head a)) ^ 2 :=
    Finset.sum_nonneg fun a _ => mul_nonneg (mul_nonneg (by positivity) (hx a)) (sq_nonneg _)
  linarith

/-- One-step Π-space operator apply error from `sddSolverRegion` calls across all `s < t` and
columns `j < k`: if every solve `zHat s j` satisfies `‖zHat s j - M_s⁻¹ (Π (𝒫 Y_j))‖_{M_s} ≤ δ_sdd`,
then the accumulated Π-Frobenius error of `(η / (2 b)) ∑_s 𝒫 zHat_s` is at most
`(η * t / (2 * b)) * √k * δ_sdd`. -/
theorem piOp_apply_err_of_sdd {n m t k : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ η b δ_sdd : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    (hη : 0 ≤ η) (hb : 0 < b) (hδ : 0 ≤ δ_sdd)
    {xs : Fin t → Fin m → ℝ} {ds : Fin t → Fin n → ℝ}
    (hxs : ∀ s e, 0 ≤ xs s e) (hds : ∀ s v, 0 ≤ ds s v)
    (Y : Matrix (Fin n) (Fin k) ℝ)
    (ZHat : Fin t → Matrix (Fin n) (Fin k) ℝ)
    (hsdd : ∀ (s : Fin t) (j : Fin k),
      let M := piDiag π + regLaplacian G σ ε₀ κ (xs s) (ds s)
      let rhs : Fin n → ℝ := fun v => (piDiag π * (piProj π * Y)) v j
      energyNorm M ((fun v => ZHat s v j) - M⁻¹ *ᵥ rhs) ≤ δ_sdd) :
    let X_pi := (1 / b) • mmwuExpMatPi G π σ ε₀ κ η xs ds
    let ZOut := (η / (2 * b)) • ∑ s : Fin t, piProj π * ZHat s
    piFrobNorm π (ZOut - X_pi * Y) ≤ (η * (t : ℝ) / (2 * b)) * Real.sqrt (k : ℝ) * δ_sdd := by
  intro X_pi ZOut
  have hZexact : X_pi * Y = (η / (2 * b)) • ∑ s : Fin t,
      piProj π * ((piDiag π + regLaplacian G σ ε₀ κ (xs s) (ds s))⁻¹ * (piDiag π * (piProj π * Y))) := by
    unfold X_pi mmwuExpMatPi piShiftedOp
    rw [smul_smul, Matrix.smul_mul, Matrix.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro s _
      simp only [Matrix.mul_assoc]
  rw [hZexact, ← smul_sub, ← Finset.sum_sub_distrib]
  have hsmul : piFrobNorm π ((η / (2 * b)) • ∑ s : Fin t,
      (piProj π * ZHat s -
        piProj π * ((piDiag π + regLaplacian G σ ε₀ κ (xs s) (ds s))⁻¹ *
          (piDiag π * (piProj π * Y))))) =
      (η / (2 * b)) * piFrobNorm π (∑ s : Fin t,
        piProj π * (ZHat s -
          (piDiag π + regLaplacian G σ ε₀ κ (xs s) (ds s))⁻¹ *
            (piDiag π * (piProj π * Y)))) := by
    unfold piFrobNorm
    rw [Matrix.mul_smul, frobNorm_smul, abs_of_nonneg (by positivity)]
    congr 2; congr 1
    apply Finset.sum_congr rfl; intro s _
    rw [Matrix.mul_sub]
  rw [hsmul]
  -- Triangle inequality over `s : Fin t`.
  have hsum_le : piFrobNorm π (∑ s : Fin t,
      piProj π * (ZHat s -
        (piDiag π + regLaplacian G σ ε₀ κ (xs s) (ds s))⁻¹ *
          (piDiag π * (piProj π * Y)))) ≤
      ∑ s : Fin t, piFrobNorm π (ZHat s -
        (piDiag π + regLaplacian G σ ε₀ κ (xs s) (ds s))⁻¹ *
          (piDiag π * (piProj π * Y))) := by
    have htri : ∀ (S : Finset (Fin t)) (F : Fin t → Matrix (Fin n) (Fin k) ℝ),
        piFrobNorm π (∑ s ∈ S, F s) ≤ ∑ s ∈ S, piFrobNorm π (F s) := by
      intro S F
      classical
      induction S using Finset.induction_on with
      | empty => simp [piFrobNorm, frobNorm, frobSq]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd : piFrobNorm π (F a + ∑ x ∈ s, F x) ≤
            piFrobNorm π (F a) + piFrobNorm π (∑ x ∈ s, F x) := by
          unfold piFrobNorm
          rw [Matrix.mul_add]
          exact frobNorm_add_le _ _
        linarith
    calc _ ≤ ∑ s : Fin t, piFrobNorm π (piProj π * (ZHat s -
              (piDiag π + regLaplacian G σ ε₀ κ (xs s) (ds s))⁻¹ *
                (piDiag π * (piProj π * Y)))) := htri Finset.univ _
      _ ≤ ∑ s : Fin t, piFrobNorm π (ZHat s -
              (piDiag π + regLaplacian G σ ε₀ κ (xs s) (ds s))⁻¹ *
                (piDiag π * (piProj π * Y))) :=
            Finset.sum_le_sum fun s _ => piFrobNorm_piProj_mul_le π _
  have heach : ∀ s : Fin t,
      piFrobNorm π (ZHat s -
        (piDiag π + regLaplacian G σ ε₀ κ (xs s) (ds s))⁻¹ *
          (piDiag π * (piProj π * Y))) ≤ Real.sqrt (k : ℝ) * δ_sdd := by
    intro s
    set M := piDiag π + regLaplacian G σ ε₀ κ (xs s) (ds s)
    set E := ZHat s - M⁻¹ * (piDiag π * (piProj π * Y))
    have hsq : piFrobSq π E ≤ (k : ℝ) * δ_sdd ^ 2 := by
      rw [piFrobSq_eq_sum]
      have hswap : ∑ v : Fin n, π v * ∑ j : Fin k, (E v j) ^ 2 =
          ∑ j : Fin k, ∑ v : Fin n, π v * (E v j) ^ 2 := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hswap]
      calc ∑ j : Fin k, ∑ v : Fin n, π v * (E v j) ^ 2
          ≤ ∑ _j : Fin k, δ_sdd ^ 2 := by
            apply Finset.sum_le_sum; intro j _
            have hcol : (fun v => E v j) =
                (fun v => ZHat s v j) - M⁻¹ *ᵥ (fun v => (piDiag π * (piProj π * Y)) v j) := by
              ext v; simp [E, Matrix.mul_apply, Matrix.mulVec, dotProduct]
            have hle1 := piNormSq_le_energySq_regLaplacian G π hσ hε₀ hκ (hxs s) (hds s) (fun v => E v j)
            rw [hcol] at hle1
            have hMpd := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ (hxs s) (hds s)
            have hsq_eq : energySq M ((fun v => ZHat s v j) - M⁻¹ *ᵥ (fun v => (piDiag π * (piProj π * Y)) v j)) =
                (energyNorm M ((fun v => ZHat s v j) - M⁻¹ *ᵥ (fun v => (piDiag π * (piProj π * Y)) v j))) ^ 2 :=
              (Real.sq_sqrt (energySq_nonneg hMpd.posSemidef _)).symm
            have hle2 : (energyNorm M ((fun v => ZHat s v j) - M⁻¹ *ᵥ (fun v => (piDiag π * (piProj π * Y)) v j))) ^ 2 ≤
                δ_sdd ^ 2 :=
              sq_le_sq' (by linarith [energyNorm_nonneg M ((fun v => ZHat s v j) - M⁻¹ *ᵥ (fun v => (piDiag π * (piProj π * Y)) v j))]) (hsdd s j)
            linarith
        _ = (k : ℝ) * δ_sdd ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    calc piFrobNorm π E = Real.sqrt (piFrobSq π E) := rfl
      _ ≤ Real.sqrt ((k : ℝ) * δ_sdd ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (k : ℝ) * Real.sqrt (δ_sdd ^ 2) := Real.sqrt_mul (Nat.cast_nonneg k) _
      _ = Real.sqrt (k : ℝ) * δ_sdd := by rw [Real.sqrt_sq hδ]
  have htot : ∑ s : Fin t, piFrobNorm π (ZHat s -
      (piDiag π + regLaplacian G σ ε₀ κ (xs s) (ds s))⁻¹ *
        (piDiag π * (piProj π * Y))) ≤ (t : ℝ) * (Real.sqrt (k : ℝ) * δ_sdd) := by
    calc _ ≤ ∑ _s : Fin t, Real.sqrt (k : ℝ) * δ_sdd := Finset.sum_le_sum fun s _ => heach s
      _ = (t : ℝ) * (Real.sqrt (k : ℝ) * δ_sdd) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans htot) (by positivity : (0 : ℝ) ≤ η / (2 * b))
  refine hmul.trans_eq ?_; ring

/-- Iterative degree-`d` Taylor series evaluation stability:
If `0 ⪯ X_U ⪯ 1` (`X_U = Π^{1/2} X_pi Π^{-1/2}`), `V 0 = Y`, and each step satisfies
`piFrobNorm π (V (r + 1) - (1 / (r + 1)) • (X_pi * V r)) ≤ δ_op`, then
`piFrobNorm π ((∑ r ∈ Finset.range (d + 1), V r) - taylorExp d X_pi * Y) ≤ 2 * (d + 1) * δ_op`. -/
theorem iterative_taylor_approx_err {n k : ℕ} (π : ProbMeasure n)
    {X_pi X_U : Matrix (Fin n) (Fin n) ℝ}
    (hconj : piSqrt π * X_pi * piInvSqrt π = X_U)
    (hX_psd : X_U.PosSemidef) (hX_le1 : ((1 : Matrix (Fin n) (Fin n) ℝ) - X_U).PosSemidef)
    (d : ℕ) (Y : Matrix (Fin n) (Fin k) ℝ)
    (V : ℕ → Matrix (Fin n) (Fin k) ℝ) (hV0 : V 0 = Y)
    {δ_op : ℝ} (hδ : 0 ≤ δ_op)
    (hstep : ∀ r < d, piFrobNorm π (V (r + 1) - (1 / ((r + 1 : ℕ) : ℝ)) • (X_pi * V r)) ≤ δ_op) :
    piFrobNorm π ((∑ r ∈ Finset.range (d + 1), V r) - taylorExp d X_pi * Y) ≤
      2 * ((d + 1 : ℕ) : ℝ) * δ_op := by
  -- First show `piFrobNorm π (X_pi * Z) ≤ piFrobNorm π Z` for all `Z` since `0 ⪯ X_U ⪯ 1`.
  have hX_op : ∀ Z : Matrix (Fin n) (Fin k) ℝ, piFrobNorm π (X_pi * Z) ≤ piFrobNorm π Z := by
    intro Z
    unfold piFrobNorm
    have hmul : piSqrt π * (X_pi * Z) = X_U * (piSqrt π * Z) := by
      have h1 : piSqrt π * X_pi = X_U * piSqrt π := by
        rw [← hconj, Matrix.mul_assoc, piInvSqrt_mul_piSqrt, Matrix.mul_one]
      rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    rw [hmul]
    have hHerm := hX_psd.1
    have heig : ∀ i : Fin n, |hHerm.eigenvalues i| ≤ 1 := by
      intro i
      have hlo : 0 ≤ hHerm.eigenvalues i := hX_psd.eigenvalues_nonneg i
      let U : Matrix (Fin n) (Fin n) ℝ := hHerm.eigenvectorUnitary
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
      have hspec : X_U = U * Matrix.diagonal hHerm.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply] using hHerm.spectral_theorem
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * star U := by
        simp [Matrix.diagonal_one, hUU]
      have hdiag : (U * Matrix.diagonal (fun j => 1 - hHerm.eigenvalues j) * star U).PosSemidef := by
        have heq : (1 : Matrix (Fin n) (Fin n) ℝ) - X_U =
            U * Matrix.diagonal (fun j => 1 - hHerm.eigenvalues j) * star U := by
          rw [h1]; conv_lhs => arg 2; rw [hspec]
          rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
        rwa [← heq]
      have hD := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
        (Unitary.isUnit_coe (U := hHerm.eigenvectorUnitary))).mp hdiag
      have hhi : hHerm.eigenvalues i ≤ 1 := by linarith [Matrix.posSemidef_diagonal_iff.mp hD i]
      rw [abs_of_nonneg hlo]; exact hhi
    simpa using frobNorm_mul_le_of_eig_le hHerm (by norm_num) heig (piSqrt π * Z)
  -- Induction: `piFrobNorm π (V r - (1 / r!) • X_pi^r * Y) ≤ 2 * δ_op` for all `r ≤ d`.
  -- Actually prove the sharper `≤ (1 + 1 / r) * δ_op` (or simply `≤ (∑_{j=0}^{r-1} 1 / 2^j) * δ_op ≤ 2 * δ_op`!).
  have hterm : ∀ r ≤ d,
      piFrobNorm π (V r - ((Nat.factorial r : ℝ)⁻¹) • (X_pi ^ r * Y)) ≤ 2 * δ_op := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [hV0, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, Matrix.one_mul,
        one_smul, sub_self, piFrobNorm, Matrix.mul_zero, frobNorm, frobSq,
        Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Real.sqrt_zero]
      linarith
    | succ r ih =>
      intro hr
      have hrlt : r < d := Nat.lt_of_succ_le hr
      have hrec : ((Nat.factorial (r + 1) : ℝ)⁻¹) • (X_pi ^ (r + 1) * Y) =
          (1 / ((r + 1 : ℕ) : ℝ)) • (X_pi * (((Nat.factorial r : ℝ)⁻¹) • (X_pi ^ r * Y))) := by
        rw [pow_succ', Matrix.mul_assoc, Matrix.mul_smul, smul_smul, Nat.factorial_succ,
          Nat.cast_mul, mul_inv]
        congr 1; ring
      have hdecomp : V (r + 1) - ((Nat.factorial (r + 1) : ℝ)⁻¹) • (X_pi ^ (r + 1) * Y) =
          (V (r + 1) - (1 / ((r + 1 : ℕ) : ℝ)) • (X_pi * V r)) +
          (1 / ((r + 1 : ℕ) : ℝ)) • (X_pi * (V r - ((Nat.factorial r : ℝ)⁻¹) • (X_pi ^ r * Y))) := by
        rw [hrec, Matrix.mul_sub, smul_sub]; abel
      have htri : piFrobNorm π (V (r + 1) - ((Nat.factorial (r + 1) : ℝ)⁻¹) • (X_pi ^ (r + 1) * Y)) ≤
          piFrobNorm π (V (r + 1) - (1 / ((r + 1 : ℕ) : ℝ)) • (X_pi * V r)) +
          (1 / ((r + 1 : ℕ) : ℝ)) *
            piFrobNorm π (V r - ((Nat.factorial r : ℝ)⁻¹) • (X_pi ^ r * Y)) := by
        rw [hdecomp]
        have h1 : piFrobNorm π ((V (r + 1) - (1 / ((r + 1 : ℕ) : ℝ)) • (X_pi * V r)) +
            (1 / ((r + 1 : ℕ) : ℝ)) • (X_pi * (V r - ((Nat.factorial r : ℝ)⁻¹) • (X_pi ^ r * Y)))) ≤
            piFrobNorm π (V (r + 1) - (1 / ((r + 1 : ℕ) : ℝ)) • (X_pi * V r)) +
            piFrobNorm π ((1 / ((r + 1 : ℕ) : ℝ)) •
              (X_pi * (V r - ((Nat.factorial r : ℝ)⁻¹) • (X_pi ^ r * Y)))) := by
          unfold piFrobNorm; rw [Matrix.mul_add]; exact frobNorm_add_le _ _
        have h2 : piFrobNorm π ((1 / ((r + 1 : ℕ) : ℝ)) •
            (X_pi * (V r - ((Nat.factorial r : ℝ)⁻¹) • (X_pi ^ r * Y)))) ≤
            (1 / ((r + 1 : ℕ) : ℝ)) *
              piFrobNorm π (V r - ((Nat.factorial r : ℝ)⁻¹) • (X_pi ^ r * Y)) := by
          unfold piFrobNorm
          rw [Matrix.mul_smul, frobNorm_smul, abs_of_pos (by positivity)]
          exact mul_le_mul_of_nonneg_left (hX_op _) (by positivity)
        linarith
      cases r with
      | zero =>
        have h0 : piFrobNorm π (V 0 - ((Nat.factorial 0 : ℝ)⁻¹) • (X_pi ^ 0 * Y)) = 0 := by
          simp [hV0, piFrobNorm, frobNorm, frobSq]
        rw [h0, mul_zero, add_zero] at htri
        have hs := hstep 0 hrlt
        linarith
      | succ r' =>
        have hhalf : 1 / ((r' + 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) := by
          rw [one_div_le_one_div (by positivity) (by norm_num)]
          exact_mod_cast (by omega : 2 ≤ r' + 2)
        have hih := ih (le_of_lt hrlt)
        have hs := hstep (r' + 1) hrlt
        have hnn : 0 ≤ piFrobNorm π (V (r' + 1) - ((Nat.factorial (r' + 1) : ℝ)⁻¹) • (X_pi ^ (r' + 1) * Y)) :=
          frobNorm_nonneg _
        have hmul : (1 / ((r' + 1 + 1 : ℕ) : ℝ)) *
            piFrobNorm π (V (r' + 1) - ((Nat.factorial (r' + 1) : ℝ)⁻¹) • (X_pi ^ (r' + 1) * Y)) ≤
            (1 / 2 : ℝ) * (2 * δ_op) :=
          mul_le_mul hhalf hih hnn (by norm_num)
        linarith
  -- Sum over `r ∈ range (d + 1)`.
  have hsum_eq : (∑ r ∈ Finset.range (d + 1), V r) - taylorExp d X_pi * Y =
      ∑ r ∈ Finset.range (d + 1), (V r - ((Nat.factorial r : ℝ)⁻¹) • (X_pi ^ r * Y)) := by
    unfold taylorExp
    rw [Matrix.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r _
    rw [Matrix.smul_mul]
  rw [hsum_eq]
  have htri_sum : ∀ (S : Finset ℕ) (F : ℕ → Matrix (Fin n) (Fin k) ℝ),
      piFrobNorm π (∑ r ∈ S, F r) ≤ ∑ r ∈ S, piFrobNorm π (F r) := by
    intro S F
    classical
    induction S using Finset.induction_on with
    | empty => simp [piFrobNorm, frobNorm, frobSq]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 : piFrobNorm π (F a + ∑ x ∈ s, F x) ≤ piFrobNorm π (F a) + piFrobNorm π (∑ x ∈ s, F x) := by
        unfold piFrobNorm; rw [Matrix.mul_add]; exact frobNorm_add_le _ _
      linarith
  calc piFrobNorm π (∑ r ∈ Finset.range (d + 1), (V r - ((Nat.factorial r : ℝ)⁻¹) • (X_pi ^ r * Y)))
      ≤ ∑ r ∈ Finset.range (d + 1), piFrobNorm π (V r - ((Nat.factorial r : ℝ)⁻¹) • (X_pi ^ r * Y)) :=
        htri_sum _ _
    _ ≤ ∑ _r ∈ Finset.range (d + 1), (2 * δ_op) :=
        Finset.sum_le_sum fun r hr => hterm r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
    _ = 2 * ((d + 1 : ℕ) : ℝ) * δ_op := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-! ## 3. Startup Integer `Nat.sqrt` Approximation of `π(v)^{-1/2}` -/

/-- Exact integer `Nat.sqrt` numerator for `π(v)^{-1/2}` on grid `1 / D_q`:
`q_num(v) = ⌊√((D_q² * D_π) / π_num(v))⌋`. -/
def approxInvSqrtPiNum (D_π π_num D_q : ℕ) : ℕ :=
  Nat.sqrt ((D_q ^ 2 * D_π) / π_num)

/-- Relative error of `approxInvSqrtPiNum / D_q` against `(π_num / D_π)^{-1/2}` is `≤ 2 / D_q`
whenever `1 ≤ π_num ≤ D_π` and `1 ≤ D_q`. -/
theorem approxInvSqrtPi_rel_err {D_π π_num D_q : ℕ}
    (hπ_pos : 1 ≤ π_num) (hπ_le : π_num ≤ D_π) (hDq_pos : 1 ≤ D_q) :
    let π_v : ℝ := (π_num : ℝ) / D_π
    let q_v : ℝ := (approxInvSqrtPiNum D_π π_num D_q : ℝ) / D_q
    |Real.sqrt π_v * q_v - 1| ≤ 2 / (D_q : ℝ) := by
  intro π_v q_v
  have hπr_pos : (0 : ℝ) < π_num := by exact_mod_cast hπ_pos
  have hDπ_pos : (0 : ℝ) < D_π := by exact_mod_cast (hπ_pos.trans hπ_le)
  have hDq_rpos : (0 : ℝ) < D_q := by exact_mod_cast hDq_pos
  have hπv_pos : 0 < π_v := div_pos hπr_pos hDπ_pos
  have hπv_le1 : π_v ≤ 1 := (div_le_one hDπ_pos).mpr (by exact_mod_cast hπ_le)
  set N := (D_q ^ 2 * D_π) / π_num
  set s := Nat.sqrt N
  have hs_lo : s ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have hs_hi : N < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
  have hN_le : (N : ℝ) ≤ ((D_q : ℝ) ^ 2 * D_π) / π_num := by
    rw [le_div_iff₀ hπr_pos]
    exact_mod_cast Nat.div_mul_le_self (D_q ^ 2 * D_π) π_num
  have hN_ge : ((D_q : ℝ) ^ 2 * D_π) / π_num - 1 < (N : ℝ) := by
    have hlt := Nat.lt_mul_div_succ (D_q ^ 2 * D_π) hπ_pos
    have hlt' : ((D_q : ℝ) ^ 2 * D_π) < (π_num : ℝ) * ((N : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv : ((D_q : ℝ) ^ 2 * D_π) / π_num < (N : ℝ) + 1 :=
      (div_lt_iff₀ hπr_pos).mpr (by linarith only [hlt'])
    linarith
  -- Bound `s ≤ D_q / √π_v` and `D_q / √π_v - 2 ≤ s`.
  have hinvSq : ((D_q : ℝ) ^ 2 * D_π) / π_num = ((D_q : ℝ) / Real.sqrt π_v) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hπv_pos)]
    dsimp only [π_v]
    field_simp [ne_of_gt hπr_pos, ne_of_gt hDπ_pos]
  have hs_ub : (s : ℝ) ≤ (D_q : ℝ) / Real.sqrt π_v := by
    have hsq : (s : ℝ) ^ 2 ≤ ((D_q : ℝ) / Real.sqrt π_v) ^ 2 := by
      rw [← hinvSq]; exact (by exact_mod_cast hs_lo : (s : ℝ) ^ 2 ≤ N).trans hN_le
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Nat.cast_nonneg s), Real.sqrt_sq (by positivity)] at h1
  have hs_lb : (D_q : ℝ) / Real.sqrt π_v - 2 ≤ (s : ℝ) := by
    have hsq1 : ((D_q : ℝ) / Real.sqrt π_v) ^ 2 < ((s : ℝ) + 1) ^ 2 + 1 := by
      rw [← hinvSq]
      have : (N : ℝ) < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast hs_hi
      linarith
    have hsq2 : ((s : ℝ) + 1) ^ 2 + 1 ≤ ((s : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      nlinarith
    have hlt : ((D_q : ℝ) / Real.sqrt π_v) ^ 2 < ((s : ℝ) + 2) ^ 2 := lt_of_lt_of_le hsq1 hsq2
    have h1 := Real.sqrt_le_sqrt (le_of_lt hlt)
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
    linarith
  have hsqrt_le1 : Real.sqrt π_v ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hπv_le1
  have hrew : Real.sqrt π_v * q_v - 1 =
      (Real.sqrt π_v / D_q) * ((s : ℝ) - (D_q : ℝ) / Real.sqrt π_v) := by
    dsimp only [q_v, approxInvSqrtPiNum, s, N]
    field_simp [ne_of_gt hDq_rpos, ne_of_gt (Real.sqrt_pos.mpr hπv_pos)]
  rw [hrew, abs_mul, abs_of_pos (by positivity)]
  have hdiff : |(s : ℝ) - (D_q : ℝ) / Real.sqrt π_v| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  calc (Real.sqrt π_v / D_q) * |(s : ℝ) - (D_q : ℝ) / Real.sqrt π_v|
      ≤ (Real.sqrt π_v / D_q) * 2 := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ ≤ (1 / D_q) * 2 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hsqrt_le1 (le_of_lt hDq_rpos)) (by norm_num)
    _ = 2 / (D_q : ℝ) := by ring

/-! ## 4. Rademacher JL + Anti-Concentration + Master Payoff Approximation Theorem -/

/-- Matrix representation of a Rademacher bit table `G : Fin k → Fin n → Bool` (`n × k` with entries `±1`). -/
def radMatrix {n k : ℕ} (G : Fin k → Fin n → Bool) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => radSign (G j i)

theorem frobSq_radMatrix {n k : ℕ} (G : Fin k → Fin n → Bool) :
    frobSq (radMatrix G) = (n : ℝ) * (k : ℝ) := by
  unfold frobSq radMatrix
  have hsq : ∀ b : Bool, (radSign b) ^ 2 = 1 := fun b => by cases b <;> norm_num [radSign]
  simp [hsq, Finset.sum_const, nsmul_eq_mul]

/-- Simultaneous multiplicative `(1 ± ζ)` preservation of ALL `n²` pairwise squared distances
`sqDist x u v` AND ALL `n` vertex squared norms `vecNormSq (x v)` under `k` Rademacher columns:
failure probability is at most `4 n² exp(-k ζ² / 8)`. -/
theorem rademacher_jl_grounded_forms {n k d : ℕ} (hn : 0 < n) (hk : 0 < k)
    (x : Fin n → Fin d → ℝ) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    radMatProb (k := k) (d := d)
      (fun G =>
        (∃ u v : Fin n,
          ζ * sqDist x u v <
            |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x u i - x v i) (G j)) ^ 2) -
              sqDist x u v|) ∨
        (∃ v : Fin n,
          ζ * vecNormSq (x v) <
            |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (x v) (G j)) ^ 2) -
              vecNormSq (x v)|)) ≤
      4 * (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := by
  let badPair (u v : Fin n) : Finset (Fin k → Fin d → Bool) :=
    Finset.univ.filter fun G =>
      ζ * (∑ i : Fin d, (x u i - x v i) ^ 2) <
        |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x u i - x v i) (G j)) ^ 2) -
          (∑ i : Fin d, (x u i - x v i) ^ 2)|
  let badVert (v : Fin n) : Finset (Fin k → Fin d → Bool) :=
    Finset.univ.filter fun G =>
      ζ * (∑ i : Fin d, (x v i) ^ 2) <
        |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (x v) (G j)) ^ 2) -
          (∑ i : Fin d, (x v i) ^ 2)|
  let badAll : Finset (Fin k → Fin d → Bool) :=
    ((Finset.univ : Finset (Fin n × Fin n)).biUnion fun p => badPair p.1 p.2) ∪
    ((Finset.univ : Finset (Fin n)).biUnion fun v => badVert v)
  let badE : Finset (Fin k → Fin d → Bool) := Finset.univ.filter fun G =>
    (∃ u v : Fin n,
      ζ * sqDist x u v <
        |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x u i - x v i) (G j)) ^ 2) -
          sqDist x u v|) ∨
    (∃ v : Fin n,
      ζ * vecNormSq (x v) <
        |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (x v) (G j)) ^ 2) -
          vecNormSq (x v)|)
  have hsub : badE ⊆ badAll := by
    intro G hG
    simp only [badE, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    simp only [badAll, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      badPair, badVert, Finset.mem_filter]
    rcases hG with ⟨u, v, huv⟩ | ⟨v, hv⟩
    · exact Or.inl ⟨(u, v), huv⟩
    · exact Or.inr ⟨v, hv⟩
  have hcard : (badE.card : ℝ) ≤
      (∑ p : Fin n × Fin n, ((badPair p.1 p.2).card : ℝ)) +
      (∑ v : Fin n, ((badVert v).card : ℝ)) := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin n × Fin n)))
      (t := fun p => badPair p.1 p.2)
    have h3 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin n)))
      (t := fun v => badVert v)
    have hnat : badE.card ≤
        (∑ p : Fin n × Fin n, (badPair p.1 p.2).card) + (∑ v : Fin n, (badVert v).card) :=
      h1.trans (Nat.add_le_add h2 h3)
    exact_mod_cast hnat
  unfold radMatProb
  have hden_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ d) ^ k := by positivity
  calc (badE.card : ℝ) / ((2 : ℝ) ^ d) ^ k
      ≤ ((∑ p : Fin n × Fin n, ((badPair p.1 p.2).card : ℝ)) +
          (∑ v : Fin n, ((badVert v).card : ℝ))) / ((2 : ℝ) ^ d) ^ k :=
        div_le_div_of_nonneg_right hcard hden_nn
    _ = (∑ p : Fin n × Fin n, ((badPair p.1 p.2).card : ℝ) / ((2 : ℝ) ^ d) ^ k) +
        (∑ v : Fin n, ((badVert v).card : ℝ) / ((2 : ℝ) ^ d) ^ k) := by
        rw [add_div, Finset.sum_div, Finset.sum_div]
    _ ≤ (∑ _p : Fin n × Fin n, 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8)) +
        (∑ _v : Fin n, 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8)) := by
        apply add_le_add
        · exact Finset.sum_le_sum fun p _ =>
            rademacher_jl_single_vec hk (fun i => x p.1 i - x p.2 i) hζ0 hζ1
        · exact Finset.sum_le_sum fun v _ =>
            rademacher_jl_single_vec hk (x v) hζ0 hζ1
    _ = (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) * Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 * (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))

/-- On the good JL event for `x = rows of Π^{-1/2} B*` (where `B* = exp C_t * P_U`),
the sketched normalized Gram matrix `X_A = (‖A‖_F²)⁻¹ A Aᵀ` (`A = B* G`) approximates the
exact MMWU density matrix `Q_t = (‖B*‖_F²)⁻¹ B* B*ᵀ` within `3 ζ` on EVERY compressed loss
`H_{x,d}` simultaneously! -/
theorem jl_compressedLoss_approx {n m k : ℕ}
    (G_dig : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ ζ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    (hζ0 : 0 < ζ) (hζ4 : ζ ≤ 1 / 4)
    {Bstar : Matrix (Fin n) (Fin n) ℝ} (hB_pos : 0 < frobSq Bstar)
    (hB_proj : projU π * Bstar = Bstar)
    (hk : 0 < k) (G : Fin k → Fin n → Bool)
    (hjl_pair : ∀ u v : Fin n,
      let x : Fin n → Fin n → ℝ := fun a i => (piInvSqrt π * Bstar) a i
      |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x u i - x v i) (G j)) ^ 2) -
        sqDist x u v| ≤ ζ * sqDist x u v)
    (hjl_vert : ∀ v : Fin n,
      let x : Fin n → Fin n → ℝ := fun a i => (piInvSqrt π * Bstar) a i
      |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (x v) (G j)) ^ 2) -
        vecNormSq (x v)| ≤ ζ * vecNormSq (x v))
    {x_c : Fin m → ℝ} {d_c : Fin n → ℝ} (hx : ∀ e, 0 ≤ x_c e) (hd : ∀ v, 0 ≤ d_c v) :
    let A := Bstar * radMatrix G
    let Q := (frobSq Bstar)⁻¹ • (Bstar * Bstarᵀ)
    let X_A := (frobSq A)⁻¹ • (A * Aᵀ)
    0 < frobSq A ∧
    |(regLossMatrix G_dig π σ ε₀ κ x_c d_c * (X_A - Q)).trace| ≤ 3 * ζ := by
  intro A Q X_A
  let x : Fin n → Fin n → ℝ := fun a i => (piInvSqrt π * Bstar) a i
  let fA : Fin n → Fin k → ℝ := fun a j => (1 / Real.sqrt (k : ℝ)) * radDot (x a) (G j)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  -- Key identities relating `fA` to `A` and `x` to `Bstar`.
  have hfA_eq : ∀ a j, (piInvSqrt π * A) a j = Real.sqrt (k : ℝ) * fA a j := by
    intro a j
    have hmul : (piInvSqrt π * A) a j = ((piInvSqrt π * Bstar) * radMatrix G) a j := by
      simp only [A, Matrix.mul_assoc]
    rw [hmul, Matrix.mul_apply]
    simp only [fA, radDot, radMatrix, Matrix.of_apply, x]
    have hsq : Real.sqrt (k : ℝ) * (1 / Real.sqrt (k : ℝ)) = 1 :=
      mul_one_div_cancel (ne_of_gt (Real.sqrt_pos.mpr hk_pos))
    rw [← mul_assoc, hsq, one_mul]
  have hfA_norm : ∀ a, vecNormSq (fA a) = (1 / (k : ℝ)) * ∑ j : Fin k, (radDot (x a) (G j)) ^ 2 := by
    intro a
    unfold vecNormSq
    simp only [fA, mul_pow, one_div, inv_pow, Real.sq_sqrt (le_of_lt hk_pos), ← Finset.mul_sum]
  have hfA_dist : ∀ u v, sqDist fA u v =
      (1 / (k : ℝ)) * ∑ j : Fin k, (radDot (fun i => x u i - x v i) (G j)) ^ 2 := by
    intro u v
    unfold sqDist
    have h1 : ∀ j : Fin k, (fA u j - fA v j) ^ 2 =
        (1 / (k : ℝ)) * (radDot (fun i => x u i - x v i) (G j)) ^ 2 := by
      intro j
      have hd_sub : radDot (fun i => x u i - x v i) (G j) = radDot (x u) (G j) - radDot (x v) (G j) := by
        simp [radDot, sub_mul, Finset.sum_sub_distrib]
      rw [hd_sub]
      simp only [fA, ← mul_sub, mul_pow, one_div, inv_pow, Real.sq_sqrt (le_of_lt hk_pos)]
    simp_rw [h1, ← Finset.mul_sum]
  -- `frobSq Bstar = ∑ v, π v * vecNormSq (x v)` and `(1/k) frobSq A = ∑ v, π v * vecNormSq (fA v)`.
  have hDstar : frobSq Bstar = ∑ v : Fin n, π v * vecNormSq (x v) := by
    have h1 : Bstar = piSqrt π * (piInvSqrt π * Bstar) := by
      rw [← Matrix.mul_assoc, piSqrt_mul_piInvSqrt, Matrix.one_mul]
    conv_lhs => rw [h1]
    exact piFrobSq_eq_sum π (piInvSqrt π * Bstar)
  have hDA : (1 / (k : ℝ)) * frobSq A = ∑ v : Fin n, π v * vecNormSq (fA v) := by
    have h1 : A = piSqrt π * (piInvSqrt π * A) := by
      rw [← Matrix.mul_assoc, piSqrt_mul_piInvSqrt, Matrix.one_mul]
    have h2 : frobSq A = ∑ v : Fin n, π v * ∑ j : Fin k, ((piInvSqrt π * A) v j) ^ 2 := by
      conv_lhs => rw [h1]
      exact piFrobSq_eq_sum π (piInvSqrt π * A)
    rw [h2, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    simp_rw [hfA_eq v, mul_pow, Real.sq_sqrt (le_of_lt hk_pos), ← Finset.mul_sum]
    unfold vecNormSq
    field_simp [ne_of_gt hk_pos]
  -- Denominator sandwich: `(1 - ζ) D* ≤ D_A ≤ (1 + ζ) D*`.
  have hDA_bounds : (1 - ζ) * frobSq Bstar ≤ (1 / (k : ℝ)) * frobSq A ∧
      (1 / (k : ℝ)) * frobSq A ≤ (1 + ζ) * frobSq Bstar := by
    rw [hDstar, hDA, Finset.mul_sum, Finset.mul_sum]
    constructor
    · apply Finset.sum_le_sum; intro v _
      have hv := (abs_le.mp (hjl_vert v)).1
      rw [← hfA_norm v] at hv
      have h1 : (1 - ζ) * vecNormSq (x v) ≤ vecNormSq (fA v) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (π.pos v))
      linarith
    · apply Finset.sum_le_sum; intro v _
      have hv := (abs_le.mp (hjl_vert v)).2
      rw [← hfA_norm v] at hv
      have h1 : vecNormSq (fA v) ≤ (1 + ζ) * vecNormSq (x v) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (π.pos v))
      linarith
  have hA_pos : 0 < frobSq A := by
    have hpos_prod : 0 < (1 / (k : ℝ)) * frobSq A :=
      lt_of_lt_of_le (mul_pos (by linarith only [hζ4]) hB_pos) hDA_bounds.1
    exact pos_of_mul_pos_right hpos_prod (by positivity)
  refine ⟨hA_pos, ?_⟩
  -- Relate `(regLossMatrix * (Bstar * Bstarᵀ)).trace` and `(regLossMatrix * (A * Aᵀ)).trace`
  -- to `(compressedLoss * gramMatrix x).trace` and `k * (compressedLoss * gramMatrix fA).trace`.
  set H := compressedLoss G_dig π σ ε₀ κ x_c d_c
  set M_reg := regLossMatrix G_dig π σ ε₀ κ x_c d_c
  have hB_tr : (M_reg * (Bstar * Bstarᵀ)).trace = (H * gramMatrix x).trace := by
    have hP_B : projU π * Bstar = Bstar := hB_proj
    have hBt_P : Bstarᵀ * projU π = Bstarᵀ := by
      have := congrArg Matrix.transpose hB_proj
      rw [Matrix.transpose_mul, (projU_isSymm π).eq] at this
      exact this
    have hgram : gramMatrix x = piInvSqrt π * (Bstar * Bstarᵀ) * piInvSqrt π := by
      ext u v
      rw [piInvSqrt, diag_mul_mul_diag_apply]
      simp only [gramMatrix, Matrix.of_apply, x, Matrix.mul_apply, Matrix.transpose_apply,
        piInvSqrt, Matrix.diagonal_apply]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single u (fun j _ hj => by simp [Ne.symm hj])
          (fun h => absurd (Finset.mem_univ u) h),
        Finset.sum_eq_single v (fun j _ hj => by simp [Ne.symm hj])
          (fun h => absurd (Finset.mem_univ v) h)]
      simp only [↓reduceIte]; ring
    rw [hgram]
    unfold M_reg regLossMatrix rawLossMatrix
    calc (projU π * (piInvSqrt π * H * piInvSqrt π) * projU π * (Bstar * Bstarᵀ)).trace
        = ((piInvSqrt π * H * piInvSqrt π) * (projU π * (Bstar * Bstarᵀ) * projU π)).trace := by
          rw [Matrix.mul_assoc (projU π), Matrix.mul_assoc (projU π), Matrix.trace_mul_comm (projU π)]
          simp only [Matrix.mul_assoc]
      _ = ((piInvSqrt π * H * piInvSqrt π) * (Bstar * Bstarᵀ)).trace := by
          rw [← Matrix.mul_assoc (projU π), hP_B, Matrix.mul_assoc Bstar, hBt_P]
      _ = (H * (piInvSqrt π * (Bstar * Bstarᵀ) * piInvSqrt π)).trace := by
          rw [Matrix.mul_assoc (piInvSqrt π), Matrix.mul_assoc (piInvSqrt π),
            Matrix.trace_mul_comm (piInvSqrt π)]
          simp only [Matrix.mul_assoc]
  have hA_tr : (1 / (k : ℝ)) * (M_reg * (A * Aᵀ)).trace = (H * gramMatrix fA).trace := by
    have hPA : projU π * A = A := by simp only [A, ← Matrix.mul_assoc, hB_proj]
    have hAtP : Aᵀ * projU π = Aᵀ := by
      have := congrArg Matrix.transpose hPA
      rw [Matrix.transpose_mul, (projU_isSymm π).eq] at this; exact this
    have hgramA : (k : ℝ) • gramMatrix fA = piInvSqrt π * (A * Aᵀ) * piInvSqrt π := by
      ext u v
      rw [piInvSqrt, diag_mul_mul_diag_apply]
      simp only [Matrix.smul_apply, smul_eq_mul, gramMatrix, Matrix.of_apply,
        Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      have h1 : (Real.sqrt (π u))⁻¹ * A u j = Real.sqrt (k : ℝ) * fA u j := by
        have h := hfA_eq u j
        simp only [piInvSqrt, Matrix.mul_apply, Matrix.diagonal_apply] at h
        rw [Finset.sum_eq_single u (fun i _ hi => by simp [Ne.symm hi])
          (fun h' => absurd (Finset.mem_univ u) h')] at h
        simpa only [↓reduceIte] using h
      have h2 : (Real.sqrt (π v))⁻¹ * A v j = Real.sqrt (k : ℝ) * fA v j := by
        have h := hfA_eq v j
        simp only [piInvSqrt, Matrix.mul_apply, Matrix.diagonal_apply] at h
        rw [Finset.sum_eq_single v (fun i _ hi => by simp [Ne.symm hi])
          (fun h' => absurd (Finset.mem_univ v) h')] at h
        simpa only [↓reduceIte] using h
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hk_pos)
      calc (k : ℝ) * (fA u j * fA v j)
          = (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (fA u j * fA v j) := by rw [hsq]
        _ = (Real.sqrt (k : ℝ) * fA u j) * (Real.sqrt (k : ℝ) * fA v j) := by ring
        _ = ((Real.sqrt (π u))⁻¹ * A u j) * ((Real.sqrt (π v))⁻¹ * A v j) := by rw [← h1, ← h2]
        _ = (Real.sqrt (π u))⁻¹ * (A u j * A v j) * (Real.sqrt (π v))⁻¹ := by ring
    have htr_k : (M_reg * (A * Aᵀ)).trace = (k : ℝ) * (H * gramMatrix fA).trace := by
      calc (M_reg * (A * Aᵀ)).trace
          = (H * (piInvSqrt π * (A * Aᵀ) * piInvSqrt π)).trace := by
            unfold M_reg regLossMatrix rawLossMatrix
            calc (projU π * (piInvSqrt π * H * piInvSqrt π) * projU π * (A * Aᵀ)).trace
                = ((piInvSqrt π * H * piInvSqrt π) * (projU π * (A * Aᵀ) * projU π)).trace := by
                  rw [Matrix.mul_assoc (projU π), Matrix.mul_assoc (projU π),
                    Matrix.trace_mul_comm (projU π)]
                  simp only [Matrix.mul_assoc]
              _ = ((piInvSqrt π * H * piInvSqrt π) * (A * Aᵀ)).trace := by
                  rw [← Matrix.mul_assoc (projU π), hPA, Matrix.mul_assoc A, hAtP]
              _ = (H * (piInvSqrt π * (A * Aᵀ) * piInvSqrt π)).trace := by
                  rw [Matrix.mul_assoc (piInvSqrt π), Matrix.mul_assoc (piInvSqrt π),
                    Matrix.trace_mul_comm (piInvSqrt π)]
                  simp only [Matrix.mul_assoc]
        _ = (H * ((k : ℝ) • gramMatrix fA)).trace := by rw [← hgramA]
        _ = (k : ℝ) * (H * gramMatrix fA).trace := by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [htr_k]; field_simp [ne_of_gt hk_pos]
  -- Numerator sandwich via `compressedLoss_grounded_expansion` and `compressedLoss_offDiag_and_rowSum`!
  have hH_nn := compressedLoss_offDiag_and_rowSum G_dig π hσ hε₀ hκ hx hd
  have hNA_bounds : (1 - ζ) * (H * gramMatrix x).trace ≤ (H * gramMatrix fA).trace ∧
      (H * gramMatrix fA).trace ≤ (1 + ζ) * (H * gramMatrix x).trace := by
    rw [compressedLoss_grounded_expansion G_dig π hσ hε₀ hκ hx hd x,
        compressedLoss_grounded_expansion G_dig π hσ hε₀ hκ hx hd fA]
    have hdiag0 : ∀ u : Fin n, sqDist fA u u = 0 ∧ sqDist x u u = 0 := fun u => by
      simp [sqDist]
    constructor
    · have h1 : (1 - ζ) * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (-H u v) * sqDist x u v) ≤
          (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (-H u v) * sqDist fA u v := by
        rw [mul_left_comm, Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum; intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro v _
        by_cases huv : u = v
        · subst huv; simp [hdiag0 u]
        · have hw : 0 ≤ -H u v := by linarith [hH_nn.1 u v huv]
          have hpair := (abs_le.mp (hjl_pair u v)).1
          rw [← hfA_dist u v] at hpair
          have : (1 - ζ) * sqDist x u v ≤ sqDist fA u v := by linarith
          nlinarith
      have h2 : (1 - ζ) * ∑ v : Fin n, (H *ᵥ (fun _ => (1 : ℝ))) v * vecNormSq (x v) ≤
          ∑ v : Fin n, (H *ᵥ (fun _ => (1 : ℝ))) v * vecNormSq (fA v) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro v _
        have hw : 0 ≤ (H *ᵥ (fun _ => (1 : ℝ))) v := hH_nn.2 v
        have hv := (abs_le.mp (hjl_vert v)).1
        rw [← hfA_norm v] at hv
        have : (1 - ζ) * vecNormSq (x v) ≤ vecNormSq (fA v) := by linarith
        nlinarith
      linarith
    · have h1 : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (-H u v) * sqDist fA u v ≤
          (1 + ζ) * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (-H u v) * sqDist x u v) := by
        rw [mul_left_comm (1 + ζ) (1 / 2 : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro u _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro v _
        by_cases huv : u = v
        · subst huv; simp [hdiag0 u]
        · have hw : 0 ≤ -H u v := by linarith [hH_nn.1 u v huv]
          have hpair := (abs_le.mp (hjl_pair u v)).2
          rw [← hfA_dist u v] at hpair
          have : sqDist fA u v ≤ (1 + ζ) * sqDist x u v := by linarith
          nlinarith
      have h2 : ∑ v : Fin n, (H *ᵥ (fun _ => (1 : ℝ))) v * vecNormSq (fA v) ≤
          (1 + ζ) * ∑ v : Fin n, (H *ᵥ (fun _ => (1 : ℝ))) v * vecNormSq (x v) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro v _
        have hw : 0 ≤ (H *ᵥ (fun _ => (1 : ℝ))) v := hH_nn.2 v
        have hv := (abs_le.mp (hjl_vert v)).2
        rw [← hfA_norm v] at hv
        have : vecNormSq (fA v) ≤ (1 + ζ) * vecNormSq (x v) := by linarith
        nlinarith
      linarith
  -- Bound `0 ≤ (M_reg * Q).trace ≤ 1` and conclude ratio error `≤ 2 ζ / (1 - ζ) ≤ 3 ζ`.
  have hQ_tr_eq : (M_reg * Q).trace = (H * gramMatrix x).trace / frobSq Bstar := by
    simp only [Q, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hB_tr, div_eq_inv_mul]
  have hXA_tr_eq : (M_reg * X_A).trace = (H * gramMatrix fA).trace / ((1 / (k : ℝ)) * frobSq A) := by
    simp only [X_A, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← hA_tr]
    field_simp [ne_of_gt hk_pos, ne_of_gt hA_pos]
  have hQ_psd : Q.PosSemidef :=
    (posSemidef_mul_transpose_self Bstar).smul (by positivity)
  have hQ_tr1 : Q.trace = 1 := by
    simp only [Q, Matrix.trace_smul, smul_eq_mul, ← frobSq_eq_trace_mul_transpose]
    exact inv_mul_cancel₀ (ne_of_gt hB_pos)
  have hMQ_nn : 0 ≤ (M_reg * Q).trace :=
    trace_posSemidef_mul_nonneg (regLossMatrix_posSemidef G_dig π hσ hε₀ hκ hx hd) hQ_psd
  have hMQ_le1 : (M_reg * Q).trace ≤ 1 := by
    have h1mM : ((1 : Matrix (Fin n) (Fin n) ℝ) - M_reg).PosSemidef := by
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) - M_reg =
          ((1 : Matrix (Fin n) (Fin n) ℝ) - projU π) + (projU π - M_reg) := by abel
      rw [h1]
      exact (one_sub_projU_posSemidef π).add (regLossMatrix_le_projU G_dig π hσ hε₀ hκ hx hd)
    have hnn := trace_posSemidef_mul_nonneg h1mM hQ_psd
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hQ_tr1] at hnn
    linarith only [hnn]
  have hdiff_eq : (M_reg * (X_A - Q)).trace = (M_reg * X_A).trace - (M_reg * Q).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  rw [hdiff_eq, hXA_tr_eq, hQ_tr_eq]
  set Nstar := (H * gramMatrix x).trace
  set NA := (H * gramMatrix fA).trace
  set Dstar := frobSq Bstar
  set DA := (1 / (k : ℝ)) * frobSq A
  have hDA_pos : 0 < DA := mul_pos (by positivity) hA_pos
  have hNstar_nn : 0 ≤ Nstar := by
    rw [hQ_tr_eq] at hMQ_nn
    exact (div_nonneg_iff.mp hMQ_nn).elim (fun h => h.1) (fun h => by linarith only [h.2, hB_pos])
  have hNstar_le : Nstar ≤ Dstar := by
    rw [hQ_tr_eq] at hMQ_le1
    exact (div_le_one hB_pos).mp hMQ_le1
  have h1mζ_pos : 0 < 1 - ζ := by linarith only [hζ4]
  have h1pζ_pos : 0 < 1 + ζ := by linarith only [hζ0]
  have hup : NA / DA - Nstar / Dstar ≤ 3 * ζ := by
    have h1 : NA / DA ≤ ((1 + ζ) * Nstar) / ((1 - ζ) * Dstar) :=
      div_le_div₀ (mul_nonneg (le_of_lt h1pζ_pos) hNstar_nn) hNA_bounds.2
        (mul_pos h1mζ_pos hB_pos) hDA_bounds.1
    have h2 : ((1 + ζ) * Nstar) / ((1 - ζ) * Dstar) - Nstar / Dstar =
        (2 * ζ / (1 - ζ)) * (Nstar / Dstar) := by
      field_simp [ne_of_gt hB_pos, ne_of_gt h1mζ_pos]; ring
    have h3 : (2 * ζ / (1 - ζ)) * (Nstar / Dstar) ≤ 2 * ζ / (1 - ζ) := by
      have hle1 : Nstar / Dstar ≤ 1 := (div_le_one hB_pos).mpr hNstar_le
      have hpos : 0 ≤ 2 * ζ / (1 - ζ) := div_nonneg (by linarith only [hζ0]) (le_of_lt h1mζ_pos)
      nlinarith only [hle1, hpos]
    have h4 : 2 * ζ / (1 - ζ) ≤ 3 * ζ := by
      rw [div_le_iff₀ h1mζ_pos]; nlinarith only [hζ0, hζ4]
    linarith only [h1, h2, h3, h4]
  have hlo : -(3 * ζ) ≤ NA / DA - Nstar / Dstar := by
    have hNA_nn : 0 ≤ NA := (mul_nonneg (le_of_lt h1mζ_pos) hNstar_nn).trans hNA_bounds.1
    have h1 : ((1 - ζ) * Nstar) / ((1 + ζ) * Dstar) ≤ NA / DA :=
      div_le_div₀ hNA_nn hNA_bounds.1 hDA_pos hDA_bounds.2
    have h2 : Nstar / Dstar - ((1 - ζ) * Nstar) / ((1 + ζ) * Dstar) =
        (2 * ζ / (1 + ζ)) * (Nstar / Dstar) := by
      field_simp [ne_of_gt hB_pos, ne_of_gt h1pζ_pos]; ring
    have h3 : (2 * ζ / (1 + ζ)) * (Nstar / Dstar) ≤ 2 * ζ / (1 + ζ) := by
      have hle1 : Nstar / Dstar ≤ 1 := (div_le_one hB_pos).mpr hNstar_le
      have hpos : 0 ≤ 2 * ζ / (1 + ζ) := div_nonneg (by linarith only [hζ0]) (le_of_lt h1pζ_pos)
      nlinarith only [hle1, hpos]
    have h4 : 2 * ζ / (1 + ζ) ≤ 3 * ζ := by
      rw [div_le_iff₀ h1pζ_pos]; nlinarith only [hζ0]
    linarith only [h1, h2, h3, h4]
  exact abs_le.mpr ⟨hlo, hup⟩

/-- **Master Sketch Payoff Approximation Theorem (`sketch_payoff_approx`, THEORY.md §4.4)**:
Combines:
1. Startup `π(v)^{-1/2}` approximation error `δ_sqrt ≤ ζ / (1000 √n)`,
2. `b`-segment matrix-exponential stability with `δ_seg ≤ ζ / (1000 b √n)` (`segment_relative_frob_error`),
3. Top-eigenvector anti-concentration `‖vᵀ G‖₂² ≥ k / 48` (with exact `e^{λ_max}` cancellation!),
4. `gram_nuclear_norm_stability` (`≤ ζ`), and
5. `jl_compressedLoss_approx` (`≤ 3 ζ`),
to deduce that simultaneously for EVERY `(x_c, d_c)` with `x_c ≥ 0, d_c ≥ 0`:
`|(regLossMatrix G π σ ε₀ κ x_c d_c * (X_B - Q_t)).trace| ≤ 4 * ζ`! -/
theorem sketch_payoff_approx {n m t k b : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hb : 0 < b)
    (G_dig : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ η ζ δ_sqrt δ_seg : ℝ}
    (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ) (hη : 0 ≤ η)
    (hζ0 : 0 < ζ) (hζ4 : ζ ≤ 1 / 4)
    (hδsq0 : 0 ≤ δ_sqrt) (hδsq_le : δ_sqrt ≤ ζ / (1000 * Real.sqrt (n : ℝ)))
    (hδseg0 : 0 ≤ δ_seg) (hδseg_le : δ_seg ≤ ζ / (1000 * (b : ℝ) * Real.sqrt (n : ℝ)))
    {xs : Fin t → Fin m → ℝ} {ds : Fin t → Fin n → ℝ}
    (hxs : ∀ s e, 0 ≤ xs s e) (hds : ∀ s v, 0 ≤ ds s v)
    (q : Fin n → ℝ) (hq : ∀ v : Fin n, |Real.sqrt (π v) * q v - 1| ≤ δ_sqrt)
    (G : Fin k → Fin n → Bool)
    -- `Yseq` is the unscaled Π-space segment sequence starting at `𝒫 diag(q) G`
    (Yseq : ℕ → Matrix (Fin n) (Fin k) ℝ)
    (hY0 : Yseq 0 = piProj π * (Matrix.diagonal q * radMatrix G))
    (hYstep : ∀ s < b,
      piFrobNorm π (Yseq (s + 1) -
        (piInvSqrt π * NormedSpace.exp ((1 / (b : ℝ)) • mmwuExpMatU G_dig π σ ε₀ κ η xs ds) * piSqrt π) *
          Yseq s) ≤ δ_seg * piFrobNorm π (Yseq s))
    -- Top eigenvector of `C_t` in `U` (exists since `n ≥ 2` ⇒ `dim U ≥ 1`)
    (lamMax : ℝ) (hlam0 : 0 ≤ lamMax)
    (hC_le_lam : (lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) -
      mmwuExpMatU G_dig π σ ε₀ κ η xs ds).PosSemidef)
    (vTop : Fin n → ℝ) (hv_unit : ∑ i : Fin n, (vTop i) ^ 2 = 1)
    (hv_U : projU π *ᵥ vTop = vTop)
    (hv_eig : mmwuExpMatU G_dig π σ ε₀ κ η xs ds *ᵥ vTop = lamMax • vTop)
    -- Good Rademacher events (E1: anti-concentration on `vTop`, E2: grounded-form JL)
    (hanti : (k : ℝ) / 48 ≤ ∑ j : Fin k, (radDot vTop (G j)) ^ 2)
    (hjl_pair : ∀ u v : Fin n,
      let Bstar := NormedSpace.exp (mmwuExpMatU G_dig π σ ε₀ κ η xs ds) * projU π
      let x : Fin n → Fin n → ℝ := fun a i => (piInvSqrt π * Bstar) a i
      |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x u i - x v i) (G j)) ^ 2) -
        sqDist x u v| ≤ ζ * sqDist x u v)
    (hjl_vert : ∀ v : Fin n,
      let Bstar := NormedSpace.exp (mmwuExpMatU G_dig π σ ε₀ κ η xs ds) * projU π
      let x : Fin n → Fin n → ℝ := fun a i => (piInvSqrt π * Bstar) a i
      |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (x v) (G j)) ^ 2) -
        vecNormSq (x v)| ≤ ζ * vecNormSq (x v)) :
    let C := mmwuExpMatU G_dig π σ ε₀ κ η xs ds
    let Bstar := NormedSpace.exp C * projU π
    let Q := (frobSq Bstar)⁻¹ • (Bstar * Bstarᵀ)
    let B_approx := piSqrt π * Yseq b
    let X_B := (frobSq B_approx)⁻¹ • (B_approx * B_approxᵀ)
    0 < frobSq B_approx ∧
    ∀ {x_c : Fin m → ℝ} {d_c : Fin n → ℝ}, (∀ e, 0 ≤ x_c e) → (∀ v, 0 ≤ d_c v) →
      |(regLossMatrix G_dig π σ ε₀ κ x_c d_c * (X_B - Q)).trace| ≤ 4 * ζ := by
  intro C Bstar Q B_approx X_B
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hk_rpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hC_psd : C.PosSemidef := (mmwuExpMatU_bounds G_dig π hσ hε₀ hκ hη hxs hds).1
  have hC_herm : C.IsHermitian := hC_psd.1
  let W : ℕ → Matrix (Fin n) (Fin k) ℝ := fun s => piSqrt π * Yseq s
  let W0_exact : Matrix (Fin n) (Fin k) ℝ := projU π * radMatrix G
  let A_exact : Matrix (Fin n) (Fin k) ℝ := NormedSpace.exp C * W0_exact
  -- Show `W0 = projU π * diag(√π * q) * radMatrix G`, so `frobNorm (W 0 - W0_exact) ≤ δ_sqrt * √(n k)`.
  have hW0_eq : W 0 = projU π * (Matrix.diagonal (fun v => Real.sqrt (π v) * q v) * radMatrix G) := by
    dsimp only [W]
    rw [hY0, ← Matrix.mul_assoc, piSqrt_mul_piProj, Matrix.mul_assoc, ← Matrix.mul_assoc (piSqrt π),
      piSqrt, Matrix.diagonal_mul_diagonal]
  have hW0_diff : frobNorm (W 0 - W0_exact) ≤ δ_sqrt * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
    have h1 : W 0 - W0_exact =
        projU π * (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G) := by
      rw [hW0_eq]
      have hI : W0_exact = projU π * (Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) * radMatrix G) := by
        simp [W0_exact, Matrix.diagonal_one]
      conv_lhs => arg 2; rw [hI]
      rw [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.diagonal_sub]
    have h2 : frobNorm (W 0 - W0_exact) ≤
        frobNorm (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G) := by
      rw [h1]
      have hP_proj := piFrobNorm_piProj_mul_le π
        (piInvSqrt π * (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G))
      unfold piFrobNorm at hP_proj
      rw [← Matrix.mul_assoc, piSqrt_mul_piProj, Matrix.mul_assoc,
        ← Matrix.mul_assoc (piSqrt π), piSqrt_mul_piInvSqrt, Matrix.one_mul] at hP_proj
      simpa [Matrix.mul_assoc, piSqrt_mul_piInvSqrt] using hP_proj
    have hsq : frobSq (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G) ≤
        δ_sqrt ^ 2 * ((n : ℝ) * (k : ℝ)) := by
      unfold frobSq
      have hbound : ∀ i j,
          ((Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G) i j) ^ 2 ≤ δ_sqrt ^ 2 := by
        intro i j
        have hent : (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G) i j =
            (Real.sqrt (π i) * q i - 1) * radSign (G j i) := by
          simp [Matrix.mul_apply, Matrix.diagonal_apply, radMatrix]
        rw [hent, mul_pow]
        have hrad1 : (radSign (G j i)) ^ 2 = 1 := by cases G j i <;> norm_num [radSign]
        rw [hrad1, mul_one, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (Real.sqrt (π i) * q i - 1)]) (hq i)
      calc ∑ i : Fin n, ∑ j : Fin k,
              ((Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G) i j) ^ 2
          ≤ ∑ _i : Fin n, ∑ _j : Fin k, δ_sqrt ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbound i j
        _ = δ_sqrt ^ 2 * ((n : ℝ) * (k : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h3 : frobNorm (Matrix.diagonal (fun v => Real.sqrt (π v) * q v - 1) * radMatrix G) ≤
        δ_sqrt * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
      calc _ = Real.sqrt (frobSq _) := rfl
        _ ≤ Real.sqrt (δ_sqrt ^ 2 * ((n : ℝ) * (k : ℝ))) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (δ_sqrt ^ 2) * Real.sqrt ((n : ℝ) * (k : ℝ)) := Real.sqrt_mul (sq_nonneg _) _
        _ = δ_sqrt * Real.sqrt ((n : ℝ) * (k : ℝ)) := by rw [Real.sqrt_sq hδsq0]
    exact h2.trans h3
  -- Operator norm bound `frobNorm (exp C * Z) ≤ exp lamMax * frobNorm Z`.
  have hexpC_op : ∀ Z : Matrix (Fin n) (Fin k) ℝ,
      frobNorm (NormedSpace.exp C * Z) ≤ Real.exp lamMax * frobNorm Z := by
    intro Z
    let U : Matrix (Fin n) (Fin n) ℝ := hC_herm.eigenvectorUnitary
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
    have hspec : C = U * Matrix.diagonal hC_herm.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hC_herm.spectral_theorem
    have heig_le : ∀ i : Fin n, hC_herm.eigenvalues i ≤ lamMax := by
      have hI : lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) =
          U * Matrix.diagonal (fun _ => lamMax) * star U := by
        have : Matrix.diagonal (fun _ : Fin n => lamMax) = lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      have hdiag : (U * Matrix.diagonal (fun i => lamMax - hC_herm.eigenvalues i) * star U).PosSemidef := by
        have heq : lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) - C =
            U * Matrix.diagonal (fun i => lamMax - hC_herm.eigenvalues i) * star U := by
          rw [hI]; conv_lhs => arg 2; rw [hspec]
          rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
        rwa [← heq]
      have hD := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
        (Unitary.isUnit_coe (U := hC_herm.eigenvectorUnitary))).mp hdiag
      intro i; linarith [Matrix.posSemidef_diagonal_iff.mp hD i]
    have hexp_herm : (NormedSpace.exp C).IsHermitian := (exp_posDef hC_herm).1
    have hU_frob : ∀ M : Matrix (Fin n) (Fin k) ℝ, frobSq (U * M) = frobSq M := by
      intro M
      rw [frobSq_eq_trace_mul_transpose, frobSq_eq_trace_mul_transpose, Matrix.transpose_mul]
      have hUt : Uᵀ = star U := rfl
      rw [hUt]
      calc (U * M * (Mᵀ * star U)).trace = (U * (M * Mᵀ * star U)).trace := by simp only [Matrix.mul_assoc]
        _ = (M * Mᵀ * star U * U).trace := Matrix.trace_mul_comm _ _
        _ = (M * Mᵀ).trace := by
          rw [Matrix.mul_assoc (M * Mᵀ), Unitary.coe_star_mul_self, Matrix.mul_one]
    have hsq : frobSq (NormedSpace.exp C * Z) ≤ (Real.exp lamMax) ^ 2 * frobSq Z := by
      have hEZ : NormedSpace.exp C * Z =
          U * (Matrix.diagonal (fun i => Real.exp (hC_herm.eigenvalues i)) * (star U * Z)) := by
        rw [exp_isHermitian_spectral hC_herm]; simp only [U, Matrix.mul_assoc]
      have hUs : frobSq (star U * Z) = frobSq Z := by
        rw [← hU_frob (star U * Z), ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      rw [hEZ, hU_frob, ← hUs]
      unfold frobSq; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _; rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      have hent : (Matrix.diagonal (fun r => Real.exp (hC_herm.eigenvalues r)) * (star U * Z)) i j =
          Real.exp (hC_herm.eigenvalues i) * (star U * Z) i j := by
        simp [Matrix.mul_apply, Matrix.diagonal_apply]
      rw [hent, mul_pow]
      have he : Real.exp (hC_herm.eigenvalues i) ≤ Real.exp lamMax := Real.exp_le_exp.mpr (heig_le i)
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [Real.exp_pos (hC_herm.eigenvalues i)]) he) (sq_nonneg _)
    calc frobNorm (NormedSpace.exp C * Z) = Real.sqrt (frobSq (NormedSpace.exp C * Z)) := rfl
      _ ≤ Real.sqrt ((Real.exp lamMax) ^ 2 * frobSq Z) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((Real.exp lamMax) ^ 2) * Real.sqrt (frobSq Z) := Real.sqrt_mul (sq_nonneg _) _
      _ = Real.exp lamMax * frobNorm Z := by rw [Real.sqrt_sq (le_of_lt (Real.exp_pos _))]; rfl
  -- Lower bound `frobNorm A_exact ≥ exp lamMax * √(k / 48)` using top eigenvector `vTop`!
  have hexpC_vTop : NormedSpace.exp C *ᵥ vTop = Real.exp lamMax • vTop :=
    exp_mulVec_of_eig hC_herm hv_eig
  have hA_exact_lo : Real.exp lamMax * Real.sqrt ((k : ℝ) / 48) ≤ frobNorm A_exact := by
    -- By Cauchy-Schwarz, `∑_j (vTopᵀ A_exact_j)² ≤ (∑_i vTop_i²) * frobSq A_exact = frobSq A_exact`.
    have hcol : ∀ j : Fin k, (vTop ⬝ᵥ fun i => A_exact i j) = Real.exp lamMax * radDot vTop (G j) := by
      intro j
      have hsym : (NormedSpace.exp C).IsSymm := Matrix.isHermitian_iff_isSymm.mp (exp_posDef hC_herm).1
      have h1 : (vTop ⬝ᵥ fun i => A_exact i j) =
          (NormedSpace.exp C *ᵥ vTop) ⬝ᵥ (fun i => W0_exact i j) := by
        simp only [A_exact, dotProduct, Matrix.mul_apply, Matrix.mulVec]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        have hEntry : NormedSpace.exp C i l = NormedSpace.exp C l i :=
          congr_fun (congr_fun hsym.eq l) i
        rw [hEntry]; ring
      have h2 : vTop ⬝ᵥ (fun i => W0_exact i j) = radDot vTop (G j) := by
        have hPsym : (projU π).IsSymm := projU_isSymm π
        have hdot : vTop ⬝ᵥ (fun i => W0_exact i j) = (projU π *ᵥ vTop) ⬝ᵥ (fun i => radMatrix G i j) := by
          simp only [W0_exact, dotProduct, Matrix.mul_apply, Matrix.mulVec]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          have hEntry : projU π i l = projU π l i := congr_fun (congr_fun hPsym.eq l) i
          rw [hEntry]; ring
        rw [hdot, hv_U]
        simp [dotProduct, radDot, radMatrix]
      rw [h1, hexpC_vTop, smul_dotProduct, smul_eq_mul, h2]
    have hsq : (Real.exp lamMax) ^ 2 * ((k : ℝ) / 48) ≤ frobSq A_exact := by
      have hcs : ∀ j : Fin k, (vTop ⬝ᵥ fun i => A_exact i j) ^ 2 ≤ ∑ i : Fin n, (A_exact i j) ^ 2 := by
        intro j
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) vTop (fun i => A_exact i j)
        rw [hv_unit, one_mul] at h
        exact h
      calc (Real.exp lamMax) ^ 2 * ((k : ℝ) / 48)
          ≤ (Real.exp lamMax) ^ 2 * ∑ j : Fin k, (radDot vTop (G j)) ^ 2 :=
            mul_le_mul_of_nonneg_left hanti (sq_nonneg _)
        _ = ∑ j : Fin k, (vTop ⬝ᵥ fun i => A_exact i j) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [hcol j, mul_pow]
        _ ≤ ∑ j : Fin k, ∑ i : Fin n, (A_exact i j) ^ 2 :=
            Finset.sum_le_sum fun j _ => hcs j
        _ = frobSq A_exact := Finset.sum_comm
    calc Real.exp lamMax * Real.sqrt ((k : ℝ) / 48)
        = Real.sqrt ((Real.exp lamMax) ^ 2) * Real.sqrt ((k : ℝ) / 48) := by
          rw [Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
      _ = Real.sqrt ((Real.exp lamMax) ^ 2 * ((k : ℝ) / 48)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ ≤ Real.sqrt (frobSq A_exact) := Real.sqrt_le_sqrt hsq
  -- Startup perturbation bound: `frobNorm (exp C * W 0 - A_exact) ≤ (ζ / 16) * frobNorm A_exact`.
  have hA_exact_pos : 0 < frobNorm A_exact :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))) hA_exact_lo
  have hstart_err : frobNorm (NormedSpace.exp C * W 0 - A_exact) ≤ (ζ / 16) * frobNorm A_exact := by
    have h1 : frobNorm (NormedSpace.exp C * W 0 - A_exact) =
        frobNorm (NormedSpace.exp C * (W 0 - W0_exact)) := by
      simp only [A_exact, Matrix.mul_sub]
    rw [h1]
    have h2 : frobNorm (NormedSpace.exp C * (W 0 - W0_exact)) ≤
        Real.exp lamMax * (δ_sqrt * Real.sqrt ((n : ℝ) * (k : ℝ))) :=
      (hexpC_op _).trans (mul_le_mul_of_nonneg_left hW0_diff (le_of_lt (Real.exp_pos _)))
    have h3 : Real.sqrt ((n : ℝ) * (k : ℝ)) = Real.sqrt (48 * (n : ℝ)) * Real.sqrt ((k : ℝ) / 48) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have h48 : Real.sqrt (48 * (n : ℝ)) ≤ 7 * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 48 ≤ 7 := by
        have : (48 : ℝ) ≤ 7 ^ 2 := by norm_num
        simpa using Real.sqrt_le_sqrt this
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_rpos)
    have hcoef : δ_sqrt * Real.sqrt (48 * (n : ℝ)) ≤ ζ / 16 := by
      calc δ_sqrt * Real.sqrt (48 * (n : ℝ))
          ≤ (ζ / (1000 * Real.sqrt (n : ℝ))) * (7 * Real.sqrt (n : ℝ)) :=
            mul_le_mul hδsq_le h48 (Real.sqrt_nonneg _) (by positivity)
        _ = (7 / 1000 : ℝ) * ζ := by field_simp [hsn_ne]
        _ ≤ ζ / 16 := by linarith only [hζ0]
    calc frobNorm (NormedSpace.exp C * (W 0 - W0_exact))
        ≤ Real.exp lamMax * (δ_sqrt * (Real.sqrt (48 * (n : ℝ)) * Real.sqrt ((k : ℝ) / 48))) := by
          rwa [h3] at h2
      _ = (δ_sqrt * Real.sqrt (48 * (n : ℝ))) * (Real.exp lamMax * Real.sqrt ((k : ℝ) / 48)) := by ring
      _ ≤ (ζ / 16) * frobNorm A_exact :=
          mul_le_mul hcoef hA_exact_lo (by positivity) (by positivity)
  -- Segment error bound via `segment_relative_frob_error` applied to `W`:
  have hW_step : ∀ s < b,
      frobNorm (W (s + 1) - NormedSpace.exp ((1 / (b : ℝ)) • C) * W s) ≤ δ_seg * frobNorm (W s) := by
    intro s hs
    have h := hYstep s hs
    unfold piFrobNorm at h
    rw [Matrix.mul_sub] at h
    have hconj_e : piSqrt π * (piInvSqrt π * NormedSpace.exp ((1 / (b : ℝ)) • C) * piSqrt π * Yseq s) =
        NormedSpace.exp ((1 / (b : ℝ)) • C) * W s := by
      dsimp only [W]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, piSqrt_mul_piInvSqrt,
        Matrix.one_mul, Matrix.mul_assoc]
    rwa [hconj_e] at h
  -- Verify `hanti_W` for `segment_relative_frob_error`:
  have hW0_norm_le : frobNorm (W 0) ≤ (1 + δ_sqrt) * Real.sqrt ((n : ℝ) * (k : ℝ)) := by
    have htri := frobNorm_add_le W0_exact (W 0 - W0_exact)
    have heq : W0_exact + (W 0 - W0_exact) = W 0 := by abel
    rw [heq] at htri
    have hW0e : frobNorm W0_exact ≤ Real.sqrt ((n : ℝ) * (k : ℝ)) := by
      have hP := piFrobNorm_piProj_mul_le π (piInvSqrt π * radMatrix G)
      unfold piFrobNorm at hP
      rw [← Matrix.mul_assoc, piSqrt_mul_piProj, Matrix.mul_assoc,
        ← Matrix.mul_assoc (piSqrt π), piSqrt_mul_piInvSqrt, Matrix.one_mul] at hP
      have hG : frobNorm (radMatrix G) = Real.sqrt ((n : ℝ) * (k : ℝ)) := by
        unfold frobNorm; rw [frobSq_radMatrix]
      simpa [W0_exact, hG, Matrix.mul_assoc, piSqrt_mul_piInvSqrt] using hP
    linarith
  have hexpW0_lo : (1 - ζ / 16) * frobNorm A_exact ≤ frobNorm (NormedSpace.exp C * W 0) := by
    have h := (abs_le.mp (abs_frobNorm_sub_le (NormedSpace.exp C * W 0) A_exact)).1
    linarith
  have hseg_err : frobNorm (W b - NormedSpace.exp C * W 0) ≤ (ζ / 8) * frobNorm A_exact := by
    -- Direct application of `segment_exp_stability` to avoid any factor slack!
    have hstab := segment_exp_stability hC_psd hlam0 hδseg0 hC_le_lam hb W hW_step
    have hb_rpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hbδ_le : (b : ℝ) * δ_seg ≤ ζ / (1000 * Real.sqrt (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hδseg_le (le_of_lt hb_rpos)
      refine hmul.trans_eq ?_; field_simp [ne_of_gt hb_rpos]
    have hsn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      simpa using Real.sqrt_le_sqrt this
    have hbδ1 : (b : ℝ) * δ_seg ≤ 1 / 1000 := by
      refine hbδ_le.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hexp_bδ : Real.exp ((b : ℝ) * δ_seg) ≤ 2 := by
      have h1 : Real.exp ((b : ℝ) * δ_seg) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact h1.trans h2
    have hδsq_1 : δ_sqrt ≤ 1 := by
      refine hδsq_le.trans ?_
      rw [div_le_one (by positivity)]; nlinarith
    have h48 : Real.sqrt (48 * (n : ℝ)) ≤ 7 * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 48 ≤ 7 := by
        have : (48 : ℝ) ≤ 7 ^ 2 := by norm_num
        simpa using Real.sqrt_le_sqrt this
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have h3 : Real.sqrt ((n : ℝ) * (k : ℝ)) = Real.sqrt (48 * (n : ℝ)) * Real.sqrt ((k : ℝ) / 48) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_rpos)
    calc frobNorm (W b - NormedSpace.exp C * W 0)
        ≤ (b : ℝ) * δ_seg * Real.exp (lamMax + (b : ℝ) * δ_seg) * frobNorm (W 0) := hstab
      _ ≤ (b : ℝ) * δ_seg * (Real.exp lamMax * Real.exp ((b : ℝ) * δ_seg)) *
            ((1 + δ_sqrt) * (Real.sqrt (48 * (n : ℝ)) * Real.sqrt ((k : ℝ) / 48))) := by
          rw [Real.exp_add]
          exact mul_le_mul_of_nonneg_left (by rwa [h3] at hW0_norm_le) (by positivity)
      _ = ((b : ℝ) * δ_seg * Real.exp ((b : ℝ) * δ_seg) * (1 + δ_sqrt) * Real.sqrt (48 * (n : ℝ))) *
            (Real.exp lamMax * Real.sqrt ((k : ℝ) / 48)) := by ring
      _ ≤ ((ζ / (1000 * Real.sqrt (n : ℝ))) * 2 * 2 * (7 * Real.sqrt (n : ℝ))) * frobNorm A_exact := by
          apply mul_le_mul _ hA_exact_lo (by positivity) (by positivity)
          have h1 : (b : ℝ) * δ_seg * Real.exp ((b : ℝ) * δ_seg) ≤ (ζ / (1000 * Real.sqrt (n : ℝ))) * 2 :=
            mul_le_mul hbδ_le hexp_bδ (le_of_lt (Real.exp_pos _)) (by positivity)
          have h2 : (b : ℝ) * δ_seg * Real.exp ((b : ℝ) * δ_seg) * (1 + δ_sqrt) ≤
              (ζ / (1000 * Real.sqrt (n : ℝ))) * 2 * 2 :=
            mul_le_mul h1 (by linarith) (by positivity) (by positivity)
          exact mul_le_mul h2 h48 (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (ζ / 8) * frobNorm A_exact := by
          have hsimp : (ζ / (1000 * Real.sqrt (n : ℝ))) * 2 * 2 * (7 * Real.sqrt (n : ℝ)) =
              (28 / 1000 : ℝ) * ζ := by field_simp [hsn_ne]; ring
          rw [hsimp]
          exact mul_le_mul_of_nonneg_right (by linarith) (frobNorm_nonneg _)
  -- Combined Frobenius error: `frobNorm (B_approx - A_exact) ≤ (ζ / 4) * frobNorm A_exact`!
  have htot_frob : frobNorm (B_approx - A_exact) ≤ (ζ / 4) * frobNorm A_exact := by
    have htri := frobNorm_sub_le (W b) (NormedSpace.exp C * W 0) A_exact
    have hadd : (ζ / 8) * frobNorm A_exact + (ζ / 16) * frobNorm A_exact ≤ (ζ / 4) * frobNorm A_exact := by
      nlinarith only [hζ0, hA_exact_pos]
    change frobNorm (W b - A_exact) ≤ _
    linarith only [htri, hseg_err, hstart_err, hadd]
  have hB_approx_pos : 0 < frobSq B_approx := by
    have h1 := (abs_le.mp (abs_frobNorm_sub_le B_approx A_exact)).1
    have hpos : 0 < frobNorm B_approx := by nlinarith only [h1, htot_frob, hζ4, hA_exact_pos]
    rw [← frobNorm_sq]; exact sq_pos_of_pos hpos
  -- Show `frobSq Bstar > 0` (from `vTop ∈ U`) and `projU π * Bstar = Bstar`.
  have hBstar_proj : projU π * Bstar = Bstar := by
    have hPC := projU_mul_mmwuExpMatU G_dig π σ ε₀ κ η xs ds
    have hcomm : projU π * NormedSpace.exp C = NormedSpace.exp C * projU π :=
      exp_comm_of_comm hC_herm (hPC.1.trans hPC.2.symm)
    dsimp only [Bstar]
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, projU_mul_self]
  have hBstar_pos : 0 < frobSq Bstar := by
    have h1 : Bstar *ᵥ vTop = Real.exp lamMax • vTop := by
      dsimp only [Bstar]
      rw [← Matrix.mulVec_mulVec, hv_U, hexpC_vTop]
    have hne : Bstar ≠ 0 := by
      intro h0; rw [h0, Matrix.zero_mulVec] at h1
      have hnorm : ∑ i : Fin n, ((Real.exp lamMax • vTop) i) ^ 2 = (Real.exp lamMax) ^ 2 := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hv_unit, mul_one]
      have h0' : ∑ i : Fin n, ((Real.exp lamMax • vTop) i) ^ 2 = 0 := by
        rw [← h1]; simp
      have : 0 < (Real.exp lamMax) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
      linarith only [hnorm, h0', this]
    have hex : ∃ i j : Fin n, Bstar i j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Matrix.ext hall)
    obtain ⟨i, j, hij⟩ := hex
    exact Finset.sum_pos' (fun r _ => Finset.sum_nonneg fun c _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun c _ => sq_nonneg _)
        ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hij⟩⟩
  refine ⟨hB_approx_pos, ?_⟩
  intro x_c d_c hxc hdc
  set M_reg := regLossMatrix G_dig π σ ε₀ κ x_c d_c
  let X_A := (frobSq A_exact)⁻¹ • (A_exact * A_exactᵀ)
  -- 1. Stability term `|(M_reg * (X_B - X_A)).trace| ≤ ζ` from `gram_nuclear_norm_stability`.
  have hM_norm : ((1 : Matrix (Fin n) (Fin n) ℝ) - M_reg * M_reg).PosSemidef := by
    have hM_psd := regLossMatrix_posSemidef G_dig π hσ hε₀ hκ hxc hdc
    have h1mM : ((1 : Matrix (Fin n) (Fin n) ℝ) - M_reg).PosSemidef := by
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) - M_reg =
          ((1 : Matrix (Fin n) (Fin n) ℝ) - projU π) + (projU π - M_reg) := by abel
      rw [h1]
      exact (one_sub_projU_posSemidef π).add (regLossMatrix_le_projU G_dig π hσ hε₀ hκ hxc hdc)
    exact one_sub_sq_posSemidef_of_bounds hM_psd.1
      (Matrix.PosSemidef.one.add hM_psd) h1mM
  have hstab_M : |(M_reg * (X_B - X_A)).trace| ≤ ζ := by
    have hgn := (gram_nuclear_norm_stability (η := ζ / 4) (by linarith) (by linarith)
      hA_exact_pos htot_frob).1 M_reg (regLossMatrix_posSemidef G_dig π hσ hε₀ hκ hxc hdc).1 hM_norm
    linarith
  -- 2. JL term `|(M_reg * (X_A - Q)).trace| ≤ 3 * ζ` from `jl_compressedLoss_approx`.
  have hA_eq_BstarG : A_exact = Bstar * radMatrix G := by
    simp only [A_exact, Bstar, W0_exact, Matrix.mul_assoc]
  have hjl_M : |(M_reg * (X_A - Q)).trace| ≤ 3 * ζ := by
    have h := (jl_compressedLoss_approx G_dig π hσ hε₀ hκ hζ0 hζ4 hBstar_pos hBstar_proj
      hk G hjl_pair hjl_vert hxc hdc).2
    simpa only [X_A, hA_eq_BstarG] using h
  -- 3. Triangle inequality: `≤ ζ + 3 * ζ = 4 * ζ`!
  have hsplit : (M_reg * (X_B - Q)).trace =
      (M_reg * (X_B - X_A)).trace + (M_reg * (X_A - Q)).trace := by
    have : X_B - Q = (X_B - X_A) + (X_A - Q) := by abel
    rw [this, Matrix.mul_add, Matrix.trace_add]
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

/-- Existence of a top eigenvector `vTop ∈ U` of any PSD matrix `C` satisfying `P_U C = C`
whenever `n ≥ 2`. -/
theorem exists_top_eigenvector_in_U {n : ℕ} (hn : 2 ≤ n) (π : ProbMeasure n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC_psd : C.PosSemidef) (hC_proj : projU π * C = C) :
    ∃ (lamMax : ℝ) (vTop : Fin n → ℝ),
      0 ≤ lamMax ∧
      (lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) - C).PosSemidef ∧
      (∑ i : Fin n, (vTop i) ^ 2 = 1) ∧
      projU π *ᵥ vTop = vTop ∧
      C *ᵥ vTop = lamMax • vTop := by
  have hC_herm : C.IsHermitian := hC_psd.1
  let U : Matrix (Fin n) (Fin n) ℝ := hC_herm.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hspec : C = U * Matrix.diagonal hC_herm.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hC_herm.spectral_theorem
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨iStar, _, hiMax⟩ := Finset.exists_max_image Finset.univ hC_herm.eigenvalues hne
  let lamMax : ℝ := hC_herm.eigenvalues iStar
  have hlam0 : 0 ≤ lamMax := hC_psd.eigenvalues_nonneg iStar
  have hC_le : (lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) - C).PosSemidef := by
    have hI : lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) =
        U * Matrix.diagonal (fun _ => lamMax) * star U := by
      have : Matrix.diagonal (fun _ : Fin n => lamMax) = lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have heq : lamMax • (1 : Matrix (Fin n) (Fin n) ℝ) - C =
        U * Matrix.diagonal (fun i => lamMax - hC_herm.eigenvalues i) * star U := by
      rw [hI]; conv_lhs => arg 2; rw [hspec]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rw [heq]
    refine (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := hC_herm.eigenvectorUnitary))).mpr ?_
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; linarith [hiMax i (Finset.mem_univ i)]
  by_cases hlam_pos : 0 < lamMax
  · -- Top eigenvector is column `iStar` of `U`.
    let vTop : Fin n → ℝ := fun r => U r iStar
    have hv_unit : ∑ r : Fin n, (vTop r) ^ 2 = 1 := by
      have h := congr_fun (congr_fun hUsU iStar) iStar
      simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq] at h
      simpa [vTop, sq] using h
    have hv_eig : C *ᵥ vTop = lamMax • vTop := by
      have hUs_v : star U *ᵥ vTop = Pi.single iStar (1 : ℝ) := by
        ext j
        have h := congr_fun (congr_fun hUsU j) iStar
        simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at h
        simp only [Matrix.mulVec, dotProduct, Matrix.star_apply, star_trivial, vTop, Pi.single_apply]
        simpa [eq_comm] using h
      calc C *ᵥ vTop
          = U *ᵥ (Matrix.diagonal hC_herm.eigenvalues *ᵥ (star U *ᵥ vTop)) := by
            conv_lhs => rw [hspec]
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = U *ᵥ (Matrix.diagonal hC_herm.eigenvalues *ᵥ Pi.single iStar (1 : ℝ)) := by rw [hUs_v]
        _ = U *ᵥ (lamMax • Pi.single iStar (1 : ℝ)) := by
            congr 1; ext j
            by_cases hj : j = iStar
            · subst hj; simp [lamMax]
            · simp [hj]
        _ = lamMax • (U *ᵥ Pi.single iStar (1 : ℝ)) := Matrix.mulVec_smul _ _ _
        _ = lamMax • vTop := by
            congr 1; ext r
            simp [Matrix.mulVec, dotProduct, vTop, Pi.single_apply]
    have hv_U : projU π *ᵥ vTop = vTop := by
      have h1 : lamMax • (projU π *ᵥ vTop) = lamMax • vTop := by
        calc lamMax • (projU π *ᵥ vTop)
            = projU π *ᵥ (lamMax • vTop) := (Matrix.mulVec_smul _ _ _).symm
          _ = projU π *ᵥ (C *ᵥ vTop) := by rw [hv_eig]
          _ = (projU π * C) *ᵥ vTop := Matrix.mulVec_mulVec _ _ _
          _ = C *ᵥ vTop := by rw [hC_proj]
          _ = lamMax • vTop := hv_eig
      exact smul_right_injective (Fin n → ℝ) (ne_of_gt hlam_pos) h1
    exact ⟨lamMax, vTop, hlam0, hC_le, hv_unit, hv_U, hv_eig⟩
  · -- `lamMax = 0`, so `C = 0`; build an explicit unit vector `vTop ∈ U` supported on `{0, 1}`.
    have hlam_eq0 : lamMax = 0 := le_antisymm (not_lt.mp hlam_pos) hlam0
    have hC_eq0 : C = 0 := by
      have hall0 : hC_herm.eigenvalues = 0 := by
        ext i
        have hle : hC_herm.eigenvalues i ≤ 0 := by
          have := hiMax i (Finset.mem_univ i); linarith only [this, hlam_eq0]
        exact le_antisymm hle (hC_psd.eigenvalues_nonneg i)
      rw [hspec, hall0]; simp
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    let s := Real.sqrt (π i0 + π i1)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (add_pos (π.pos i0) (π.pos i1))
    let vTop : Fin n → ℝ := fun r =>
      if r = i0 then Real.sqrt (π i1) / s
      else if r = i1 then -Real.sqrt (π i0) / s
      else 0
    have hv_unit : ∑ r : Fin n, (vTop r) ^ 2 = 1 := by
      have hsum : ∑ r : Fin n, (vTop r) ^ 2 = (vTop i0) ^ 2 + (vTop i1) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin n)))]
        · rw [Finset.sum_pair hi01]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [vTop, hr.1, hr.2]
      rw [hsum]
      simp only [vTop, ↓reduceIte, Ne.symm hi01]
      rw [div_pow, div_pow, neg_sq, Real.sq_sqrt (le_of_lt (π.pos i1)),
        Real.sq_sqrt (le_of_lt (π.pos i0)), ← add_div, Real.sq_sqrt (le_of_lt (add_pos (π.pos i0) (π.pos i1)))]
      have hne0 : π i0 + π i1 ≠ 0 := ne_of_gt (add_pos (π.pos i0) (π.pos i1))
      rw [add_comm, div_self hne0]
    have hv_orth : ∑ r : Fin n, Real.sqrt (π r) * vTop r = 0 := by
      have hsum : ∑ r : Fin n, Real.sqrt (π r) * vTop r =
          Real.sqrt (π i0) * vTop i0 + Real.sqrt (π i1) * vTop i1 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin n)))]
        · rw [Finset.sum_pair hi01]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [vTop, hr.1, hr.2]
      rw [hsum]
      simp only [vTop, ↓reduceIte, Ne.symm hi01]
      ring
    have hv_U : projU π *ᵥ vTop = vTop := by
      ext r
      rw [projU, Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
      have hpull : ∑ j : Fin n, Real.sqrt (π r) * Real.sqrt (π j) * vTop j =
          Real.sqrt (π r) * ∑ j : Fin n, Real.sqrt (π j) * vTop j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hpull, hv_orth, mul_zero, sub_zero]
    exact ⟨lamMax, vTop, hlam0, hC_le, hv_unit, hv_U, by rw [hC_eq0, hlam_eq0]; simp⟩

/-- Combined Rademacher failure probability for anti-concentration on `vTop` PLUS all-pairs
grounded-form JL on `x`: at most `5 n² exp(-k ζ² / 100)`. -/
theorem rademacher_sketch_good_prob {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (vTop : Fin n → ℝ) (hv_unit : ∑ i : Fin n, (vTop i) ^ 2 = 1)
    (x : Fin n → Fin n → ℝ) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    radMatProb (k := k) (d := n)
      (fun G =>
        (∑ j : Fin k, (radDot vTop (G j)) ^ 2) < (k : ℝ) / 48 ∨
        (∃ u v : Fin n,
          ζ * sqDist x u v <
            |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x u i - x v i) (G j)) ^ 2) -
              sqDist x u v|) ∨
        (∃ v : Fin n,
          ζ * vecNormSq (x v) <
            |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (x v) (G j)) ^ 2) -
              vecNormSq (x v)|)) ≤
      5 * (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 100) := by
  let A : Finset (Fin k → Fin n → Bool) := Finset.univ.filter fun G =>
    (∑ j : Fin k, (radDot vTop (G j)) ^ 2) < (k : ℝ) / 48
  let B : Finset (Fin k → Fin n → Bool) := Finset.univ.filter fun G =>
    (∃ u v : Fin n,
      ζ * sqDist x u v <
        |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x u i - x v i) (G j)) ^ 2) -
          sqDist x u v|) ∨
    (∃ v : Fin n,
      ζ * vecNormSq (x v) <
        |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (x v) (G j)) ^ 2) -
          vecNormSq (x v)|)
  let badE : Finset (Fin k → Fin n → Bool) := Finset.univ.filter fun G =>
    (∑ j : Fin k, (radDot vTop (G j)) ^ 2) < (k : ℝ) / 48 ∨
    (∃ u v : Fin n,
      ζ * sqDist x u v <
        |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (fun i => x u i - x v i) (G j)) ^ 2) -
          sqDist x u v|) ∨
    (∃ v : Fin n,
      ζ * vecNormSq (x v) <
        |(1 / (k : ℝ)) * (∑ j : Fin k, (radDot (x v) (G j)) ^ 2) -
          vecNormSq (x v)|)
  have hsub : badE ⊆ A ∪ B := by
    intro G hG
    simp only [badE, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hG
  have hcard : (badE.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  unfold radMatProb
  have hden_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ k := by positivity
  have h1 : (A.card : ℝ) / ((2 : ℝ) ^ n) ^ k ≤ Real.exp (-(k : ℝ) / 100) :=
    rademacher_anticoncentration hv_unit
  have h2 : (B.card : ℝ) / ((2 : ℝ) ^ n) ^ k ≤ 4 * (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8) :=
    rademacher_jl_grounded_forms hn hk x hζ0 hζ1
  have hζsq : ζ ^ 2 ≤ 1 := by nlinarith
  have he1 : Real.exp (-(k : ℝ) / 100) ≤ Real.exp (-(k : ℝ) * ζ ^ 2 / 100) := by
    apply Real.exp_le_exp.mpr
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have he2 : Real.exp (-(k : ℝ) * ζ ^ 2 / 8) ≤ Real.exp (-(k : ℝ) * ζ ^ 2 / 100) := by
    apply Real.exp_le_exp.mpr
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hzs : 0 ≤ ζ ^ 2 := sq_nonneg ζ
    nlinarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  calc (badE.card : ℝ) / ((2 : ℝ) ^ n) ^ k
      ≤ ((A.card : ℝ) + (B.card : ℝ)) / ((2 : ℝ) ^ n) ^ k := div_le_div_of_nonneg_right hcard hden_nn
    _ = (A.card : ℝ) / ((2 : ℝ) ^ n) ^ k + (B.card : ℝ) / ((2 : ℝ) ^ n) ^ k := add_div _ _ _
    _ ≤ Real.exp (-(k : ℝ) / 100) + 4 * (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 8) := add_le_add h1 h2
    _ ≤ (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 100) +
        4 * (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 100) := by
        apply add_le_add
        · calc Real.exp (-(k : ℝ) / 100) ≤ Real.exp (-(k : ℝ) * ζ ^ 2 / 100) := he1
            _ ≤ (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 100) :=
                le_mul_of_one_le_left (le_of_lt (Real.exp_pos _)) hn1
        · exact mul_le_mul_of_nonneg_left he2 (by positivity)
    _ = 5 * (n : ℝ) ^ 2 * Real.exp (-(k : ℝ) * ζ ^ 2 / 100) := by ring

/-- Exact payoff identity bridging Π-space normalized embedding `fHat = Y / ‖Y‖_Π` (for centered `Y`)
to `U`-space `regLossMatrix * X_B`. -/
theorem piSpace_payoff_eq_regLoss {n m k : ℕ}
    (G : Formalgo.Algorithms.DirectedSpectralCuts.Math.Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x_c : Fin m → ℝ) (d_c : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin k) ℝ) (hY_cen : piProj π * Y = Y)
    (hY_pos : 0 < piFrobSq π Y) :
    let B := piSqrt π * Y
    let X_B := (frobSq B)⁻¹ • (B * Bᵀ)
    let fHat : Fin n → Fin k → ℝ := fun v j => Y v j / piFrobNorm π Y
    (compressedLoss G π σ ε₀ κ x_c d_c * gramMatrix fHat).trace =
      (regLossMatrix G π σ ε₀ κ x_c d_c * X_B).trace := by
  intro B X_B fHat
  have hB_pos : 0 < frobSq B := hY_pos
  have hPB : projU π * B = B := by
    dsimp only [B]
    rw [← Matrix.mul_assoc, ← piSqrt_mul_piProj, Matrix.mul_assoc, hY_cen]
  have hBtP : Bᵀ * projU π = Bᵀ := by
    have := congrArg Matrix.transpose hPB
    rw [Matrix.transpose_mul, (projU_isSymm π).eq] at this; exact this
  have hgram : gramMatrix fHat = piInvSqrt π * X_B * piInvSqrt π := by
    ext u v
    rw [piInvSqrt, diag_mul_mul_diag_apply]
    simp only [gramMatrix, Matrix.of_apply, fHat, X_B, Matrix.smul_apply, smul_eq_mul,
      B, piSqrt, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    have hinv : ∀ w : Fin n, (Real.sqrt (π w))⁻¹ * Real.sqrt (π w) = 1 :=
      fun w => inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (π.pos w)))
    have hsum_eq : ∑ j : Fin k,
        (∑ r : Fin n, (if u = r then Real.sqrt (π u) else 0) * Y r j) *
        (∑ r : Fin n, (if v = r then Real.sqrt (π v) else 0) * Y r j) =
        Real.sqrt (π u) * Real.sqrt (π v) * ∑ j : Fin k, Y u j * Y v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_eq_single u (fun r _ hr => by simp [Ne.symm hr])
          (fun h => absurd (Finset.mem_univ u) h),
          Finset.sum_eq_single v (fun r _ hr => by simp [Ne.symm hr])
          (fun h => absurd (Finset.mem_univ v) h)]
      simp only [↓reduceIte]; ring
    rw [hsum_eq]
    have hLHS : ∑ j : Fin k, Y u j / piFrobNorm π Y * (Y v j / piFrobNorm π Y) =
        (frobSq (piSqrt π * Y))⁻¹ * ∑ j : Fin k, Y u j * Y v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      have hsq : (piFrobNorm π Y) ^ 2 = frobSq (piSqrt π * Y) := frobNorm_sq _
      have hne : piFrobNorm π Y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB_pos)
      rw [← hsq]; field_simp [hne]
    rw [hLHS]
    have hpiSq : Matrix.diagonal (fun v => Real.sqrt (π v)) = piSqrt π := rfl
    rw [hpiSq]
    calc (frobSq (piSqrt π * Y))⁻¹ * ∑ j : Fin k, Y u j * Y v j
        = ((Real.sqrt (π u))⁻¹ * Real.sqrt (π u)) *
          ((Real.sqrt (π v))⁻¹ * Real.sqrt (π v)) *
          ((frobSq (piSqrt π * Y))⁻¹ * ∑ j : Fin k, Y u j * Y v j) := by
          rw [hinv u, hinv v, one_mul, one_mul]
      _ = (Real.sqrt (π u))⁻¹ *
          ((frobSq (piSqrt π * Y))⁻¹ *
            (Real.sqrt (π u) * Real.sqrt (π v) * ∑ j : Fin k, Y u j * Y v j)) *
          (Real.sqrt (π v))⁻¹ := by ring
  rw [hgram]
  unfold regLossMatrix rawLossMatrix
  have hPXB : projU π * X_B * projU π = X_B := by
    simp only [X_B, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← Matrix.mul_assoc, hPB, Matrix.mul_assoc, hBtP]
  calc (compressedLoss G π σ ε₀ κ x_c d_c * (piInvSqrt π * X_B * piInvSqrt π)).trace
      = ((compressedLoss G π σ ε₀ κ x_c d_c * (piInvSqrt π * X_B)) * piInvSqrt π).trace := by
        simp only [Matrix.mul_assoc]
    _ = (piInvSqrt π * (compressedLoss G π σ ε₀ κ x_c d_c * (piInvSqrt π * X_B))).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((piInvSqrt π * compressedLoss G π σ ε₀ κ x_c d_c * piInvSqrt π) * X_B).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((piInvSqrt π * compressedLoss G π σ ε₀ κ x_c d_c * piInvSqrt π) *
          (projU π * X_B * projU π)).trace := by
        rw [hPXB]
    _ = (((piInvSqrt π * compressedLoss G π σ ε₀ κ x_c d_c * piInvSqrt π) *
          (projU π * X_B)) * projU π).trace := by
        simp only [Matrix.mul_assoc]
    _ = (projU π * ((piInvSqrt π * compressedLoss G π σ ε₀ κ x_c d_c * piInvSqrt π) *
          (projU π * X_B))).trace :=
        Matrix.trace_mul_comm _ _
    _ = (projU π * (piInvSqrt π * compressedLoss G π σ ε₀ κ x_c d_c * piInvSqrt π) *
          projU π * X_B).trace := by
        simp only [Matrix.mul_assoc]

end BlockFlow.Word.DirectedSpectral
