import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.Optimization
import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Math.SDDRefinement

set_option linter.all false

/-!
# Regularized Quadratic Losses, QOL Oracle Decoding, and Feasibility Characterization

Pure-mathematics formalization of THEORY.md §4.2, Lemma 5.2, Lemmas 6.1–6.2, and the
`γ_κ < ∞` feasibility characterization (`balanced_directed_spectral.pdf`, p. 16):

- Grounded Laplacian `A_{x,d} = (1/σ) L_x + (ε₀/κ) diag(d)`, compressed loss
  `H_{x,d} = Π - Π (Π + A_{x,d})⁻¹ Π`, and regularized loss
  `M̃_{x,d} = P_U Π⁻¹/² H_{x,d} Π⁻¹/² P_U`.
- **M-matrix inverse nonnegativity** via the discrete minimum principle (`mMatrix_inv_nonneg`).
- **Lemma 5.2**:
  1. Bounded spectrum: `0 ⪯ M̃_{x,d} ⪯ P_U`.
  2. Grounded Laplacian structure of `H_{x,d}`: `(Π + A_{x,d})⁻¹ ≥ 0` entrywise,
     off-diagonal entries `H_{x,d} u v ≤ 0`, row sums `(H_{x,d} 1)_v ≥ 0`, and nonnegative
     grounded-Laplacian quadratic-form expansion of `⟨H_{x,d}, F⟩`.
  3. Variational identities (8) and (9).
  4. Feasible bound: `⟨M̃_{x,d}, Q*⟩ = ⟨H_{x,d}, F*⟩ ≤ (1 + ε₀)/(2 + ε₀) ≤ 1/2 + ε₀/4`.
- **Path-Subdivision Exact Dual Preservation Lemma** (`pathSubdiv_lift_circulation`,
  `pathSubdiv_potential_telescope`, `pathSubdiv_qol_dual_le`).
- **Lemma 6.1 Two-Outcome Decoding Theorem** (`qol_two_outcome_decoding`).
- **Feasibility Characterization** (`exists_isBalanced_iff`, `gammaKappa_lt_top_iff`):
  for `κ ≥ 1`, `γ_κ(G, π, c) < ∞ ↔ n ≥ 2 ∧ ∀ v, π(v) ≤ κ / (1 + κ)`.
-/

set_option autoImplicit false

open scoped Matrix

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Regularized Quadratic Losses and Projections -/

/-- Domain `D` of pairs `(x, d)` with `x ∈ C(G, c)`, `d ≥ 0`, and `∑_v d(v) ≤ 1`. -/
structure IsInDomainD {n m : ℕ} (G : Digraph n m) (c : Capacities G)
    (x : Fin m → ℝ) (d : Fin n → ℝ) : Prop where
  circ : IsCirculation G c x
  d_nonneg : ∀ v, 0 ≤ d v
  d_sum_le : ∑ v : Fin n, d v ≤ 1

/-- Diagonal probability matrix `Π = diag(π)`. -/
def piDiag {n : ℕ} (π : ProbMeasure n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => π v)

/-- Square-root diagonal matrix `Π^{1/2} = diag(√π)`. -/
noncomputable def piSqrt {n : ℕ} (π : ProbMeasure n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => Real.sqrt (π v))

/-- Inverse square-root diagonal matrix `Π^{-1/2} = diag(1 / √π)`. -/
noncomputable def piInvSqrt {n : ℕ} (π : ProbMeasure n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => (Real.sqrt (π v))⁻¹)

/-- Orthogonal projection `P_U = I - Π^{1/2} 1 1ᵀ Π^{1/2}` onto the centred subspace `U`. -/
noncomputable def projU {n : ℕ} (π : ProbMeasure n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.vecMulVec (fun v => Real.sqrt (π v)) (fun v => Real.sqrt (π v))

/-- Grounded Laplacian `A_{x,d} = (1/σ) L_x + (ε₀/κ) diag(d)`. -/
noncomputable def regLaplacian {n m : ℕ} (G : Digraph n m) (σ ε₀ κ : ℝ)
    (x : Fin m → ℝ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / σ) • laplacianMatrix G.tail G.head x + (ε₀ / κ) • Matrix.diagonal d

/-- Compressed loss `H_{x,d} = Π - Π (Π + A_{x,d})⁻¹ Π`. -/
noncomputable def compressedLoss {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  piDiag π - piDiag π * (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ * piDiag π

/-- Unprojected normalized loss `M_{x,d} = Π^{-1/2} H_{x,d} Π^{-1/2}`. -/
noncomputable def rawLossMatrix {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  piInvSqrt π * compressedLoss G π σ ε₀ κ x d * piInvSqrt π

/-- Regularized loss `M̃_{x,d} = P_U Π^{-1/2} H_{x,d} Π^{-1/2} P_U`. -/
noncomputable def regLossMatrix {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  projU π * rawLossMatrix G π σ ε₀ κ x d * projU π

/-- Gram matrix `F ∈ ℝ^{V × V}` of an embedding `f : Fin n → Fin k → ℝ`, with
`F u v = ⟨f u, f v⟩`. -/
def gramMatrix {n k : ℕ} (f : Fin n → Fin k → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun u v => ∑ j : Fin k, f u j * f v j

/-- Pointwise squared Euclidean distance `‖a - b‖₂²` in `ℝ^k`. -/
def ptSqDist {k : ℕ} (a b : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, (a j - b j) ^ 2

/-- Regularized quadratic form
`Q_{x,d}(z) = ‖z‖_π² + (1/σ) ∑_e x(e) ‖z(u) - z(v)‖₂² + (ε₀/κ) ∑_v d(v) ‖z(v)‖₂²`. -/
noncomputable def embedQuadForm {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ) (z : Fin n → Fin k → ℝ) : ℝ :=
  normSq π z +
    (1 / σ) * (∑ e : Fin m, x e * sqDist z (G.tail e) (G.head e)) +
    (ε₀ / κ) * (∑ v : Fin n, d v * vecNormSq (z v))

/-- Primal variational objective of Lemma 5.2(3):
`∑_v π(v) ‖f(v) - z(v)‖₂² + (1/σ) ∑_e x(e) ‖z(u) - z(v)‖₂² + (ε₀/κ) ∑_v d(v) ‖z(v)‖₂²`. -/
noncomputable def variationalPrimal {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ)
    (f z : Fin n → Fin k → ℝ) : ℝ :=
  (∑ v : Fin n, π v * ptSqDist (f v) (z v)) +
    (1 / σ) * (∑ e : Fin m, x e * sqDist z (G.tail e) (G.head e)) +
    (ε₀ / κ) * (∑ v : Fin n, d v * vecNormSq (z v))

/-! ### Diagonal and Projection Identities -/

theorem piSqrt_mul_piSqrt {n : ℕ} (π : ProbMeasure n) :
    piSqrt π * piSqrt π = piDiag π := by
  unfold piSqrt piDiag
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  exact Real.mul_self_sqrt (le_of_lt (π.pos v))

theorem piInvSqrt_mul_piDiag {n : ℕ} (π : ProbMeasure n) :
    piInvSqrt π * piDiag π = piSqrt π := by
  unfold piInvSqrt piDiag piSqrt
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  have hpos : Real.sqrt (π v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (π.pos v))
  have hsq : Real.sqrt (π v) * Real.sqrt (π v) = π v := Real.mul_self_sqrt (le_of_lt (π.pos v))
  calc
    (Real.sqrt (π v))⁻¹ * π v = (Real.sqrt (π v))⁻¹ * (Real.sqrt (π v) * Real.sqrt (π v)) := by
      rw [hsq]
    _ = ((Real.sqrt (π v))⁻¹ * Real.sqrt (π v)) * Real.sqrt (π v) := by ring
    _ = Real.sqrt (π v) := by rw [inv_mul_cancel₀ hpos, one_mul]

theorem piDiag_mul_piInvSqrt {n : ℕ} (π : ProbMeasure n) :
    piDiag π * piInvSqrt π = piSqrt π := by
  unfold piDiag piInvSqrt piSqrt
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  have hpos : Real.sqrt (π v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (π.pos v))
  have hsq : Real.sqrt (π v) * Real.sqrt (π v) = π v := Real.mul_self_sqrt (le_of_lt (π.pos v))
  calc
    π v * (Real.sqrt (π v))⁻¹ = (Real.sqrt (π v) * Real.sqrt (π v)) * (Real.sqrt (π v))⁻¹ := by
      rw [hsq]
    _ = Real.sqrt (π v) * (Real.sqrt (π v) * (Real.sqrt (π v))⁻¹) := by ring
    _ = Real.sqrt (π v) := by rw [mul_inv_cancel₀ hpos, mul_one]

theorem piInvSqrt_mul_piSqrt {n : ℕ} (π : ProbMeasure n) :
    piInvSqrt π * piSqrt π = 1 := by
  unfold piInvSqrt piSqrt
  rw [Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext v
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (π.pos v)))

theorem piSqrt_mul_piInvSqrt {n : ℕ} (π : ProbMeasure n) :
    piSqrt π * piInvSqrt π = 1 := by
  unfold piSqrt piInvSqrt
  rw [Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext v
  exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (π.pos v)))

theorem projU_isSymm {n : ℕ} (π : ProbMeasure n) : (projU π).IsSymm := by
  ext i j
  simp [projU, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]

theorem projU_isHermitian {n : ℕ} (π : ProbMeasure n) : (projU π).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (projU_isSymm π)

theorem projU_mul_self {n : ℕ} (π : ProbMeasure n) : projU π * projU π = projU π := by
  ext i j
  simp only [projU, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  have hdot : ∑ k : Fin n, Real.sqrt (π k) * Real.sqrt (π k) = 1 := by
    calc
      ∑ k : Fin n, Real.sqrt (π k) * Real.sqrt (π k) = ∑ k : Fin n, π k :=
        Finset.sum_congr rfl (fun k _ => Real.mul_self_sqrt (le_of_lt (π.pos k)))
      _ = 1 := π.sum_eq_one
  have hexpand : ∑ k : Fin n,
      ((if i = k then (1 : ℝ) else 0) - Real.sqrt (π i) * Real.sqrt (π k)) *
      ((if k = j then (1 : ℝ) else 0) - Real.sqrt (π k) * Real.sqrt (π j)) =
      (if i = j then (1 : ℝ) else 0) -
        Real.sqrt (π i) * Real.sqrt (π j) -
        Real.sqrt (π i) * Real.sqrt (π j) +
        Real.sqrt (π i) * Real.sqrt (π j) * (∑ k : Fin n, Real.sqrt (π k) * Real.sqrt (π k)) := by
    have h1 : ∀ k : Fin n,
        ((if i = k then (1 : ℝ) else 0) - Real.sqrt (π i) * Real.sqrt (π k)) *
        ((if k = j then (1 : ℝ) else 0) - Real.sqrt (π k) * Real.sqrt (π j)) =
        (if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
        (if i = k then Real.sqrt (π k) * Real.sqrt (π j) else 0) -
        (if k = j then Real.sqrt (π i) * Real.sqrt (π k) else 0) +
        (Real.sqrt (π i) * Real.sqrt (π j)) * (Real.sqrt (π k) * Real.sqrt (π k)) := by
      intro k
      split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ k : Fin n, (if i = k then (if k = j then (1 : ℝ) else 0) else 0) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs2 : ∑ k : Fin n, (if i = k then Real.sqrt (π k) * Real.sqrt (π j) else 0) =
        Real.sqrt (π i) * Real.sqrt (π j) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs3 : ∑ k : Fin n, (if k = j then Real.sqrt (π i) * Real.sqrt (π k) else 0) =
        Real.sqrt (π i) * Real.sqrt (π j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hs1, hs2, hs3]
  rw [hexpand, hdot]
  ring

theorem projU_mul_piSqrt_gram_eq {n k : ℕ} (π : ProbMeasure n) {f : Fin n → Fin k → ℝ}
    (hf : IsCentred π f) :
    projU π * (piSqrt π * gramMatrix f * piSqrt π) = piSqrt π * gramMatrix f * piSqrt π := by
  ext u v
  simp only [projU, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
  suffices h0 : (Matrix.vecMulVec (fun w => Real.sqrt (π w)) (fun w => Real.sqrt (π w)) *
      (piSqrt π * gramMatrix f * piSqrt π)) u v = 0 by
    linarith
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, piSqrt, Matrix.diagonal_apply,
    gramMatrix, Matrix.of_apply]
  have hinner : ∀ w : Fin n,
      (∑ x : Fin n,
        (∑ y : Fin n, (if w = y then Real.sqrt (π w) else 0) * (∑ j : Fin k, f y j * f x j)) *
        (if x = v then Real.sqrt (π x) else 0)) =
      Real.sqrt (π w) * Real.sqrt (π v) * (∑ j : Fin k, f w j * f v j) := by
    intro w
    rw [Finset.sum_eq_single v]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single w]
      · simp only [↓reduceIte]; ring
      · intro y _ hyw; simp [Ne.symm hyw]
      · intro h; exact absurd (Finset.mem_univ w) h
    · intro x _ hxv; simp [hxv]
    · intro h; exact absurd (Finset.mem_univ v) h
  simp_rw [hinner]
  have hpull : ∑ w : Fin n,
      Real.sqrt (π u) * Real.sqrt (π w) *
        (Real.sqrt (π w) * Real.sqrt (π v) * (∑ j : Fin k, f w j * f v j)) =
      Real.sqrt (π u) * Real.sqrt (π v) *
        ∑ j : Fin k, (∑ w : Fin n, π w * f w j) * f v j := by
    have hstep : ∀ w : Fin n,
        Real.sqrt (π u) * Real.sqrt (π w) *
          (Real.sqrt (π w) * Real.sqrt (π v) * (∑ j : Fin k, f w j * f v j)) =
        Real.sqrt (π u) * Real.sqrt (π v) * ∑ j : Fin k, (π w * f w j) * f v j := by
      intro w
      have hsq : Real.sqrt (π w) * Real.sqrt (π w) = π w := Real.mul_self_sqrt (le_of_lt (π.pos w))
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      calc
        Real.sqrt (π u) * Real.sqrt (π w) * (Real.sqrt (π w) * Real.sqrt (π v) * (f w j * f v j))
            = Real.sqrt (π u) * Real.sqrt (π v) * ((Real.sqrt (π w) * Real.sqrt (π w)) * f w j * f v j) := by
              ring
        _ = Real.sqrt (π u) * Real.sqrt (π v) * (π w * f w j * f v j) := by rw [hsq]
    simp_rw [hstep, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
  rw [hpull]
  have hzero : ∑ j : Fin k, (∑ w : Fin n, π w * f w j) * f v j = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hf j, zero_mul]
  rw [hzero, mul_zero]

theorem piSqrt_gram_mul_projU_eq {n k : ℕ} (π : ProbMeasure n) {f : Fin n → Fin k → ℝ}
    (hf : IsCentred π f) :
    (piSqrt π * gramMatrix f * piSqrt π) * projU π = piSqrt π * gramMatrix f * piSqrt π := by
  have hsymmG : (gramMatrix f)ᵀ = gramMatrix f := by
    ext u v; simp [gramMatrix, mul_comm]
  have hsymmQ : (piSqrt π * gramMatrix f * piSqrt π)ᵀ = piSqrt π * gramMatrix f * piSqrt π := by
    simp [Matrix.transpose_mul, piSqrt, hsymmG, Matrix.mul_assoc]
  have h := congr_arg Matrix.transpose (projU_mul_piSqrt_gram_eq π hf)
  rw [Matrix.transpose_mul, (projU_isSymm π).eq, hsymmQ] at h
  exact h

/-! ## M-Matrix Inverse Nonnegativity (Discrete Minimum Principle) -/

/-- Discrete minimum principle for M-matrices: if `M` has nonpositive off-diagonal entries
and strictly positive row sums, then `M u ≥ 0` entrywise implies `u ≥ 0` entrywise. -/
theorem mMatrix_min_principle {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hoff : ∀ i j : Fin n, i ≠ j → M i j ≤ 0)
    (hrow : ∀ i : Fin n, 0 < ∑ j : Fin n, M i j)
    {u : Fin n → ℝ} (hu : ∀ i : Fin n, 0 ≤ (M *ᵥ u) i) :
    ∀ i : Fin n, 0 ≤ u i := by
  intro i₀
  by_contra hlt
  push Not at hlt
  obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image Finset.univ u ⟨i₀, Finset.mem_univ i₀⟩
  have hv_neg : u v < 0 := lt_of_le_of_lt (hv_min i₀ (Finset.mem_univ i₀)) hlt
  have hle : (M *ᵥ u) v ≤ (∑ j : Fin n, M v j) * u v := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    by_cases hvj : v = j
    · subst hvj; exact le_rfl
    · exact mul_le_mul_of_nonpos_left (hv_min j (Finset.mem_univ j)) (hoff v j hvj)
  have hneg : (∑ j : Fin n, M v j) * u v < 0 := mul_neg_of_pos_of_neg (hrow v) hv_neg
  linarith [hu v]

/-- Entrywise nonnegativity of the inverse of an invertible M-matrix. -/
theorem mMatrix_inv_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hunit : IsUnit M)
    (hoff : ∀ i j : Fin n, i ≠ j → M i j ≤ 0)
    (hrow : ∀ i : Fin n, 0 < ∑ j : Fin n, M i j) :
    ∀ i j : Fin n, 0 ≤ M⁻¹ i j := by
  intro i j
  let u : Fin n → ℝ := M⁻¹ *ᵥ Pi.single j (1 : ℝ)
  have hMu : M *ᵥ u = Pi.single j (1 : ℝ) := by
    simp only [u, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit), Matrix.one_mulVec]
  have hMu_nn : ∀ k : Fin n, 0 ≤ (M *ᵥ u) k := by
    intro k
    rw [hMu]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Pi.single_eq_of_ne hkj]
  have hu_nn := mMatrix_min_principle hoff hrow hMu_nn i
  have hui : u i = M⁻¹ i j := by
    simp [u]
  rwa [hui] at hu_nn

/-! ## Lemma 5.2: Properties of `H_{x,d}` and `M̃_{x,d}` -/

theorem piDiag_add_regLaplacian_eq_grounded {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ) :
    piDiag π + regLaplacian G σ ε₀ κ x d =
      groundedLaplacian (fun v => π v + (ε₀ / κ) * d v) G.tail G.head (fun e => (1 / σ) * x e) := by
  ext i j
  simp only [piDiag, regLaplacian, groundedLaplacian, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, laplacianMatrix, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  have hL : ∑ e : Fin m, (1 / σ) * (x e *
      ((if G.tail e = i then (1 : ℝ) else 0) - (if G.head e = i then (1 : ℝ) else 0)) *
      ((if G.tail e = j then (1 : ℝ) else 0) - (if G.head e = j then (1 : ℝ) else 0))) =
      ∑ e : Fin m, (1 / σ) * x e *
      ((if G.tail e = i then (1 : ℝ) else 0) - (if G.head e = i then (1 : ℝ) else 0)) *
      ((if G.tail e = j then (1 : ℝ) else 0) - (if G.head e = j then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl (fun e _ => by ring)
  rw [hL]
  by_cases hij : i = j
  · simp [hij]; ring
  · simp [hij]

/-- **Lemma 5.2(1a)**: `Π + A_{x,d}` is symmetric positive definite. -/
theorem piDiag_add_regLaplacian_posDef {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) :
    (piDiag π + regLaplacian G σ ε₀ κ x d).PosDef := by
  rw [piDiag_add_regLaplacian_eq_grounded]
  refine groundedLaplacian_posDef (fun v => ?_) G.tail G.head (fun e => ?_)
  · have hterm : 0 ≤ (ε₀ / κ) * d v := mul_nonneg (div_nonneg hε₀ (le_of_lt hκ)) (hd v)
    linarith [π.pos v]
  · exact mul_nonneg (div_nonneg zero_le_one (le_of_lt hσ)) (hx e)

theorem rawLossMatrix_eq_one_sub {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ) :
    rawLossMatrix G π σ ε₀ κ x d =
      1 - piSqrt π * (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ * piSqrt π := by
  unfold rawLossMatrix compressedLoss
  rw [Matrix.mul_sub, Matrix.sub_mul, piInvSqrt_mul_piDiag, piSqrt_mul_piInvSqrt]
  congr 1
  calc
    piInvSqrt π * (piDiag π * (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ * piDiag π) * piInvSqrt π
        = (piInvSqrt π * piDiag π) * (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ *
            (piDiag π * piInvSqrt π) := by simp only [Matrix.mul_assoc]
    _ = piSqrt π * (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ * piSqrt π := by
          rw [piInvSqrt_mul_piDiag, piDiag_mul_piInvSqrt]

/-- **Lemma 5.2(1b)**: `0 ⪯ M̃_{x,d}` (`regLossMatrix` is positive semidefinite). -/
theorem regLossMatrix_posSemidef {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) :
    (regLossMatrix G π σ ε₀ κ x d).PosSemidef := by
  set M := piDiag π + regLaplacian G σ ε₀ κ x d
  have hM_pd : M.PosDef := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx hd
  have hA_psd : (regLaplacian G σ ε₀ κ x d).PosSemidef := by
    unfold regLaplacian
    exact ((laplacianMatrix_posSemidef G.tail G.head hx).smul (div_nonneg zero_le_one (le_of_lt hσ))).add
      ((Matrix.PosSemidef.diagonal hd).smul (div_nonneg hε₀ (le_of_lt hκ)))
  have hraw_psd : (rawLossMatrix G π σ ε₀ κ x d).PosSemidef := by
    rw [rawLossMatrix_eq_one_sub]
    have hpiSqrt_herm : (piSqrt π).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose _)
    have hHerm : (1 - piSqrt π * M⁻¹ * piSqrt π).IsHermitian := by
      have hterm : (piSqrt π * M⁻¹ * piSqrt π).IsHermitian := by
        have h := Matrix.isHermitian_conjTranspose_mul_mul (piSqrt π) hM_pd.inv.1
        rwa [hpiSqrt_herm.eq] at h
      exact Matrix.isHermitian_one.sub hterm
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm ?_
    intro u
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    set y : Fin n → ℝ := M⁻¹ *ᵥ (piSqrt π *ᵥ u)
    have hMy : M *ᵥ y = piSqrt π *ᵥ u := by
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit),
        Matrix.one_mulVec]
    have hquad : u ⬝ᵥ ((piSqrt π * M⁻¹ * piSqrt π) *ᵥ u) = y ⬝ᵥ (M *ᵥ y) := by
      calc
        u ⬝ᵥ ((piSqrt π * M⁻¹ * piSqrt π) *ᵥ u)
            = u ⬝ᵥ (piSqrt π *ᵥ y) := by simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (piSqrt π *ᵥ u) ⬝ᵥ y := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                Matrix.isHermitian_iff_isSymm.mp hpiSqrt_herm]
        _ = (M *ᵥ y) ⬝ᵥ y := by rw [hMy]
        _ = y ⬝ᵥ (M *ᵥ y) := dotProduct_comm _ _
    have hsq_nn : 0 ≤ (u - piSqrt π *ᵥ y) ⬝ᵥ (u - piSqrt π *ᵥ y) :=
      Finset.sum_nonneg (fun v _ => mul_self_nonneg _)
    have hA_nn : 0 ≤ y ⬝ᵥ (regLaplacian G σ ε₀ κ x d *ᵥ y) := by
      simpa using hA_psd.dotProduct_mulVec_nonneg y
    have hpi_y : (piSqrt π *ᵥ y) ⬝ᵥ (piSqrt π *ᵥ y) = y ⬝ᵥ (piDiag π *ᵥ y) := by
      calc
        (piSqrt π *ᵥ y) ⬝ᵥ (piSqrt π *ᵥ y)
            = y ⬝ᵥ ((piSqrt π)ᵀ *ᵥ (piSqrt π *ᵥ y)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = y ⬝ᵥ ((piSqrt π * piSqrt π) *ᵥ y) := by
              rw [Matrix.isHermitian_iff_isSymm.mp hpiSqrt_herm, Matrix.mulVec_mulVec]
        _ = y ⬝ᵥ (piDiag π *ᵥ y) := by rw [piSqrt_mul_piSqrt]
    have hcross : u ⬝ᵥ (piSqrt π *ᵥ y) = y ⬝ᵥ (M *ᵥ y) := by
      calc
        u ⬝ᵥ (piSqrt π *ᵥ y) = (piSqrt π *ᵥ u) ⬝ᵥ y := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.isHermitian_iff_isSymm.mp hpiSqrt_herm]
        _ = (M *ᵥ y) ⬝ᵥ y := by rw [hMy]
        _ = y ⬝ᵥ (M *ᵥ y) := dotProduct_comm _ _
    have hexpand : (u - piSqrt π *ᵥ y) ⬝ᵥ (u - piSqrt π *ᵥ y) +
        y ⬝ᵥ (regLaplacian G σ ε₀ κ x d *ᵥ y) = u ⬝ᵥ u - y ⬝ᵥ (M *ᵥ y) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (piSqrt π *ᵥ y) u,
        hcross, hpi_y]
      have hMsplit : y ⬝ᵥ (M *ᵥ y) =
          y ⬝ᵥ (piDiag π *ᵥ y) + y ⬝ᵥ (regLaplacian G σ ε₀ κ x d *ᵥ y) := by
        simp only [M, Matrix.add_mulVec, dotProduct_add]
      linarith
    rw [hquad]
    linarith
  unfold regLossMatrix
  have hP := projU_isHermitian π
  have h := hraw_psd.conjTranspose_mul_mul_same (projU π)
  rwa [hP.eq] at h

/-- **Lemma 5.2(1c)**: `M̃_{x,d} ⪯ P_U` (`P_U - M̃_{x,d}` is positive semidefinite). -/
theorem regLossMatrix_le_projU {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) :
    (projU π - regLossMatrix G π σ ε₀ κ x d).PosSemidef := by
  set M := piDiag π + regLaplacian G σ ε₀ κ x d
  have hM_pd : M.PosDef := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx hd
  have hpiSqrt_herm : (piSqrt π).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose _)
  have hone_sub : (1 - rawLossMatrix G π σ ε₀ κ x d).PosSemidef := by
    rw [rawLossMatrix_eq_one_sub, sub_sub_cancel]
    have h := hM_pd.inv.posSemidef.conjTranspose_mul_mul_same (piSqrt π)
    rwa [hpiSqrt_herm.eq] at h
  have hfactor : projU π - regLossMatrix G π σ ε₀ κ x d =
      (projU π)ᴴ * (1 - rawLossMatrix G π σ ε₀ κ x d) * projU π := by
    rw [(projU_isHermitian π).eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      projU_mul_self]
    rfl
  rw [hfactor]
  exact hone_sub.conjTranspose_mul_mul_same (projU π)

/-- **Lemma 5.2(2a)**: `(Π + A_{x,d})⁻¹ ≥ 0` entrywise. -/
theorem piDiag_add_regLaplacian_inv_nonneg {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) :
    ∀ u v : Fin n, 0 ≤ (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ u v := by
  set M := piDiag π + regLaplacian G σ ε₀ κ x d
  have hM_pd : M.PosDef := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx hd
  have hoff : ∀ i j : Fin n, i ≠ j → M i j ≤ 0 := by
    intro i j hij
    rw [show M = groundedLaplacian (fun v => π v + (ε₀ / κ) * d v) G.tail G.head
        (fun e => (1 / σ) * x e) from piDiag_add_regLaplacian_eq_grounded G π σ ε₀ κ x d]
    simp only [groundedLaplacian, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add]
    exact laplacianMatrix_offDiag_nonpos G.tail G.head
      (fun e => mul_nonneg (div_nonneg zero_le_one (le_of_lt hσ)) (hx e)) hij
  have hrow : ∀ i : Fin n, 0 < ∑ j : Fin n, M i j := by
    intro i
    have hMv : (M *ᵥ (fun _ => (1 : ℝ))) i = π i + (ε₀ / κ) * d i := by
      simp only [M, regLaplacian, Matrix.add_mulVec, Matrix.smul_mulVec,
        laplacianMatrix_mulVec_one, smul_zero, Pi.add_apply, zero_add,
        piDiag, Matrix.mulVec_diagonal, mul_one, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Fin n, M i j = (M *ᵥ (fun _ => (1 : ℝ))) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [hsum, hMv]
    have hterm : 0 ≤ (ε₀ / κ) * d i := mul_nonneg (div_nonneg hε₀ (le_of_lt hκ)) (hd i)
    linarith [π.pos i]
  exact mMatrix_inv_nonneg hM_pd.isUnit hoff hrow

/-- **Lemma 5.2(2b)**: Every off-diagonal entry of `H_{x,d}` is nonpositive, and every
row sum `(H_{x,d} 1)_v` is nonnegative. -/
theorem compressedLoss_offDiag_and_rowSum {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) :
    (∀ u v : Fin n, u ≠ v → compressedLoss G π σ ε₀ κ x d u v ≤ 0) ∧
    (∀ v : Fin n, 0 ≤ (compressedLoss G π σ ε₀ κ x d *ᵥ (fun _ => (1 : ℝ))) v) := by
  set M := piDiag π + regLaplacian G σ ε₀ κ x d
  have hM_pd : M.PosDef := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx hd
  have hinv_nn := piDiag_add_regLaplacian_inv_nonneg G π hσ hε₀ hκ hx hd
  constructor
  · intro u v huv
    have hsub : compressedLoss G π σ ε₀ κ x d u v = -(piDiag π * M⁻¹ * piDiag π) u v := by
      simp only [compressedLoss, Matrix.sub_apply, M]
      have h0 : piDiag π u v = 0 := Matrix.diagonal_apply_ne _ huv
      rw [h0, zero_sub]
    have hentry : (piDiag π * M⁻¹ * piDiag π) u v = π u * M⁻¹ u v * π v := by
      simp only [piDiag, Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single v]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte]
        · intro j _ hju; simp [Ne.symm hju]
        · intro h; exact absurd (Finset.mem_univ u) h
      · intro k _ hkv; simp [hkv]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hsub, hentry]
    have hnn : 0 ≤ π u * M⁻¹ u v * π v :=
      mul_nonneg (mul_nonneg (le_of_lt (π.pos u)) (hinv_nn u v)) (le_of_lt (π.pos v))
    linarith
  · intro v
    have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
    have hH_eq : compressedLoss G π σ ε₀ κ x d =
        piDiag π * M⁻¹ * regLaplacian G σ ε₀ κ x d := by
      unfold compressedLoss
      have h1 : piDiag π = piDiag π * M⁻¹ * M := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul M hunit, Matrix.mul_one]
      calc
        piDiag π - piDiag π * M⁻¹ * piDiag π
            = piDiag π * M⁻¹ * M - piDiag π * M⁻¹ * piDiag π := by nth_rw 1 [h1]
        _ = piDiag π * M⁻¹ * (M - piDiag π) := by rw [← Matrix.mul_sub]
        _ = piDiag π * M⁻¹ * regLaplacian G σ ε₀ κ x d := by simp [M]
    have hA1 : regLaplacian G σ ε₀ κ x d *ᵥ (fun _ => (1 : ℝ)) =
        fun w => (ε₀ / κ) * d w := by
      ext w
      simp [regLaplacian, Matrix.add_mulVec, Matrix.smul_mulVec,
        laplacianMatrix_mulVec_one, Matrix.mulVec_diagonal]
    rw [hH_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA1]
    rw [piDiag, Matrix.mulVec_diagonal]
    simp only [Matrix.mulVec, dotProduct]
    apply mul_nonneg (le_of_lt (π.pos v))
    apply Finset.sum_nonneg
    intro w _
    exact mul_nonneg (hinv_nn v w) (mul_nonneg (div_nonneg hε₀ (le_of_lt hκ)) (hd w))

theorem compressedLoss_isSymm {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) :
    (compressedLoss G π σ ε₀ κ x d).IsSymm := by
  have hM_pd := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx hd
  have hMinv_symm : (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ᵀ =
      (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ :=
    Matrix.isHermitian_iff_isSymm.mp hM_pd.inv.1
  unfold compressedLoss
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hMinv_symm, piDiag, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- **Lemma 5.2(2c)**: Nonnegative grounded-Laplacian expansion of `⟨H_{x,d}, F⟩`. -/
theorem compressedLoss_grounded_expansion {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v)
    (f : Fin n → Fin k → ℝ) :
    (compressedLoss G π σ ε₀ κ x d * gramMatrix f).trace =
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        (-compressedLoss G π σ ε₀ κ x d u v) * sqDist f u v +
      ∑ v : Fin n,
        (compressedLoss G π σ ε₀ κ x d *ᵥ (fun _ => (1 : ℝ))) v * vecNormSq (f v) := by
  set H := compressedLoss G π σ ε₀ κ x d
  have hH_symm : ∀ u v, H u v = H v u := fun u v => by
    have := congr_fun (congr_fun (compressedLoss_isSymm G π hσ hε₀ hκ hx hd).eq v) u
    simpa using this
  have hsq : ∀ u v : Fin n,
      sqDist f u v = vecNormSq (f u) - 2 * gramMatrix f u v + vecNormSq (f v) := by
    intro u v
    simp only [sqDist, vecNormSq, gramMatrix, Matrix.of_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hterm1 : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, (-H u v) * sqDist f u v =
      -(∑ u : Fin n, (∑ v : Fin n, H u v) * vecNormSq (f u)) +
      ∑ u : Fin n, ∑ v : Fin n, H u v * gramMatrix f u v := by
    simp_rw [hsq]
    have hsplit : ∑ u : Fin n, ∑ v : Fin n,
        (-H u v) * (vecNormSq (f u) - 2 * gramMatrix f u v + vecNormSq (f v)) =
        -(∑ u : Fin n, ∑ v : Fin n, H u v * vecNormSq (f u)) +
        2 * (∑ u : Fin n, ∑ v : Fin n, H u v * gramMatrix f u v) -
        (∑ u : Fin n, ∑ v : Fin n, H u v * vecNormSq (f v)) := by
      have h1 : ∀ u v : Fin n,
          (-H u v) * (vecNormSq (f u) - 2 * gramMatrix f u v + vecNormSq (f v)) =
          -(H u v * vecNormSq (f u)) + 2 * (H u v * gramMatrix f u v) -
            (H u v * vecNormSq (f v)) := fun u v => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
    have hswap : ∑ u : Fin n, ∑ v : Fin n, H u v * vecNormSq (f v) =
        ∑ u : Fin n, ∑ v : Fin n, H u v * vecNormSq (f u) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [hH_symm v u]
    have hpull : ∑ u : Fin n, ∑ v : Fin n, H u v * vecNormSq (f u) =
        ∑ u : Fin n, (∑ v : Fin n, H u v) * vecNormSq (f u) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_mul]
    rw [hsplit, hswap, hpull]
    ring
  have hrow : ∀ u : Fin n, (H *ᵥ (fun _ => (1 : ℝ))) u = ∑ v : Fin n, H u v := by
    intro u
    simp [Matrix.mulVec, dotProduct]
  have htr : (H * gramMatrix f).trace = ∑ u : Fin n, ∑ v : Fin n, H u v * gramMatrix f u v := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    have hF : gramMatrix f v u = gramMatrix f u v := by
      simp [gramMatrix, mul_comm]
    rw [hF]
  rw [htr, hterm1]
  simp_rw [hrow]
  ring

/-- **Lemma 5.2(3a)**: Variational lower bound `⟨H_{x,d}, F⟩ ≤ variationalPrimal f z`
for every embedding `z : Fin n → Fin k → ℝ`, with equality at
`z*(v, j) = ((Π + A_{x,d})⁻¹ Π f^(j))_v`. -/
theorem compressedLoss_variational_identity {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v)
    (f z : Fin n → Fin k → ℝ) :
    variationalPrimal G π σ ε₀ κ x d f z =
      (compressedLoss G π σ ε₀ κ x d * gramMatrix f).trace +
        ∑ j : Fin k, energySq (piDiag π + regLaplacian G σ ε₀ κ x d)
          ((fun v => z v j) - (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ *ᵥ (fun v => π v * f v j)) := by
  set M := piDiag π + regLaplacian G σ ε₀ κ x d
  set A := regLaplacian G σ ε₀ κ x d
  have hM_pd : M.PosDef := piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx hd
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  have htr : (compressedLoss G π σ ε₀ κ x d * gramMatrix f).trace =
      ∑ j : Fin k, (fun v => f v j) ⬝ᵥ (compressedLoss G π σ ε₀ κ x d *ᵥ (fun v => f v j)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gramMatrix, Matrix.of_apply,
      dotProduct, Matrix.mulVec]
    have hH_symm := compressedLoss_isSymm G π hσ hε₀ hκ hx hd
    calc
      ∑ u : Fin n, ∑ v : Fin n, compressedLoss G π σ ε₀ κ x d u v * (∑ j : Fin k, f v j * f u j)
          = ∑ u : Fin n, ∑ j : Fin k,
              f u j * (∑ v : Fin n, compressedLoss G π σ ε₀ κ x d u v * f v j) := by
            apply Finset.sum_congr rfl
            intro u _
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro v _
            ring
      _ = ∑ j : Fin k, ∑ u : Fin n,
            f u j * (∑ v : Fin n, compressedLoss G π σ ε₀ κ x d u v * f v j) := Finset.sum_comm
  have hprimal : variationalPrimal G π σ ε₀ κ x d f z =
      ∑ j : Fin k,
        ((fun v => f v j - z v j) ⬝ᵥ (piDiag π *ᵥ (fun v => f v j - z v j)) +
          (fun v => z v j) ⬝ᵥ (A *ᵥ (fun v => z v j))) := by
    unfold variationalPrimal ptSqDist sqDist vecNormSq
    have h1 : ∑ v : Fin n, π v * ∑ j : Fin k, (f v j - z v j) ^ 2 =
        ∑ j : Fin k, (fun v => f v j - z v j) ⬝ᵥ (piDiag π *ᵥ (fun v => f v j - z v j)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp only [dotProduct, piDiag, Matrix.mulVec_diagonal]
      apply Finset.sum_congr rfl
      intro v _
      ring
    have h2 : (1 / σ) * (∑ e : Fin m, x e * ∑ j : Fin k, (z (G.tail e) j - z (G.head e) j) ^ 2) +
        (ε₀ / κ) * (∑ v : Fin n, d v * ∑ j : Fin k, (z v j) ^ 2) =
        ∑ j : Fin k, (fun v => z v j) ⬝ᵥ (A *ᵥ (fun v => z v j)) := by
      have h2a : (1 / σ) * (∑ e : Fin m, x e * ∑ j : Fin k, (z (G.tail e) j - z (G.head e) j) ^ 2) =
          ∑ j : Fin k, (fun v => z v j) ⬝ᵥ (((1 / σ) • laplacianMatrix G.tail G.head x) *ᵥ (fun v => z v j)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, laplacianMatrix_dotProduct_mulVec,
          Finset.mul_sum]
      have h2b : (ε₀ / κ) * (∑ v : Fin n, d v * ∑ j : Fin k, (z v j) ^ 2) =
          ∑ j : Fin k, (fun v => z v j) ⬝ᵥ (((ε₀ / κ) • Matrix.diagonal d) *ᵥ (fun v => z v j)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
      rw [h2a, h2b, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [A, regLaplacian, Matrix.add_mulVec, dotProduct_add]
    rw [add_assoc, h1, h2, ← Finset.sum_add_distrib]
  rw [hprimal, htr, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let fj : Fin n → ℝ := fun v => f v j
  let zj : Fin n → ℝ := fun v => z v j
  let rj : Fin n → ℝ := piDiag π *ᵥ fj
  have hrj : rj = fun v => π v * f v j := by
    ext v; simp [rj, piDiag, Matrix.mulVec_diagonal, fj]
  rw [← hrj]
  have hcomp := quadratic_complete_square hM_pd rj zj
  have hpi_symm : (piDiag π).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose _)
  have hlhs : (fj - zj) ⬝ᵥ (piDiag π *ᵥ (fj - zj)) + zj ⬝ᵥ (A *ᵥ zj) =
      fj ⬝ᵥ (piDiag π *ᵥ fj) - 2 * (zj ⬝ᵥ rj) + energySq M zj := by
    have hsub := energySq_sub hpi_symm fj zj
    unfold energySq at hsub
    have hdot_symm : fj ⬝ᵥ (piDiag π *ᵥ zj) = zj ⬝ᵥ rj := by
      simpa [rj] using energySq_bilin_symm hpi_symm fj zj
    have hM_split : energySq M zj = zj ⬝ᵥ (piDiag π *ᵥ zj) + zj ⬝ᵥ (A *ᵥ zj) := by
      simp [energySq, M, A, Matrix.add_mulVec, dotProduct_add]
    linarith
  have hH_quad : fj ⬝ᵥ (compressedLoss G π σ ε₀ κ x d *ᵥ fj) =
      fj ⬝ᵥ (piDiag π *ᵥ fj) - energySq M (M⁻¹ *ᵥ rj) := by
    unfold compressedLoss
    rw [Matrix.sub_mulVec, dotProduct_sub]
    congr 1
    have hMinv_rj : M *ᵥ (M⁻¹ *ᵥ rj) = rj := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
    calc
      fj ⬝ᵥ ((piDiag π * M⁻¹ * piDiag π) *ᵥ fj)
          = fj ⬝ᵥ (piDiag π *ᵥ (M⁻¹ *ᵥ rj)) := by
            simp only [rj, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (piDiag π *ᵥ fj) ⬝ᵥ (M⁻¹ *ᵥ rj) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.isHermitian_iff_isSymm.mp hpi_symm]
      _ = (M⁻¹ *ᵥ rj) ⬝ᵥ rj := dotProduct_comm _ _
      _ = (M⁻¹ *ᵥ rj) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ rj)) := by rw [hMinv_rj]
      _ = energySq M (M⁻¹ *ᵥ rj) := rfl
  change (fj - zj) ⬝ᵥ (piDiag π *ᵥ (fj - zj)) + zj ⬝ᵥ (A *ᵥ zj) = _
  linarith

theorem compressedLoss_variational_le {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v)
    (f z : Fin n → Fin k → ℝ) :
    (compressedLoss G π σ ε₀ κ x d * gramMatrix f).trace ≤
      variationalPrimal G π σ ε₀ κ x d f z := by
  rw [compressedLoss_variational_identity G π hσ hε₀ hκ hx hd f z]
  have hM_psd := (piDiag_add_regLaplacian_posDef G π hσ hε₀ hκ hx hd).posSemidef
  have hnn : 0 ≤ ∑ j : Fin k, energySq (piDiag π + regLaplacian G σ ε₀ κ x d)
      ((fun v => z v j) - (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ *ᵥ (fun v => π v * f v j)) :=
    Finset.sum_nonneg (fun j _ => energySq_nonneg hM_psd _)
  linarith

theorem compressedLoss_variational_eq {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v)
    (f : Fin n → Fin k → ℝ) :
    variationalPrimal G π σ ε₀ κ x d f
      (fun v j => ((piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ *ᵥ (fun u => π u * f u j)) v) =
      (compressedLoss G π σ ε₀ κ x d * gramMatrix f).trace := by
  rw [compressedLoss_variational_identity G π hσ hε₀ hκ hx hd f]
  have h0 : ∑ j : Fin k, energySq (piDiag π + regLaplacian G σ ε₀ κ x d)
      ((fun v => ((piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ *ᵥ (fun u => π u * f u j)) v) -
        (piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ *ᵥ (fun v => π v * f v j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [energySq]
  linarith

/-- **Lemma 5.2(3b)**: Dual variational form (9):
`∑_v π(v) ⟨f(v), z(v)⟩ - (1/2) Q_{x,d}(z) ≤ (1/2) (‖f‖_π² - ⟨H_{x,d}, F⟩)`,
with equality attained at `z*(v, j) = ((Π + A_{x,d})⁻¹ Π f^(j))_v`. -/
theorem compressedLoss_variational_dual_le {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v)
    (f z : Fin n → Fin k → ℝ) :
    (∑ v : Fin n, π v * ∑ j : Fin k, f v j * z v j) -
        (1 / 2 : ℝ) * embedQuadForm G π σ ε₀ κ x d z ≤
      (1 / 2 : ℝ) * (normSq π f - (compressedLoss G π σ ε₀ κ x d * gramMatrix f).trace) := by
  have hle := compressedLoss_variational_le G π hσ hε₀ hκ hx hd f z
  have hrel : variationalPrimal G π σ ε₀ κ x d f z =
      normSq π f - 2 * (∑ v : Fin n, π v * ∑ j : Fin k, f v j * z v j) +
        embedQuadForm G π σ ε₀ κ x d z := by
    unfold variationalPrimal embedQuadForm normSq ptSqDist vecNormSq
    have hdiff : ∑ v : Fin n, π v * ∑ j : Fin k, (f v j - z v j) ^ 2 =
        (∑ v : Fin n, π v * ∑ j : Fin k, (f v j) ^ 2) -
        2 * (∑ v : Fin n, π v * ∑ j : Fin k, f v j * z v j) +
        (∑ v : Fin n, π v * ∑ j : Fin k, (z v j) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      have hinner : ∑ j : Fin k, (f v j - z v j) ^ 2 =
          (∑ j : Fin k, (f v j) ^ 2) - 2 * (∑ j : Fin k, f v j * z v j) +
          (∑ j : Fin k, (z v j) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hinner]
      ring
    linarith
  linarith

theorem compressedLoss_variational_dual_eq {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v)
    (f : Fin n → Fin k → ℝ) :
    let zStar : Fin n → Fin k → ℝ :=
      fun v j => ((piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ *ᵥ (fun u => π u * f u j)) v
    (∑ v : Fin n, π v * ∑ j : Fin k, f v j * zStar v j) -
        (1 / 2 : ℝ) * embedQuadForm G π σ ε₀ κ x d zStar =
      (1 / 2 : ℝ) * (normSq π f - (compressedLoss G π σ ε₀ κ x d * gramMatrix f).trace) := by
  intro zStar
  have heq := compressedLoss_variational_eq G π hσ hε₀ hκ hx hd f
  have hrel : variationalPrimal G π σ ε₀ κ x d f zStar =
      normSq π f - 2 * (∑ v : Fin n, π v * ∑ j : Fin k, f v j * zStar v j) +
        embedQuadForm G π σ ε₀ κ x d zStar := by
    unfold variationalPrimal embedQuadForm normSq ptSqDist vecNormSq
    have hdiff : ∑ v : Fin n, π v * ∑ j : Fin k, (f v j - zStar v j) ^ 2 =
        (∑ v : Fin n, π v * ∑ j : Fin k, (f v j) ^ 2) -
        2 * (∑ v : Fin n, π v * ∑ j : Fin k, f v j * zStar v j) +
        (∑ v : Fin n, π v * ∑ j : Fin k, (zStar v j) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      have hinner : ∑ j : Fin k, (f v j - zStar v j) ^ 2 =
          (∑ j : Fin k, (f v j) ^ 2) - 2 * (∑ j : Fin k, f v j * zStar v j) +
          (∑ j : Fin k, (zStar v j) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hinner]
      ring
    linarith
  linarith

/-- **Lemma 5.2(4)**: If `f*` is `κ`-balanced with `embedCost G c f* ≤ σ`, then
`Q* = Π^{1/2} F* Π^{1/2}` satisfies `P_U Q* P_U = Q*` and
`⟨M̃_{x,d}, Q*⟩ = ⟨H_{x,d}, F*⟩ ≤ (1 + ε₀)/(2 + ε₀) ≤ 1/2 + ε₀/4`. -/
theorem regLossMatrix_feasible_bound {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {σ ε₀ κ : ℝ} (hσ : 0 < σ) (hε₀ : 0 ≤ ε₀) (hκ : 0 < κ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hxd : IsInDomainD G c x d)
    {fStar : Fin n → Fin k → ℝ} (hfBal : IsBalanced π κ fStar)
    (hfCost : embedCost G c fStar ≤ σ) :
    let QStar := piSqrt π * gramMatrix fStar * piSqrt π
    projU π * QStar * projU π = QStar ∧
    (regLossMatrix G π σ ε₀ κ x d * QStar).trace =
      (compressedLoss G π σ ε₀ κ x d * gramMatrix fStar).trace ∧
    (regLossMatrix G π σ ε₀ κ x d * QStar).trace ≤ (1 + ε₀) / (2 + ε₀) ∧
    (1 + ε₀) / (2 + ε₀) ≤ 1 / 2 + ε₀ / 4 := by
  intro QStar
  have hPQP : projU π * QStar * projU π = QStar := by
    rw [projU_mul_piSqrt_gram_eq π hfBal.1.1, piSqrt_gram_mul_projU_eq π hfBal.1.1]
  have htr_eq : (regLossMatrix G π σ ε₀ κ x d * QStar).trace =
      (compressedLoss G π σ ε₀ κ x d * gramMatrix fStar).trace := by
    unfold regLossMatrix rawLossMatrix
    calc
      (projU π * (piInvSqrt π * compressedLoss G π σ ε₀ κ x d * piInvSqrt π) * projU π * QStar).trace
          = (projU π * ((piInvSqrt π * compressedLoss G π σ ε₀ κ x d * piInvSqrt π) * projU π * QStar)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (((piInvSqrt π * compressedLoss G π σ ε₀ κ x d * piInvSqrt π) * projU π * QStar) * projU π).trace :=
            Matrix.trace_mul_comm _ _
      _ = (piInvSqrt π * compressedLoss G π σ ε₀ κ x d * piInvSqrt π *
              (projU π * QStar * projU π)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (piInvSqrt π * compressedLoss G π σ ε₀ κ x d * piInvSqrt π * QStar).trace := by
            rw [hPQP]
      _ = (piInvSqrt π * (compressedLoss G π σ ε₀ κ x d * piInvSqrt π * QStar)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((compressedLoss G π σ ε₀ κ x d * piInvSqrt π * QStar) * piInvSqrt π).trace :=
            Matrix.trace_mul_comm _ _
      _ = (compressedLoss G π σ ε₀ κ x d *
            (piInvSqrt π * QStar * piInvSqrt π)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (compressedLoss G π σ ε₀ κ x d * gramMatrix fStar).trace := by
            congr 2
            simp only [QStar, ← Matrix.mul_assoc, piInvSqrt_mul_piSqrt, Matrix.one_mul]
            rw [Matrix.mul_assoc, piSqrt_mul_piInvSqrt, Matrix.mul_one]
  -- Plug z = (1 / (2 + ε₀)) • fStar into Lemma 5.2(3).
  set t : ℝ := 1 / (2 + ε₀)
  let z : Fin n → Fin k → ℝ := fun v j => t * fStar v j
  have hvar := compressedLoss_variational_le G π hσ hε₀ hκ hxd.circ.nonneg hxd.d_nonneg fStar z
  have hterm1 : ∑ v : Fin n, π v * ptSqDist (fStar v) (z v) = (1 - t) ^ 2 := by
    have h1 : ∀ v : Fin n, ptSqDist (fStar v) (z v) = (1 - t) ^ 2 * vecNormSq (fStar v) := by
      intro v
      simp only [ptSqDist, vecNormSq, z, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [h1]
    have hpull : ∑ v : Fin n, π v * ((1 - t) ^ 2 * vecNormSq (fStar v)) =
        (1 - t) ^ 2 * normSq π fStar := by
      unfold normSq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [hpull, hfBal.1.2, mul_one]
  have hterm2 : (1 / σ) * (∑ e : Fin m, x e * sqDist z (G.tail e) (G.head e)) ≤ t ^ 2 := by
    have hsq : ∀ u v : Fin n, sqDist z u v = t ^ 2 * sqDist fStar u v := by
      intro u v
      simp only [sqDist, z, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hsq]
    have hpull : (1 / σ) * (∑ e : Fin m, x e * (t ^ 2 * sqDist fStar (G.tail e) (G.head e))) =
        t ^ 2 * ((∑ e : Fin m, x e * sqDist fStar (G.tail e) (G.head e)) / σ) := by
      have : ∑ e : Fin m, x e * (t ^ 2 * sqDist fStar (G.tail e) (G.head e)) =
          t ^ 2 * ∑ e : Fin m, x e * sqDist fStar (G.tail e) (G.head e) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
      rw [this]
      ring
    rw [hpull]
    have hcirc : ∑ e : Fin m, x e * sqDist fStar (G.tail e) (G.head e) ≤ σ :=
      (le_embedCost G c fStar hxd.circ).trans hfCost
    have hdiv : (∑ e : Fin m, x e * sqDist fStar (G.tail e) (G.head e)) / σ ≤ 1 :=
      (div_le_one hσ).mpr hcirc
    nlinarith [sq_nonneg t]
  have hterm3 : (ε₀ / κ) * (∑ v : Fin n, d v * vecNormSq (z v)) ≤ t ^ 2 * ε₀ := by
    have hsq : ∀ v : Fin n, vecNormSq (z v) = t ^ 2 * vecNormSq (fStar v) := by
      intro v
      simp only [vecNormSq, z, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hsq]
    have hsum_le : ∑ v : Fin n, d v * (t ^ 2 * vecNormSq (fStar v)) ≤ t ^ 2 * κ := by
      calc
        ∑ v : Fin n, d v * (t ^ 2 * vecNormSq (fStar v))
            ≤ ∑ v : Fin n, d v * (t ^ 2 * κ) := by
              apply Finset.sum_le_sum
              intro v _
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hfBal.2 v) (sq_nonneg t)) (hxd.d_nonneg v)
        _ = (∑ v : Fin n, d v) * (t ^ 2 * κ) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (t ^ 2 * κ) :=
              mul_le_mul_of_nonneg_right hxd.d_sum_le (mul_nonneg (sq_nonneg t) (le_of_lt hκ))
        _ = t ^ 2 * κ := one_mul _
    have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg hε₀ (le_of_lt hκ))
    have hsimp : (ε₀ / κ) * (t ^ 2 * κ) = t ^ 2 * ε₀ := by field_simp [ne_of_gt hκ]
    exact hmul.trans_eq hsimp
  have h2e : 0 < 2 + ε₀ := by linarith
  have hval_eq : (1 - t) ^ 2 + t ^ 2 + t ^ 2 * ε₀ = (1 + ε₀) / (2 + ε₀) := by
    simp only [t]
    field_simp [ne_of_gt h2e]
    ring
  have hbound1 : (compressedLoss G π σ ε₀ κ x d * gramMatrix fStar).trace ≤ (1 + ε₀) / (2 + ε₀) := by
    unfold variationalPrimal at hvar
    linarith
  have hbound2 : (1 + ε₀) / (2 + ε₀) ≤ 1 / 2 + ε₀ / 4 := by
    rw [div_le_iff₀ h2e]
    nlinarith [sq_nonneg ε₀]
  refine ⟨hPQP, htr_eq, ?_, hbound2⟩
  rw [htr_eq]
  exact hbound1

/-! ## Path-Subdivision Exact Dual Preservation Lemma -/

/-- A path subdivision of a directed resource graph `G_res` into a larger directed graph
`G_sub`: each arc `a` of `G_res` is replaced by a directed path of `len a ≥ 1` arcs in
`G_sub` connecting `embedV (G_res.tail a)` to `embedV (G_res.head a)` via internal
vertices, partitioning the arcs of `G_sub`. -/
structure PathSubdivision {n_res m_res n_sub m_sub : ℕ}
    (G_res : Digraph n_res m_res) (G_sub : Digraph n_sub m_sub) where
  /-- Injection of original vertices into subdivided vertices. -/
  embedV : Fin n_res → Fin n_sub
  embedV_inj : Function.Injective embedV
  /-- Length (number of segments, `≥ 1`) of the path replacing arc `a`. -/
  len : Fin m_res → ℕ
  len_pos : ∀ a, 0 < len a
  /-- Bijection between path segments `(a, i)` and arcs of `G_sub`. -/
  arcEquiv : (Σ a : Fin m_res, Fin (len a)) ≃ Fin m_sub
  /-- First segment starts at the embedded tail of `a`. -/
  tail_zero : ∀ a, G_sub.tail (arcEquiv ⟨a, ⟨0, len_pos a⟩⟩) = embedV (G_res.tail a)
  /-- Last segment ends at the embedded head of `a`. -/
  head_last : ∀ a,
    G_sub.head (arcEquiv ⟨a, ⟨len a - 1, Nat.sub_lt (len_pos a) Nat.zero_lt_one⟩⟩) =
      embedV (G_res.head a)
  /-- Consecutive segments meet head-to-tail. -/
  chain : ∀ a (i : ℕ) (hi : i + 1 < len a),
    G_sub.tail (arcEquiv ⟨a, ⟨i + 1, hi⟩⟩) = G_sub.head (arcEquiv ⟨a, ⟨i, Nat.lt_of_succ_lt hi⟩⟩)

namespace PathSubdivision

variable {n_res m_res n_sub m_sub : ℕ}
  {G_res : Digraph n_res m_res} {G_sub : Digraph n_sub m_sub}

/-- Segment `i` along the subdivided path of original arc `a`. -/
def seg (P : PathSubdivision G_res G_sub) (a : Fin m_res) (i : Fin (P.len a)) : Fin m_sub :=
  P.arcEquiv ⟨a, i⟩

/-- Original arc in `G_res` corresponding to subdivided arc `e'`. -/
def parent (P : PathSubdivision G_res G_sub) (e' : Fin m_sub) : Fin m_res :=
  (P.arcEquiv.symm e').1

/-- Lift a flow `g` on `G_res` to `G_sub` by copying `g a` along every segment of `a`. -/
def liftFlow (P : PathSubdivision G_res G_sub) (g : Fin m_res → ℝ) : Fin m_sub → ℝ :=
  fun e' => g (P.parent e')

@[simp]
theorem liftFlow_seg (P : PathSubdivision G_res G_sub) (g : Fin m_res → ℝ)
    (a : Fin m_res) (i : Fin (P.len a)) :
    P.liftFlow g (P.seg a i) = g a := by
  simp [liftFlow, parent, seg]

/-- Telescope potential differences along the subdivided path of a single arc `a`:
`∑_{i=0}^{len a - 1} (q(tail(seg a i)) - q(head(seg a i))) = q(embedV(tail a)) - q(embedV(head a))`. -/
theorem potential_telescope_arc (P : PathSubdivision G_res G_sub)
    (q : Fin n_sub → ℝ) (a : Fin m_res) :
    ∑ i : Fin (P.len a), (q (G_sub.tail (P.seg a i)) - q (G_sub.head (P.seg a i))) =
      q (P.embedV (G_res.tail a)) - q (P.embedV (G_res.head a)) := by
  have haux : ∀ k (hk : k < P.len a),
      ∑ i ∈ Finset.range (k + 1),
        (if h : i < P.len a then
          q (G_sub.tail (P.seg a ⟨i, h⟩)) - q (G_sub.head (P.seg a ⟨i, h⟩))
        else 0) =
      q (P.embedV (G_res.tail a)) - q (G_sub.head (P.seg a ⟨k, hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro h0
      simp [seg, P.tail_zero a, h0]
    | succ k ih =>
      intro hk1
      have hk : k < P.len a := Nat.lt_of_succ_lt hk1
      rw [Finset.sum_range_succ, ih hk, dif_pos hk1]
      have hc : G_sub.tail (P.seg a ⟨k + 1, hk1⟩) = G_sub.head (P.seg a ⟨k, hk⟩) :=
        P.chain a k hk1
      rw [hc]
      ring
  have hlast : P.len a - 1 < P.len a := Nat.sub_lt (P.len_pos a) Nat.zero_lt_one
  have hsum_eq : ∑ i : Fin (P.len a), (q (G_sub.tail (P.seg a i)) - q (G_sub.head (P.seg a i))) =
      ∑ i ∈ Finset.range (P.len a - 1 + 1),
        (if h : i < P.len a then
          q (G_sub.tail (P.seg a ⟨i, h⟩)) - q (G_sub.head (P.seg a ⟨i, h⟩))
        else 0) := by
    have hlen : P.len a - 1 + 1 = P.len a := Nat.sub_add_cancel (P.len_pos a)
    rw [hlen, ← Fin.sum_univ_eq_sum_range (fun i =>
      if h : i < P.len a then
        q (G_sub.tail (P.seg a ⟨i, h⟩)) - q (G_sub.head (P.seg a ⟨i, h⟩))
      else 0)]
    apply Finset.sum_congr rfl
    intro i _
    simp [i.isLt]
  rw [hsum_eq, haux (P.len a - 1) hlast]
  exact congrArg (fun x => q (P.embedV (G_res.tail a)) - q x) (P.head_last a)

/-- **Path-Subdivision Potential Telescoping**: for any flow `g` on `G_res` and any
potentials `q` on `G_sub`,
`∑_{e' ∈ G_sub} (liftFlow g)(e') * (q(tail e') - q(head e')) = ∑_{a ∈ G_res} g(a) * (q(embedV(tail a)) - q(embedV(head a)))`. -/
theorem potential_telescope (P : PathSubdivision G_res G_sub)
    (g : Fin m_res → ℝ) (q : Fin n_sub → ℝ) :
    ∑ e' : Fin m_sub, P.liftFlow g e' * (q (G_sub.tail e') - q (G_sub.head e')) =
      ∑ a : Fin m_res, g a * (q (P.embedV (G_res.tail a)) - q (P.embedV (G_res.head a))) := by
  have hpart : ∑ e' : Fin m_sub, P.liftFlow g e' * (q (G_sub.tail e') - q (G_sub.head e')) =
      ∑ a : Fin m_res, ∑ i : Fin (P.len a),
        g a * (q (G_sub.tail (P.seg a i)) - q (G_sub.head (P.seg a i))) := by
    rw [← Fintype.sum_equiv P.arcEquiv
      (fun p => P.liftFlow g (P.arcEquiv p) *
        (q (G_sub.tail (P.arcEquiv p)) - q (G_sub.head (P.arcEquiv p))))
      (fun e' => P.liftFlow g e' * (q (G_sub.tail e') - q (G_sub.head e')))
      (fun _ => rfl)]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i _
    change P.liftFlow g (P.seg a i) *
      (q (G_sub.tail (P.seg a i)) - q (G_sub.head (P.seg a i))) = _
    rw [P.liftFlow_seg]
  rw [hpart]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, P.potential_telescope_arc q a]

/-- **Path-Subdivision Circulation Lifting**: any circulation `g` on `G_res` within box
bounds `[ℓ, u]` lifts to a circulation `P.liftFlow g` on `G_sub` preserving exact flow
conservation at every vertex (original and internal) and the same box bounds on every
subdivided arc. -/
theorem lift_circulation (P : PathSubdivision G_res G_sub)
    {g : Fin m_res → ℝ} (hbal : ∀ v : Fin n_res, G_res.inFlow g v = G_res.outFlow g v)
    {ℓ u : Fin m_res → ℝ} (hlo : ∀ a, ℓ a ≤ g a) (hhi : ∀ a, g a ≤ u a) :
    (∀ w : Fin n_sub, G_sub.inFlow (P.liftFlow g) w = G_sub.outFlow (P.liftFlow g) w) ∧
    (∀ e' : Fin m_sub, ℓ (P.parent e') ≤ P.liftFlow g e' ∧ P.liftFlow g e' ≤ u (P.parent e')) := by
  constructor
  · intro w
    let q : Fin n_sub → ℝ := fun x => if x = w then 1 else 0
    have htele := P.potential_telescope g q
    have hlhs : ∑ e' : Fin m_sub, P.liftFlow g e' * (q (G_sub.tail e') - q (G_sub.head e')) =
        G_sub.outFlow (P.liftFlow g) w - G_sub.inFlow (P.liftFlow g) w := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← G_sub.sum_outFlow_mul (P.liftFlow g) q, ← G_sub.sum_inFlow_mul (P.liftFlow g) q]
      have h1 : ∑ x : Fin n_sub, q x * G_sub.outFlow (P.liftFlow g) x =
          G_sub.outFlow (P.liftFlow g) w := by
        rw [Finset.sum_eq_single w]
        · simp [q]
        · intro x _ hxw; simp [q, hxw]
        · intro h; exact absurd (Finset.mem_univ w) h
      have h2 : ∑ x : Fin n_sub, q x * G_sub.inFlow (P.liftFlow g) x =
          G_sub.inFlow (P.liftFlow g) w := by
        rw [Finset.sum_eq_single w]
        · simp [q]
        · intro x _ hxw; simp [q, hxw]
        · intro h; exact absurd (Finset.mem_univ w) h
      rw [h1, h2]
    have hrhs : ∑ a : Fin m_res,
        g a * (q (P.embedV (G_res.tail a)) - q (P.embedV (G_res.head a))) = 0 := by
      let q_res : Fin n_res → ℝ := fun v => q (P.embedV v)
      calc
        ∑ a : Fin m_res, g a * (q_res (G_res.tail a) - q_res (G_res.head a))
            = (∑ a : Fin m_res, g a * q_res (G_res.tail a)) -
              (∑ a : Fin m_res, g a * q_res (G_res.head a)) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
        _ = (∑ v : Fin n_res, q_res v * G_res.outFlow g v) -
            (∑ v : Fin n_res, q_res v * G_res.inFlow g v) := by
              rw [G_res.sum_outFlow_mul, G_res.sum_inFlow_mul]
        _ = 0 := by
              have heq : ∑ v : Fin n_res, q_res v * G_res.outFlow g v =
                  ∑ v : Fin n_res, q_res v * G_res.inFlow g v :=
                Finset.sum_congr rfl (fun v _ => by rw [hbal v])
              linarith
    linarith
  · intro e'
    exact ⟨hlo (P.parent e'), hhi (P.parent e')⟩

/-- **Path-Subdivision Exact Dual Preservation Lemma**:
In a path-subdivided quadratic-over-linear flow instance on `(H, G_sub)` where each arc
`e ∈ E_H` is paired with a unique subdivided arc `φ_sub e ∈ E(G_sub)` whose parent is
`φ e = P.parent (φ_sub e) ∈ E(G_res)`, for any potentials `(p, q_sub)` and any feasible
circulation `gTilde` on `G_res`, the path-subdivided Lagrangian dual at `(p, q_sub)` is
bounded above by the exact un-subdivided dual:
`∑_v p(v) b(v) + ∑_{e ∈ E_H} arcDual (w e * gTilde (φ e)) M (p(head e) - p(tail e))`,
and when box `M` is non-binding, by
`∑_v p(v) b(v) - (1/2) ∑_{e ∈ E_H} w e * gTilde (φ e) * max(0, p(head e) - p(tail e))²`. -/
theorem qol_dual_le {n_H m_H : ℕ} (H : Digraph n_H m_H)
    (P : PathSubdivision G_res G_sub)
    (φ_sub : Fin m_H → Fin m_sub) (w : Fin m_H → ℝ) (b : Fin n_H → ℝ)
    (ℓ u : Fin m_res → ℝ) (M : ℝ)
    (p : Fin n_H → ℝ) (q_sub : Fin n_sub → ℝ)
    (dualVal : ℝ)
    (hdual_le : ∀ (h : Fin m_H → ℝ) (g_sub : Fin m_sub → ℝ),
      (∀ e, 0 ≤ h e ∧ h e ≤ M) →
      (∀ e', ℓ (P.parent e') ≤ g_sub e' ∧ g_sub e' ≤ u (P.parent e')) →
      dualVal ≤
        (∑ e : Fin m_H, (h e) ^ 2 / (2 * (w e * g_sub (φ_sub e)))) +
        (∑ v : Fin n_H, p v * b v) -
        (∑ e : Fin m_H, (p (H.head e) - p (H.tail e)) * h e) +
        (∑ e' : Fin m_sub, g_sub e' * (q_sub (G_sub.tail e') - q_sub (G_sub.head e'))))
    {gTilde : Fin m_res → ℝ}
    (hbal : ∀ v : Fin n_res, G_res.inFlow gTilde v = G_res.outFlow gTilde v)
    (hlo : ∀ a, ℓ a ≤ gTilde a) (hhi : ∀ a, gTilde a ≤ u a)
    (_hwg_pos : ∀ e : Fin m_H, 0 < w e * gTilde (P.parent (φ_sub e)))
    (hM_nn : 0 ≤ M) :
    dualVal ≤ (∑ v : Fin n_H, p v * b v) +
      ∑ e : Fin m_H,
        arcDual (w e * gTilde (P.parent (φ_sub e))) M (p (H.head e) - p (H.tail e)) := by
  let hStar : Fin m_H → ℝ := fun e =>
    min M (max 0 (w e * gTilde (P.parent (φ_sub e)) * (p (H.head e) - p (H.tail e))))
  have hh_bounds : ∀ e, 0 ≤ hStar e ∧ hStar e ≤ M := fun e =>
    ⟨le_min hM_nn (le_max_left _ _), min_le_left _ _⟩
  have hlift := P.lift_circulation hbal hlo hhi
  have hbound := hdual_le hStar (P.liftFlow gTilde) hh_bounds hlift.2
  have hq_zero : ∑ e' : Fin m_sub,
      P.liftFlow gTilde e' * (q_sub (G_sub.tail e') - q_sub (G_sub.head e')) = 0 := by
    rw [P.potential_telescope]
    let q_res : Fin n_res → ℝ := fun v => q_sub (P.embedV v)
    calc
      ∑ a : Fin m_res, gTilde a * (q_res (G_res.tail a) - q_res (G_res.head a))
          = (∑ a : Fin m_res, gTilde a * q_res (G_res.tail a)) -
            (∑ a : Fin m_res, gTilde a * q_res (G_res.head a)) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
      _ = (∑ v : Fin n_res, q_res v * G_res.outFlow gTilde v) -
          (∑ v : Fin n_res, q_res v * G_res.inFlow gTilde v) := by
            rw [G_res.sum_outFlow_mul, G_res.sum_inFlow_mul]
      _ = 0 := by
            have heq : ∑ v : Fin n_res, q_res v * G_res.outFlow gTilde v =
                ∑ v : Fin n_res, q_res v * G_res.inFlow gTilde v :=
              Finset.sum_congr rfl (fun v _ => by rw [hbal v])
            linarith
  rw [hq_zero, add_zero] at hbound
  have heval : (∑ e : Fin m_H, (hStar e) ^ 2 / (2 * (w e * P.liftFlow gTilde (φ_sub e)))) -
      (∑ e : Fin m_H, (p (H.head e) - p (H.tail e)) * hStar e) =
      ∑ e : Fin m_H,
        arcDual (w e * gTilde (P.parent (φ_sub e))) M (p (H.head e) - p (H.tail e)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [arcDual, hStar, liftFlow]
  linarith

/-- Non-binding specialization of `PathSubdivision.qol_dual_le`. -/
theorem qol_dual_le_nonbinding {n_H m_H : ℕ} (H : Digraph n_H m_H)
    (P : PathSubdivision G_res G_sub)
    (φ_sub : Fin m_H → Fin m_sub) (w : Fin m_H → ℝ) (b : Fin n_H → ℝ)
    (ℓ u : Fin m_res → ℝ) (M : ℝ)
    (p : Fin n_H → ℝ) (q_sub : Fin n_sub → ℝ)
    (dualVal : ℝ)
    (hdual_le : ∀ (h : Fin m_H → ℝ) (g_sub : Fin m_sub → ℝ),
      (∀ e, 0 ≤ h e ∧ h e ≤ M) →
      (∀ e', ℓ (P.parent e') ≤ g_sub e' ∧ g_sub e' ≤ u (P.parent e')) →
      dualVal ≤
        (∑ e : Fin m_H, (h e) ^ 2 / (2 * (w e * g_sub (φ_sub e)))) +
        (∑ v : Fin n_H, p v * b v) -
        (∑ e : Fin m_H, (p (H.head e) - p (H.tail e)) * h e) +
        (∑ e' : Fin m_sub, g_sub e' * (q_sub (G_sub.tail e') - q_sub (G_sub.head e'))))
    {gTilde : Fin m_res → ℝ}
    (hbal : ∀ v : Fin n_res, G_res.inFlow gTilde v = G_res.outFlow gTilde v)
    (hlo : ∀ a, ℓ a ≤ gTilde a) (hhi : ∀ a, gTilde a ≤ u a)
    (hwg_pos : ∀ e : Fin m_H, 0 < w e * gTilde (P.parent (φ_sub e)))
    (hM_nn : 0 ≤ M)
    (hnb : ∀ e : Fin m_H,
      w e * gTilde (P.parent (φ_sub e)) * max 0 (p (H.head e) - p (H.tail e)) ≤ M) :
    dualVal ≤ (∑ v : Fin n_H, p v * b v) -
      (1 / 2 : ℝ) * ∑ e : Fin m_H,
        w e * gTilde (P.parent (φ_sub e)) * (max 0 (p (H.head e) - p (H.tail e))) ^ 2 := by
  have h1 := P.qol_dual_le H φ_sub w b ℓ u M p q_sub dualVal hdual_le hbal hlo hhi hwg_pos hM_nn
  have h2 : ∑ e : Fin m_H,
      arcDual (w e * gTilde (P.parent (φ_sub e))) M (p (H.head e) - p (H.tail e)) =
      -(1 / 2 : ℝ) * ∑ e : Fin m_H,
        w e * gTilde (P.parent (φ_sub e)) * (max 0 (p (H.head e) - p (H.tail e))) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [arcDual_nonbinding_eq (hwg_pos e) (hnb e)]
    ring
  linarith

end PathSubdivision

/-! ## Lemma 6.1: Two-Outcome Decoding Theorem -/

/-- Scalar Fenchel inequality used in Lemma 6.1 Case 1:
for `t ≥ 0`, `a > 0`, and any `s : ℝ`, `t * s - (1/2) * a * max(0, s)² ≤ (1/2) * t² / a`. -/
theorem scalar_fenchel_nonneg {t a s : ℝ} (ht : 0 ≤ t) (ha : 0 < a) :
    t * s - (1 / 2 : ℝ) * a * (max 0 s) ^ 2 ≤ (1 / 2 : ℝ) * (t ^ 2 / a) := by
  by_cases hs : 0 ≤ s
  · rw [max_eq_right hs]
    have hsq : 0 ≤ (t - a * s) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by linarith)
    have hident : (1 / 2 : ℝ) * (t ^ 2 / a) - (t * s - (1 / 2 : ℝ) * a * s ^ 2) =
        (t - a * s) ^ 2 / (2 * a) := by
      field_simp [ne_of_gt ha]; ring
    linarith
  · push Not at hs
    rw [max_eq_left (le_of_lt hs)]
    have hts : t * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (le_of_lt hs)
    have hrhs : 0 ≤ (1 / 2 : ℝ) * (t ^ 2 / a) := by positivity
    linarith

/-- Helper: scaling invariance of `embedQuadForm` under scalar multiplication. -/
theorem embedQuadForm_smul {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (σ ε₀ κ : ℝ) (x : Fin m → ℝ) (d : Fin n → ℝ) (α : ℝ) (z : Fin n → Fin k → ℝ) :
    embedQuadForm G π σ ε₀ κ x d (fun v j => α * z v j) =
      α ^ 2 * embedQuadForm G π σ ε₀ κ x d z := by
  unfold embedQuadForm normSq sqDist vecNormSq
  have h1 : ∑ v : Fin n, π v * ∑ j : Fin k, (α * z v j) ^ 2 =
      α ^ 2 * ∑ v : Fin n, π v * ∑ j : Fin k, (z v j) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have hi : ∑ j : Fin k, (α * z v j) ^ 2 = α ^ 2 * ∑ j : Fin k, (z v j) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hi]; ring
  have h2 : ∑ e : Fin m, x e * ∑ j : Fin k, (α * z (G.tail e) j - α * z (G.head e) j) ^ 2 =
      α ^ 2 * ∑ e : Fin m, x e * ∑ j : Fin k, (z (G.tail e) j - z (G.head e) j) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have hi : ∑ j : Fin k, (α * z (G.tail e) j - α * z (G.head e) j) ^ 2 =
        α ^ 2 * ∑ j : Fin k, (z (G.tail e) j - z (G.head e) j) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hi]; ring
  have h3 : ∑ v : Fin n, d v * ∑ j : Fin k, (α * z v j) ^ 2 =
      α ^ 2 * ∑ v : Fin n, d v * ∑ j : Fin k, (z v j) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have hi : ∑ j : Fin k, (α * z v j) ^ 2 = α ^ 2 * ∑ j : Fin k, (z v j) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hi]; ring
  rw [h1, h2, h3]
  ring

/-- Helper: scaling of `embedCost` under scalar multiplication `f ↦ α • f`. -/
theorem embedCost_smul {n m k : ℕ} (G : Digraph n m) (c : Capacities G)
    (α : ℝ) (f : Fin n → Fin k → ℝ) :
    embedCost G c (fun v j => α * f v j) = α ^ 2 * embedCost G c f := by
  have hsq : ∀ u v : Fin n, sqDist (fun w j => α * f w j) u v = α ^ 2 * sqDist f u v := by
    intro u v
    simp only [sqDist, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  apply le_antisymm
  · apply embedCost_le
    intro x hx
    simp_rw [hsq]
    have hpull : ∑ e : Fin m, x e * (α ^ 2 * sqDist f (G.tail e) (G.head e)) =
        α ^ 2 * ∑ e : Fin m, x e * sqDist f (G.tail e) (G.head e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _; ring
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (le_embedCost G c f hx) (sq_nonneg α)
  · by_cases hα : α = 0
    · subst hα
      simp [embedCost_nonneg]
    · have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
      rw [← le_div_iff₀' hα2]
      apply embedCost_le
      intro x hx
      rw [le_div_iff₀' hα2]
      have hpull : α ^ 2 * ∑ e : Fin m, x e * sqDist f (G.tail e) (G.head e) =
          ∑ e : Fin m, x e * sqDist (fun w j => α * f w j) (G.tail e) (G.head e) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        rw [hsq]; ring
      rw [hpull]
      exact le_embedCost G c (fun w j => α * f w j) hx

/-- **Lemma 6.1 Two-Outcome Decoding Theorem**:
Given a centred sketch `fHat : Fin n → Fin k → ℝ` with `‖fHat‖_π² ∈ [1 - ζ, 1 + ζ]`
(`0 < ε₀ ≤ 1/32`, `0 < ζ ≤ ε₀/4`), a decoded pair `(x, d) ∈ D` whose resource quadratic
form `Q_g` satisfies Lemma 6.2(2) (`Q_g(z') ≤ (1 + ε₀/4) Q_{x,d}(z')`), a primal flow
energy `E` satisfying weak duality against `Q_g`, and dual potential embedding `z`
satisfying the `(1 + ε₀/4) * dual + ε₀/64` QOL guarantee against Lemma 6.2(3):

- **Case 1 (`E ≤ 1/2 - (3/2) ε₀`)**: `⟨H_{x,d}, F̂⟩ > 1/2 + (3/4) ε₀`.
- **Case 2 (`E > 1/2 - (3/2) ε₀`)**: the centred map `fTilde(v) := z(v) - ∑_u π(u) z(u)` is
  nonzero (`0 < ‖fTilde‖_π²`), and its normalization `f := fTilde / ‖fTilde‖_π` is `(8 κ / ε₀)`-balanced
  with `embedCost G c f ≤ (1 + 11 ε₀) σ`.

*Note on the constant `11` vs `6`*: In the paper's Lemma 6.1 proof, the algebra step
`(1 + ε₀/4)/(1/2 - 2 ε₀) - 1 = (1/2 + 9 ε₀/4)/(1/2 - 2 ε₀)` equals
`1 + (17 ε₀/4)/(1/2 - 2 ε₀)` rather than `1 + (9 ε₀/4)/(1/2 - 2 ε₀)`, giving the exact
sharp bound `1 + 11 ε₀` for all `ε₀ ∈ (0, 1/32]` (and `1 + 11 ε₀ ≤ 1 + ε` still holds
unchanged in Lemma 5.3 with `ε₀ = ε / 32`). -/
theorem qol_two_outcome_decoding {n m k : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {σ ε₀ ζ κ E : ℝ}
    (hσ : 0 < σ) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 32)
    (hζ_le : ζ ≤ ε₀ / 4) (hκ : 0 < κ)
    {fHat z : Fin n → Fin k → ℝ} (hfHat_cent : IsCentred π fHat)
    (hfHat_lo : 1 - ζ ≤ normSq π fHat) (hfHat_hi : normSq π fHat ≤ 1 + ζ)
    {x : Fin m → ℝ} {d : Fin n → ℝ} (hxd : IsInDomainD G c x d)
    (Q_g : (Fin n → Fin k → ℝ) → ℝ)
    (hQ_g_upper : ∀ z' : Fin n → Fin k → ℝ,
      Q_g z' ≤ (1 + ε₀ / 4) * embedQuadForm G π σ ε₀ κ x d z')
    (hprimal_weak : ∀ z' : Fin n → Fin k → ℝ,
      (∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * z' v j) - (1 / 2 : ℝ) * Q_g z' ≤
        (1 / 2 : ℝ) * E)
    (hdual_qol : ∀ (x' : Fin m → ℝ) (d' : Fin n → ℝ), IsInDomainD G c x' d' →
      (1 / 2 : ℝ) * E ≤
        (1 + ε₀ / 4) *
          ((∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * z v j) -
            (1 / 2 : ℝ) *
              (normSq π z +
                (1 - ε₀ / 4) * (embedQuadForm G π σ ε₀ κ x' d' z - normSq π z))) +
        ε₀ / 64) :
    (E ≤ 1 / 2 - (3 / 2 : ℝ) * ε₀ →
      1 / 2 + (3 / 4 : ℝ) * ε₀ <
        (compressedLoss G π σ ε₀ κ x d * gramMatrix fHat).trace) ∧
    (1 / 2 - (3 / 2 : ℝ) * ε₀ < E →
      let zBar : Fin k → ℝ := fun j => ∑ u : Fin n, π u * z u j
      let fTilde : Fin n → Fin k → ℝ := fun v j => z v j - zBar j
      let f : Fin n → Fin k → ℝ := fun v j => fTilde v j / Real.sqrt (normSq π fTilde)
      IsCentred π fTilde ∧
      0 < normSq π fTilde ∧
      IsBalanced π (8 * κ / ε₀) f ∧
      embedCost G c f ≤ (1 + 11 * ε₀) * σ) := by
  constructor
  · -- Case 1: E ≤ 1/2 - (3/2) ε₀
    intro hE_le
    set α : ℝ := (1 + ε₀ / 4)⁻¹
    have hα_pos : 0 < α := inv_pos.mpr (by linarith)
    have h1e_pos : 0 < 1 + ε₀ / 4 := by linarith
    -- Evaluate at z̃ = optimal maximizer of Lemma 5.2(3), scaled by α.
    let zStar : Fin n → Fin k → ℝ :=
      fun v j => ((piDiag π + regLaplacian G σ ε₀ κ x d)⁻¹ *ᵥ (fun u => π u * fHat u j)) v
    let z' : Fin n → Fin k → ℝ := fun v j => α * zStar v j
    have hweak := hprimal_weak z'
    have hQg := hQ_g_upper z'
    have hQ_scale : embedQuadForm G π σ ε₀ κ x d z' =
        α ^ 2 * embedQuadForm G π σ ε₀ κ x d zStar :=
      embedQuadForm_smul G π σ ε₀ κ x d α zStar
    have hQg_le : Q_g z' ≤ α * embedQuadForm G π σ ε₀ κ x d zStar := by
      have hmul : (1 + ε₀ / 4) * (α ^ 2 * embedQuadForm G π σ ε₀ κ x d zStar) =
          α * embedQuadForm G π σ ε₀ κ x d zStar := by
        simp only [α]
        field_simp [ne_of_gt h1e_pos]
      rw [hQ_scale] at hQg
      linarith only [hQg, hmul]
    have hlin : ∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * z' v j =
        α * ∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * zStar v j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have hi : ∑ j : Fin k, fHat v j * z' v j = α * ∑ j : Fin k, fHat v j * zStar v j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; simp [z']; ring
      rw [hi]; ring
    have hopt := compressedLoss_variational_dual_eq G π hσ (le_of_lt hε₀_pos) hκ
      hxd.circ.nonneg hxd.d_nonneg fHat
    have hstep1 : α * ((1 / 2 : ℝ) * (normSq π fHat -
        (compressedLoss G π σ ε₀ κ x d * gramMatrix fHat).trace)) ≤ (1 / 2 : ℝ) * E := by
      have hsub : α * ((∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * zStar v j) -
          (1 / 2 : ℝ) * embedQuadForm G π σ ε₀ κ x d zStar) ≤ (1 / 2 : ℝ) * E := by
        linarith
      rwa [hopt] at hsub
    have hstep2 : normSq π fHat - (compressedLoss G π σ ε₀ κ x d * gramMatrix fHat).trace ≤
        (1 + ε₀ / 4) * E := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 (le_of_lt h1e_pos)
      have hcancel : (1 + ε₀ / 4) * (α * ((1 / 2 : ℝ) *
          (normSq π fHat - (compressedLoss G π σ ε₀ κ x d * gramMatrix fHat).trace))) =
          (1 / 2 : ℝ) * (normSq π fHat - (compressedLoss G π σ ε₀ κ x d * gramMatrix fHat).trace) := by
        simp only [α]; field_simp [ne_of_gt h1e_pos]
      linarith
    nlinarith
  · -- Case 2: E > 1/2 - (3/2) ε₀
    intro hE_gt
    let zBar : Fin k → ℝ := fun j => ∑ u : Fin n, π u * z u j
    let fTilde : Fin n → Fin k → ℝ := fun v j => z v j - zBar j
    let f : Fin n → Fin k → ℝ := fun v j => fTilde v j / Real.sqrt (normSq π fTilde)
    set B : ℝ := ∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * z v j
    set c₀ : ℝ := 1 / 4 - ε₀
    have hc₀_pos : 0 < c₀ := by simp only [c₀]; linarith
    have h1e_pos : 0 < 1 + ε₀ / 4 := by linarith
    have h1me_pos : 0 < 1 - ε₀ / 4 := by linarith
    -- For every (x', d') ∈ D, bound the effective quadratic form by B² / (1/2 - 2 ε₀).
    have hQeff_bound : ∀ (x' : Fin m → ℝ) (d' : Fin n → ℝ), IsInDomainD G c x' d' →
        0 < B ∧
        normSq π z + (1 - ε₀ / 4) *
          ((1 / σ) * (∑ e : Fin m, x' e * sqDist z (G.tail e) (G.head e)) +
            (ε₀ / κ) * (∑ v : Fin n, d' v * vecNormSq (z v))) ≤
          B ^ 2 / (1 / 2 - 2 * ε₀) := by
      intro x' d' hxd'
      set Q_eff : ℝ := normSq π z + (1 - ε₀ / 4) *
        ((1 / σ) * (∑ e : Fin m, x' e * sqDist z (G.tail e) (G.head e)) +
          (ε₀ / κ) * (∑ v : Fin n, d' v * vecNormSq (z v)))
      have hQ_eq : normSq π z +
          (1 - ε₀ / 4) * (embedQuadForm G π σ ε₀ κ x' d' z - normSq π z) = Q_eff := by
        unfold embedQuadForm
        simp only [Q_eff]
        ring
      have hQ_nn : 0 ≤ Q_eff := by
        have h1 : 0 ≤ normSq π z :=
          Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (vecNormSq_nonneg _))
        have h2 : 0 ≤ ∑ e : Fin m, x' e * sqDist z (G.tail e) (G.head e) :=
          Finset.sum_nonneg (fun e _ => mul_nonneg (hxd'.circ.nonneg e) (sqDist_nonneg _ _ _))
        have h3 : 0 ≤ ∑ v : Fin n, d' v * vecNormSq (z v) :=
          Finset.sum_nonneg (fun v _ => mul_nonneg (hxd'.d_nonneg v) (vecNormSq_nonneg _))
        have h4 : 0 ≤ (1 / σ) * (∑ e : Fin m, x' e * sqDist z (G.tail e) (G.head e)) :=
          mul_nonneg (by positivity) h2
        have h5 : 0 ≤ (ε₀ / κ) * (∑ v : Fin n, d' v * vecNormSq (z v)) :=
          mul_nonneg (by positivity) h3
        exact add_nonneg h1 (mul_nonneg (le_of_lt h1me_pos) (add_nonneg h4 h5))
      have hdq := hdual_qol x' d' hxd'
      rw [hQ_eq] at hdq
      have hB_gap : c₀ < B - (1 / 2 : ℝ) * Q_eff := by
        have hnum : (1 + ε₀ / 4) * c₀ < (1 + ε₀ / 4) * (B - (1 / 2 : ℝ) * Q_eff) := by
          simp only [c₀]
          nlinarith only [hε₀_pos, hε₀_le, hE_gt, hdq]
        exact lt_of_mul_lt_mul_left hnum (le_of_lt h1e_pos)
      have hB_pos : 0 < B := by linarith only [hc₀_pos, hB_gap, hQ_nn]
      have hamgm : 2 * c₀ * Q_eff ≤ B ^ 2 := by
        nlinarith only [hB_gap, hc₀_pos, hQ_nn, sq_nonneg ((1 / 2 : ℝ) * Q_eff - c₀)]
      have h2c : 2 * c₀ = 1 / 2 - 2 * ε₀ := by simp only [c₀]; ring
      have h2c_pos : 0 < 1 / 2 - 2 * ε₀ := by linarith only [hε₀_le]
      rw [h2c] at hamgm
      exact ⟨hB_pos, (le_div_iff₀ h2c_pos).mpr (by linarith only [hamgm])⟩
    have hB_pos : 0 < B := (hQeff_bound x d hxd).1
    -- Centring of fTilde
    have hfTilde_cent : IsCentred π fTilde := by
      intro j
      simp only [fTilde, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, π.sum_eq_one, one_mul]
      simp [zBar]
    -- B = ∑ v, π v ⟨fHat v, fTilde v⟩ because fHat is centred
    have hB_eq : B = ∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * fTilde v j := by
      have hzero : ∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * zBar j = 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j _
        have hpull : ∑ v : Fin n, π v * (fHat v j * zBar j) =
            (∑ v : Fin n, π v * fHat v j) * zBar j := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro v _; ring
        rw [hpull, hfHat_cent j, zero_mul]
      have hsub : ∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * fTilde v j =
          B - ∑ v : Fin n, π v * ∑ j : Fin k, fHat v j * zBar j := by
        simp only [fTilde, B, mul_sub, Finset.sum_sub_distrib]
      linarith
    -- Cauchy-Schwarz: B² ≤ normSq π fHat * normSq π fTilde
    have hB_sq_le : B ^ 2 ≤ normSq π fHat * normSq π fTilde := by
      let a : Fin n × Fin k → ℝ := fun p => Real.sqrt (π p.1) * fHat p.1 p.2
      let b' : Fin n × Fin k → ℝ := fun p => Real.sqrt (π p.1) * fTilde p.1 p.2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin k)) a b'
      have hsum_ab : ∑ p : Fin n × Fin k, a p * b' p = B := by
        rw [hB_eq, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hsq : Real.sqrt (π v) * Real.sqrt (π v) = π v :=
          Real.mul_self_sqrt (le_of_lt (π.pos v))
        calc
          a (v, j) * b' (v, j) = (Real.sqrt (π v) * Real.sqrt (π v)) * (fHat v j * fTilde v j) := by
            simp only [a, b']; ring
          _ = π v * (fHat v j * fTilde v j) := by rw [hsq]
      have hsum_a2 : ∑ p : Fin n × Fin k, (a p) ^ 2 = normSq π fHat := by
        rw [Fintype.sum_prod_type]
        unfold normSq vecNormSq
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [a, mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]
      have hsum_b2 : ∑ p : Fin n × Fin k, (b' p) ^ 2 = normSq π fTilde := by
        rw [Fintype.sum_prod_type]
        unfold normSq vecNormSq
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [b', mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]
      rwa [hsum_ab, hsum_a2, hsum_b2] at hcs
    have hfHat_nn : 0 ≤ normSq π fHat :=
      Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (vecNormSq_nonneg _))
    have hfTilde_nn : 0 ≤ normSq π fTilde :=
      Finset.sum_nonneg (fun v _ => mul_nonneg (le_of_lt (π.pos v)) (vecNormSq_nonneg _))
    have hfTilde_pos : 0 < normSq π fTilde := by
      by_contra hle
      push Not at hle
      have h0 : normSq π fTilde = 0 := le_antisymm hle hfTilde_nn
      rw [h0, mul_zero] at hB_sq_le
      nlinarith
    have hB_sq_hi : B ^ 2 ≤ (1 + ε₀ / 4) * normSq π fTilde := by
      have h1 : normSq π fHat ≤ 1 + ε₀ / 4 := by linarith
      exact hB_sq_le.trans (mul_le_mul_of_nonneg_right h1 hfTilde_nn)
    -- Pythagoras: normSq π fTilde ≤ normSq π z
    have hpyth : normSq π fTilde ≤ normSq π z := by
      have heq : normSq π z = normSq π fTilde + vecNormSq zBar := by
        unfold normSq vecNormSq
        have hcross : ∑ v : Fin n, π v * ∑ j : Fin k, fTilde v j * zBar j = 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_eq_zero
          intro j _
          have hpull : ∑ v : Fin n, π v * (fTilde v j * zBar j) =
              (∑ v : Fin n, π v * fTilde v j) * zBar j := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro v _; ring
          rw [hpull, hfTilde_cent j, zero_mul]
        have h1 : ∑ v : Fin n, π v * ∑ j : Fin k, (z v j) ^ 2 =
            (∑ v : Fin n, π v * ∑ j : Fin k, (fTilde v j) ^ 2) +
            2 * (∑ v : Fin n, π v * ∑ j : Fin k, fTilde v j * zBar j) +
            (∑ v : Fin n, π v * ∑ j : Fin k, (zBar j) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro v _
          have hi : ∑ j : Fin k, (z v j) ^ 2 =
              (∑ j : Fin k, (fTilde v j) ^ 2) + 2 * (∑ j : Fin k, fTilde v j * zBar j) +
              (∑ j : Fin k, (zBar j) ^ 2) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            simp only [fTilde]; ring
          rw [hi]; ring
        have hlast : ∑ v : Fin n, π v * ∑ j : Fin k, (zBar j) ^ 2 =
            ∑ j : Fin k, (zBar j) ^ 2 := by
          rw [← Finset.sum_mul, π.sum_eq_one, one_mul]
        linarith
      linarith [vecNormSq_nonneg zBar]
    -- Translation invariance: embedCost G c fTilde = embedCost G c z
    have hcost_eq : embedCost G c fTilde = embedCost G c z := by
      unfold embedCost
      congr 1
      funext e
      unfold sqDist
      apply Finset.sum_congr rfl
      intro j _
      simp only [fTilde]; ring
    -- Pick v_max maximizing vecNormSq (z v).
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr π.nonempty
    obtain ⟨vMax, _, hvMax⟩ := Finset.exists_max_image Finset.univ (fun v => vecNormSq (z v)) hne_univ
    -- Bound vecNormSq (fTilde v) ≤ 4 * vecNormSq (z vMax) for all v.
    have hfTilde_vnorm : ∀ v : Fin n, vecNormSq (fTilde v) ≤ 4 * vecNormSq (z vMax) := by
      intro v
      have hzBar_le : vecNormSq zBar ≤ vecNormSq (z vMax) := by
        have hjensen : vecNormSq zBar ≤ normSq π z := by
          unfold vecNormSq normSq
          have h1 : ∀ j : Fin k, (zBar j) ^ 2 ≤ ∑ u : Fin n, π u * (z u j) ^ 2 := by
            intro j
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
              (fun u => Real.sqrt (π u)) (fun u => Real.sqrt (π u) * z u j)
            have hl : ∑ u : Fin n, Real.sqrt (π u) * (Real.sqrt (π u) * z u j) = zBar j := by
              unfold zBar
              apply Finset.sum_congr rfl
              intro u _
              have hsq : Real.sqrt (π u) * Real.sqrt (π u) = π u :=
                Real.mul_self_sqrt (le_of_lt (π.pos u))
              rw [← mul_assoc, hsq]
            have hr1 : ∑ u : Fin n, (Real.sqrt (π u)) ^ 2 = 1 := by
              calc
                ∑ u : Fin n, (Real.sqrt (π u)) ^ 2 = ∑ u : Fin n, π u :=
                  Finset.sum_congr rfl (fun u _ => Real.sq_sqrt (le_of_lt (π.pos u)))
                _ = 1 := π.sum_eq_one
            have hr2 : ∑ u : Fin n, (Real.sqrt (π u) * z u j) ^ 2 =
                ∑ u : Fin n, π u * (z u j) ^ 2 := by
              apply Finset.sum_congr rfl
              intro u _
              rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos u))]
            rw [hl, hr1, one_mul, hr2] at hcs
            exact hcs
          calc
            ∑ j : Fin k, (zBar j) ^ 2 ≤ ∑ j : Fin k, ∑ u : Fin n, π u * (z u j) ^ 2 :=
              Finset.sum_le_sum (fun j _ => h1 j)
            _ = ∑ u : Fin n, ∑ j : Fin k, π u * (z u j) ^ 2 := Finset.sum_comm
            _ = ∑ u : Fin n, π u * ∑ j : Fin k, (z u j) ^ 2 :=
              Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
        have hnorm_le : normSq π z ≤ vecNormSq (z vMax) := by
          unfold normSq
          calc
            ∑ u : Fin n, π u * vecNormSq (z u)
                ≤ ∑ u : Fin n, π u * vecNormSq (z vMax) :=
                  Finset.sum_le_sum (fun u _ =>
                    mul_le_mul_of_nonneg_left (hvMax u (Finset.mem_univ u)) (le_of_lt (π.pos u)))
            _ = (∑ u : Fin n, π u) * vecNormSq (z vMax) := (Finset.sum_mul _ _ _).symm
            _ = vecNormSq (z vMax) := by rw [π.sum_eq_one, one_mul]
        exact hjensen.trans hnorm_le
      have htri : vecNormSq (fTilde v) ≤ 2 * vecNormSq (z v) + 2 * vecNormSq zBar := by
        unfold vecNormSq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        simp only [fTilde]
        nlinarith [sq_nonneg (z v j + zBar j)]
      linarith [hvMax v (Finset.mem_univ v)]
    -- Take d' = indicator at vMax and supremum over x' ∈ C(G, c).
    let dMax : Fin n → ℝ := fun u => if u = vMax then 1 else 0
    have hdMax_nn : ∀ u, 0 ≤ dMax u := fun u => by simp only [dMax]; split_ifs <;> norm_num
    have hdMax_sum : ∑ u : Fin n, dMax u ≤ 1 := by
      have : ∑ u : Fin n, dMax u = 1 := by simp [dMax]
      linarith
    have hdMax_eval : ∑ u : Fin n, dMax u * vecNormSq (z u) = vecNormSq (z vMax) := by
      simp [dMax]
    have hsup_bound :
        normSq π z + (1 - ε₀ / 4) * (embedCost G c z / σ + (ε₀ / κ) * vecNormSq (z vMax)) ≤
          B ^ 2 / (1 / 2 - 2 * ε₀) := by
      have hle_circ : embedCost G c z ≤
          σ * ((B ^ 2 / (1 / 2 - 2 * ε₀) - normSq π z) / (1 - ε₀ / 4) -
            (ε₀ / κ) * vecNormSq (z vMax)) := by
        apply embedCost_le
        intro x' hx'
        have hb := (hQeff_bound x' dMax ⟨hx', hdMax_nn, hdMax_sum⟩).2
        rw [hdMax_eval] at hb
        have hstep : (1 / σ) * (∑ e : Fin m, x' e * sqDist z (G.tail e) (G.head e)) +
            (ε₀ / κ) * vecNormSq (z vMax) ≤
            (B ^ 2 / (1 / 2 - 2 * ε₀) - normSq π z) / (1 - ε₀ / 4) := by
          rw [le_div_iff₀ h1me_pos]
          linarith
        have hstep2 : (∑ e : Fin m, x' e * sqDist z (G.tail e) (G.head e)) / σ ≤
            (B ^ 2 / (1 / 2 - 2 * ε₀) - normSq π z) / (1 - ε₀ / 4) -
              (ε₀ / κ) * vecNormSq (z vMax) := by
          have : (1 / σ) * (∑ e : Fin m, x' e * sqDist z (G.tail e) (G.head e)) =
              (∑ e : Fin m, x' e * sqDist z (G.tail e) (G.head e)) / σ := by ring
          linarith
        exact (div_le_iff₀ hσ).mp hstep2 |>.trans_eq (by ring)
      have hdiv := (div_le_iff₀' hσ).mpr hle_circ
      have hmul := mul_le_mul_of_nonneg_left
        (show embedCost G c z / σ + (ε₀ / κ) * vecNormSq (z vMax) ≤
          (B ^ 2 / (1 / 2 - 2 * ε₀) - normSq π z) / (1 - ε₀ / 4) by linarith)
        (le_of_lt h1me_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt h1me_pos)] at hmul
      linarith
    -- Properties of normalized f = fTilde / √(normSq π fTilde).
    set s : ℝ := Real.sqrt (normSq π fTilde)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hfTilde_pos
    have hs_sq : s ^ 2 = normSq π fTilde := Real.sq_sqrt hfTilde_nn
    have hf_eq_smul : f = fun v j => s⁻¹ * fTilde v j := by
      funext v j; simp only [f, s, div_eq_inv_mul]
    have hf_cent : IsCentred π f := by
      intro j
      simp only [f, div_eq_inv_mul]
      have hpull : ∑ v : Fin n, π v * (s⁻¹ * fTilde v j) = s⁻¹ * ∑ v : Fin n, π v * fTilde v j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _; ring
      rw [hpull, hfTilde_cent j, mul_zero]
    have hf_unit : normSq π f = 1 := by
      unfold normSq vecNormSq
      have hpull : ∑ v : Fin n, π v * ∑ j : Fin k, (f v j) ^ 2 =
          (s ^ 2)⁻¹ * normSq π fTilde := by
        unfold normSq vecNormSq
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        have hi : ∑ j : Fin k, (f v j) ^ 2 = (s ^ 2)⁻¹ * ∑ j : Fin k, (fTilde v j) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          simp only [f, s, div_eq_inv_mul, mul_pow, inv_pow]
        rw [hi]; ring
      rw [hpull, hs_sq, inv_mul_cancel₀ (ne_of_gt hfTilde_pos)]
    have hf_cost : embedCost G c f = embedCost G c fTilde / normSq π fTilde := by
      rw [hf_eq_smul, embedCost_smul, inv_pow, hs_sq, div_eq_inv_mul]
    have hf_vnorm : ∀ v : Fin n, vecNormSq (f v) = vecNormSq (fTilde v) / normSq π fTilde := by
      intro v
      unfold vecNormSq
      simp only [f, div_pow, Real.sq_sqrt hfTilde_nn]
      rw [← Finset.sum_div]
    -- Combined bound on embedCost G c f / σ + (ε₀ / (4 κ)) * vecNormSq (f v)
    have h2e_pos : 0 < 1 / 2 - 2 * ε₀ := by linarith only [hε₀_le]
    have hcomb : ∀ v : Fin n,
        embedCost G c f / σ + (ε₀ / (4 * κ)) * vecNormSq (f v) ≤ 1 + 11 * ε₀ := by
      intro v
      have h1 : normSq π fTilde + (1 - ε₀ / 4) *
          (embedCost G c fTilde / σ + (ε₀ / (4 * κ)) * vecNormSq (fTilde v)) ≤
          ((1 + ε₀ / 4) / (1 / 2 - 2 * ε₀)) * normSq π fTilde := by
        have hv4 : (ε₀ / (4 * κ)) * vecNormSq (fTilde v) ≤ (ε₀ / κ) * vecNormSq (z vMax) := by
          have h := mul_le_mul_of_nonneg_left (hfTilde_vnorm v)
            (div_nonneg (le_of_lt hε₀_pos) (by positivity : (0 : ℝ) ≤ 4 * κ))
          have hrew : (ε₀ / (4 * κ)) * (4 * vecNormSq (z vMax)) = (ε₀ / κ) * vecNormSq (z vMax) := by
            field_simp [ne_of_gt hκ]
          exact h.trans_eq hrew
        have hB2 : B ^ 2 / (1 / 2 - 2 * ε₀) ≤ ((1 + ε₀ / 4) / (1 / 2 - 2 * ε₀)) * normSq π fTilde := by
          have hdiv := div_le_div_of_nonneg_right hB_sq_hi (le_of_lt h2e_pos)
          have hrew : (1 + ε₀ / 4) * normSq π fTilde / (1 / 2 - 2 * ε₀) =
              ((1 + ε₀ / 4) / (1 / 2 - 2 * ε₀)) * normSq π fTilde := by ring
          exact hdiv.trans_eq hrew
        have hstep_v : (1 - ε₀ / 4) * (embedCost G c z / σ + (ε₀ / (4 * κ)) * vecNormSq (fTilde v)) ≤
            (1 - ε₀ / 4) * (embedCost G c z / σ + (ε₀ / κ) * vecNormSq (z vMax)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hv4) (le_of_lt h1me_pos)
        rw [hcost_eq]
        linarith only [hpyth, hstep_v, hsup_bound, hB2]
      have h2 : (1 - ε₀ / 4) * (embedCost G c f / σ + (ε₀ / (4 * κ)) * vecNormSq (f v)) ≤
          (1 + ε₀ / 4) / (1 / 2 - 2 * ε₀) - 1 := by
        rw [hf_cost, hf_vnorm v]
        have hmul : (1 - ε₀ / 4) *
            ((embedCost G c fTilde / normSq π fTilde) / σ +
              (ε₀ / (4 * κ)) * (vecNormSq (fTilde v) / normSq π fTilde)) *
            normSq π fTilde ≤
            ((1 + ε₀ / 4) / (1 / 2 - 2 * ε₀) - 1) * normSq π fTilde := by
          have hrew : (1 - ε₀ / 4) *
              ((embedCost G c fTilde / normSq π fTilde) / σ +
                (ε₀ / (4 * κ)) * (vecNormSq (fTilde v) / normSq π fTilde)) *
              normSq π fTilde =
              (1 - ε₀ / 4) * (embedCost G c fTilde / σ + (ε₀ / (4 * κ)) * vecNormSq (fTilde v)) := by
            field_simp [ne_of_gt hfTilde_pos, ne_of_gt hσ, ne_of_gt hκ]
          linarith only [h1, hrew]
        exact le_of_mul_le_mul_right hmul hfTilde_pos
      have hrat : (1 + ε₀ / 4) / (1 / 2 - 2 * ε₀) - 1 ≤ (1 - ε₀ / 4) * (1 + 11 * ε₀) := by
        have hrew : (1 + ε₀ / 4) / (1 / 2 - 2 * ε₀) - 1 =
            (1 / 2 + (9 / 4 : ℝ) * ε₀) / (1 / 2 - 2 * ε₀) := by
          rw [div_sub_one (ne_of_gt h2e_pos)]
          congr 1; ring
        rw [hrew, div_le_iff₀ h2e_pos]
        -- Need 1/2 + 9/4 ε₀ ≤ (1 - ε₀/4)(1 + 11 ε₀)(1/2 - 2 ε₀)
        -- Diff = ε₀ * (9/8 - (183/8) ε₀ + (11/2) ε₀²); for ε₀ ≤ 1/32, 183/8 * ε₀ < 1.
        have hpoly : 0 ≤ ε₀ * (9 / 8 - (183 / 8 : ℝ) * ε₀ + (11 / 2 : ℝ) * ε₀ ^ 2) :=
          mul_nonneg (le_of_lt hε₀_pos) (by nlinarith only [hε₀_pos, hε₀_le])
        have hexp : (1 - ε₀ / 4) * (1 + 11 * ε₀) * (1 / 2 - 2 * ε₀) - (1 / 2 + (9 / 4 : ℝ) * ε₀) =
            ε₀ * (9 / 8 - (183 / 8 : ℝ) * ε₀ + (11 / 2 : ℝ) * ε₀ ^ 2) := by ring
        linarith only [hpoly, hexp]
      exact le_of_mul_le_mul_left (h2.trans hrat) h1me_pos
    have hf_bal : IsBalanced π (8 * κ / ε₀) f := by
      refine ⟨⟨hf_cent, hf_unit⟩, ?_⟩
      intro v
      have hcv := hcomb v
      have hcost_nn : 0 ≤ embedCost G c f / σ := div_nonneg (embedCost_nonneg G c f) (le_of_lt hσ)
      have hbound : (ε₀ / (4 * κ)) * vecNormSq (f v) ≤ 2 := by
        linarith only [hcv, hcost_nn, hε₀_le]
      have hfac_pos : 0 < ε₀ / (4 * κ) := by positivity
      have hle := (le_div_iff₀' hfac_pos).mpr hbound
      have hdiv_eq : 2 / (ε₀ / (4 * κ)) = 8 * κ / ε₀ := by
        rw [div_div_eq_mul_div]; ring
      exact hle.trans_eq hdiv_eq
    have hf_cost_le : embedCost G c f ≤ (1 + 11 * ε₀) * σ := by
      obtain ⟨v₀⟩ := π.nonempty
      have hcv := hcomb v₀
      have hvn : 0 ≤ (ε₀ / (4 * κ)) * vecNormSq (f v₀) :=
        mul_nonneg (by positivity) (vecNormSq_nonneg _)
      exact (div_le_iff₀ hσ).mp (by linarith only [hcv, hvn])
    exact ⟨hfTilde_cent, hfTilde_pos, hf_bal, hf_cost_le⟩

/-! ## Feasibility Characterization (`exists_isBalanced_iff`, `gammaKappa_lt_top_iff`) -/

/-- Extended-real `κ`-balanced spectral expansion `γ_κ(G, π, c) ∈ [0, ∞]`, equal to `⊤`
when no `κ`-balanced embedding exists. -/
noncomputable def gammaKappaEReal {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) (κ : ℝ) : EReal :=
  ⨅ (f : Fin n → Fin n → ℝ) (_ : IsBalanced π κ f), (embedCost G c f : EReal)

/-- Exact characterization of when a `κ`-balanced embedding exists (for `κ ≥ 1`):
`∃ f, IsBalanced π κ f ↔ 2 ≤ n ∧ ∀ v, π(v) ≤ κ / (1 + κ)`. -/
theorem exists_isBalanced_iff {n : ℕ} (π : ProbMeasure n) {κ : ℝ} (hκ : 1 ≤ κ) :
    (∃ f : Fin n → Fin n → ℝ, IsBalanced π κ f) ↔
      2 ≤ n ∧ ∀ v : Fin n, π v ≤ κ / (1 + κ) := by
  have h1κ_pos : 0 < 1 + κ := by linarith
  constructor
  · rintro ⟨f, ⟨hcent, hnorm⟩, hrad⟩
    have hn2 : 2 ≤ n := by
      have hn1 : 1 ≤ n := π.pos_n
      by_contra hlt
      have hn_eq : n = 1 := by omega
      subst hn_eq
      let v0 : Fin 1 := ⟨0, by omega⟩
      have hpi0 : π v0 = 1 := by simpa [v0] using π.sum_eq_one
      have hc0 : π v0 * f v0 v0 = 0 := by simpa [v0] using hcent v0
      have hf0 : f v0 v0 = 0 := by rw [hpi0, one_mul] at hc0; exact hc0
      have hnorm0 : π v0 * (f v0 v0) ^ 2 = 1 := by
        simpa [normSq, vecNormSq, v0] using hnorm
      rw [hf0] at hnorm0
      norm_num at hnorm0
    refine ⟨hn2, ?_⟩
    intro v₀
    let T : Finset (Fin n) := Finset.univ.erase v₀
    have hpiT : ∑ v ∈ T, π v = 1 - π v₀ := by
      have h := Finset.add_sum_erase Finset.univ (fun v => π v) (Finset.mem_univ v₀)
      rw [π.sum_eq_one] at h
      linarith
    set S : ℝ := ∑ v ∈ T, π v * vecNormSq (f v)
    have hnorm_split : π v₀ * vecNormSq (f v₀) + S = 1 := by
      have h := Finset.add_sum_erase Finset.univ (fun v => π v * vecNormSq (f v))
        (Finset.mem_univ v₀)
      exact h.trans hnorm
    have hcs_v0 : (π v₀) ^ 2 * vecNormSq (f v₀) ≤ (1 - π v₀) * S := by
      have hcoord : ∀ j : Fin n,
          (π v₀) ^ 2 * (f v₀ j) ^ 2 ≤ (1 - π v₀) * ∑ v ∈ T, π v * (f v j) ^ 2 := by
        intro j
        have hsum0 := Finset.add_sum_erase Finset.univ (fun v => π v * f v j)
          (Finset.mem_univ v₀)
        rw [hcent j] at hsum0
        have heq : π v₀ * f v₀ j = -(∑ v ∈ T, π v * f v j) := by linarith
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq T
          (fun v => Real.sqrt (π v)) (fun v => Real.sqrt (π v) * f v j)
        have hl : ∑ v ∈ T, Real.sqrt (π v) * (Real.sqrt (π v) * f v j) = ∑ v ∈ T, π v * f v j := by
          apply Finset.sum_congr rfl
          intro v _
          have hsq : Real.sqrt (π v) * Real.sqrt (π v) = π v :=
            Real.mul_self_sqrt (le_of_lt (π.pos v))
          rw [← mul_assoc, hsq]
        have hr1 : ∑ v ∈ T, (Real.sqrt (π v)) ^ 2 = 1 - π v₀ := by
          calc
            ∑ v ∈ T, (Real.sqrt (π v)) ^ 2 = ∑ v ∈ T, π v :=
              Finset.sum_congr rfl (fun v _ => Real.sq_sqrt (le_of_lt (π.pos v)))
            _ = 1 - π v₀ := hpiT
        have hr2 : ∑ v ∈ T, (Real.sqrt (π v) * f v j) ^ 2 = ∑ v ∈ T, π v * (f v j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [mul_pow, Real.sq_sqrt (le_of_lt (π.pos v))]
        rw [hl, hr1, hr2] at hcs
        have hsq_eq : (π v₀) ^ 2 * (f v₀ j) ^ 2 = (∑ v ∈ T, π v * f v j) ^ 2 := by
          rw [← mul_pow, heq, neg_sq]
        linarith
      calc
        (π v₀) ^ 2 * vecNormSq (f v₀)
            = ∑ j : Fin n, (π v₀) ^ 2 * (f v₀ j) ^ 2 := by
              unfold vecNormSq; rw [Finset.mul_sum]
        _ ≤ ∑ j : Fin n, (1 - π v₀) * ∑ v ∈ T, π v * (f v j) ^ 2 :=
              Finset.sum_le_sum (fun j _ => hcoord j)
        _ = (1 - π v₀) * ∑ j : Fin n, ∑ v ∈ T, π v * (f v j) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = (1 - π v₀) * S := by
              congr 1
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro v _
              unfold vecNormSq
              rw [Finset.mul_sum]
    have hpi_le_S : π v₀ ≤ S := by
      have hmul : π v₀ = (π v₀) ^ 2 * vecNormSq (f v₀) + π v₀ * S := by
        calc
          π v₀ = π v₀ * 1 := (mul_one _).symm
          _ = π v₀ * (π v₀ * vecNormSq (f v₀) + S) := by rw [hnorm_split]
          _ = (π v₀) ^ 2 * vecNormSq (f v₀) + π v₀ * S := by ring
      linarith only [hmul, hcs_v0]
    have hS_le : S ≤ (1 - π v₀) * κ := by
      calc
        S ≤ ∑ v ∈ T, π v * κ :=
            Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hrad v) (le_of_lt (π.pos v)))
        _ = (∑ v ∈ T, π v) * κ := (Finset.sum_mul _ _ _).symm
        _ = (1 - π v₀) * κ := by rw [hpiT]
    rw [le_div_iff₀ h1κ_pos]
    linarith
  · rintro ⟨hn2, hpi_le⟩
    by_cases hbig : ∃ v₀ : Fin n, 1 / 2 < π v₀
    · -- Subcase A: some vertex has mass > 1/2. Use cutIndicator π {v₀}.
      obtain ⟨v₀, hv₀⟩ := hbig
      refine ⟨cutIndicator π {v₀}, ?_⟩
      have hp : 0 < π.measure {v₀} := by simpa [ProbMeasure.measure] using π.pos v₀
      have hpi_lt_one : π v₀ < 1 := by
        have h1 := hpi_le v₀
        have hlt : κ / (1 + κ) < 1 := (div_lt_one h1κ_pos).mpr (by linarith)
        exact lt_of_le_of_lt h1 hlt
      have hq : 0 < π.measure ({v₀} : Finset (Fin n))ᶜ := by
        rw [π.measure_compl]
        have : π.measure {v₀} = π v₀ := by simp [ProbMeasure.measure]
        linarith
      refine ⟨⟨isCentred_embed1D π _ (cutIndicator1D_centred π {v₀} hp hq), ?_⟩, ?_⟩
      · rw [cutIndicator, normSq_embed1D]
        exact cutIndicator1D_normSq π {v₀} hp hq
      · intro v
        rw [cutIndicator, vecNormSq_embed1D π.pos_n]
        unfold cutIndicator1D
        have hm1 : π.measure {v₀} = π v₀ := by simp [ProbMeasure.measure]
        have hm2 : π.measure ({v₀} : Finset (Fin n))ᶜ = 1 - π v₀ := by
          rw [π.measure_compl, hm1]
        split_ifs with hv
        · rw [Real.sq_sqrt (div_nonneg (le_of_lt hq) (le_of_lt hp)), hm1, hm2]
          have hlt1 : (1 - π v₀) / π v₀ ≤ 1 := (div_le_one (π.pos v₀)).mpr (by linarith)
          exact hlt1.trans hκ
        · rw [neg_sq, Real.sq_sqrt (div_nonneg (le_of_lt hp) (le_of_lt hq)), hm1, hm2]
          rw [div_le_iff₀ (by linarith)]
          have h1 := (le_div_iff₀ h1κ_pos).mp (hpi_le v₀)
          linarith
    · -- Subcase B: ∀ v, π v ≤ 1/2. Construct a 1-balanced 2D embedding from a 3-bin partition.
      push Not at hbig
      -- Prefix mass P(k) = ∑_{i : Fin n, i.val < k} π i.
      let pref : ℕ → ℝ := fun k => ∑ i ∈ Finset.univ.filter (fun v : Fin n => v.val < k), π i
      have hpref0 : pref 0 = 0 := by simp [pref]
      have hprefn : pref n = 1 := by
        simp [pref, π.sum_eq_one]
      have hpref_step : ∀ k (hk : k < n), pref (k + 1) = pref k + π ⟨k, hk⟩ := by
        intro k hk
        unfold pref
        have hins : Finset.univ.filter (fun v : Fin n => v.val < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun v : Fin n => v.val < k)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun v : Fin n => v.val < k) := by
          simp
        rw [hins, Finset.sum_insert hnot, add_comm]
      -- Pick the largest k ≤ n with pref k ≤ 1/2.
      let S_idx : Finset ℕ := (Finset.range (n + 1)).filter (fun k => pref k ≤ 1 / 2)
      have h0_mem : 0 ∈ S_idx := by
        simp only [S_idx, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.zero_lt_succ n, by rw [hpref0]; norm_num⟩
      let k₀ : ℕ := S_idx.max' ⟨0, h0_mem⟩
      have hk₀_mem : k₀ ∈ S_idx := Finset.max'_mem S_idx ⟨0, h0_mem⟩
      have hk₀_le_n : k₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1)
      have hpref_k₀ : pref k₀ ≤ 1 / 2 := (Finset.mem_filter.mp hk₀_mem).2
      have hk₀_lt_n : k₀ < n := by
        by_contra hge
        have heq : k₀ = n := by omega
        rw [heq, hprefn] at hpref_k₀
        norm_num at hpref_k₀
      have hpref_k₀_succ : 1 / 2 < pref (k₀ + 1) := by
        by_contra hle
        push Not at hle
        have hmem : k₀ + 1 ∈ S_idx := by
          simp only [S_idx, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, hle⟩
        have hmax := Finset.le_max' S_idx (k₀ + 1) hmem
        omega
      -- Partition Fin n into A = {v < k₀}, B = {k₀}, C = {v > k₀}.
      let A : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => v.val < k₀)
      let B : Finset (Fin n) := {⟨k₀, hk₀_lt_n⟩}
      let C : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => k₀ < v.val)
      set a : ℝ := ∑ v ∈ A, π v
      set b : ℝ := π ⟨k₀, hk₀_lt_n⟩
      set cc : ℝ := ∑ v ∈ C, π v
      have ha_eq : a = pref k₀ := rfl
      have hab_eq : a + b = pref (k₀ + 1) := by rw [ha_eq, hpref_step k₀ hk₀_lt_n]
      have habc : a + b + cc = 1 := by
        have hsum_all : ∑ v : Fin n, π v =
            (∑ v ∈ A, π v) + π ⟨k₀, hk₀_lt_n⟩ + (∑ v ∈ C, π v) := by
          have hAB : Disjoint A B := by
            rw [Finset.disjoint_singleton_right]
            simp [A]
          have hABC : Disjoint (A ∪ B) C := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            simp only [Finset.mem_union, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff] at hv1 hv2
            omega
          have hunion : (A ∪ B) ∪ C = Finset.univ := by
            ext v
            simp only [Finset.mem_union, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff, iff_true]
            omega
          calc
            ∑ v : Fin n, π v = ∑ v ∈ (A ∪ B) ∪ C, π v := by rw [hunion]
            _ = (∑ v ∈ A ∪ B, π v) + ∑ v ∈ C, π v := Finset.sum_union hABC
            _ = (∑ v ∈ A, π v) + (∑ v ∈ B, π v) + ∑ v ∈ C, π v := by rw [Finset.sum_union hAB]
            _ = (∑ v ∈ A, π v) + π ⟨k₀, hk₀_lt_n⟩ + ∑ v ∈ C, π v := by simp [B]
        linarith [π.sum_eq_one]
      have ha_le : a ≤ 1 / 2 := hpref_k₀
      have hb_le : b ≤ 1 / 2 := hbig ⟨k₀, hk₀_lt_n⟩
      have hb_pos : 0 < b := π.pos ⟨k₀, hk₀_lt_n⟩
      have hc_lt : cc < 1 / 2 := by linarith
      have hc_nn : 0 ≤ cc := Finset.sum_nonneg (fun v _ => le_of_lt (π.pos v))
      have ha_pos : 0 < a := by linarith
      -- Construct unit vectors u_A, u_B, u_C ∈ ℝ² with a u_A + b u_B + cc u_C = 0.
      let xA : ℝ := if cc = 0 then -1 else (cc ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)
      let yA : ℝ := if cc = 0 then 0 else Real.sqrt (1 - xA ^ 2)
      let xC : ℝ := if cc = 0 then 1 else (a ^ 2 - b ^ 2 - cc ^ 2) / (2 * b * cc)
      let yC : ℝ := if cc = 0 then 0 else -(a / cc) * yA
      have huA_norm : xA ^ 2 + yA ^ 2 = 1 := by
        by_cases hc0 : cc = 0
        · simp [xA, yA, hc0]
        · have h1 : 0 ≤ 1 - xA ^ 2 := by
            have htri : (cc ^ 2 - a ^ 2 - b ^ 2) ^ 2 ≤ (2 * a * b) ^ 2 := by
              have hfac : (2 * a * b) ^ 2 - (cc ^ 2 - a ^ 2 - b ^ 2) ^ 2 =
                  (a + b + cc) * (a + b - cc) * (a + cc - b) * (b + cc - a) := by ring
              have hprod : 0 ≤ (a + b + cc) * (a + b - cc) * (a + cc - b) * (b + cc - a) := by
                have h1 : 0 ≤ a + b + cc := by linarith
                have h2 : 0 ≤ a + b - cc := by linarith
                have h3 : 0 ≤ a + cc - b := by linarith
                have h4 : 0 ≤ b + cc - a := by linarith
                positivity
              linarith
            have hden : 0 < (2 * a * b) ^ 2 := by positivity
            have hle : ((cc ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)) ^ 2 ≤ 1 := by
              rw [div_pow, div_le_one hden]
              exact htri
            simp only [xA, if_neg hc0]
            linarith
          simp only [yA, if_neg hc0]
          rw [Real.sq_sqrt h1]
          ring
      have huC_norm : xC ^ 2 + yC ^ 2 = 1 := by
        by_cases hc0 : cc = 0
        · simp [xC, yC, hc0]
        · have hc_pos : 0 < cc := lt_of_le_of_ne hc_nn (Ne.symm hc0)
          have hyA_sq : yA ^ 2 = 1 - xA ^ 2 := by linarith [huA_norm]
          simp only [xC, yC, if_neg hc0]
          have hsub : ((a ^ 2 - b ^ 2 - cc ^ 2) / (2 * b * cc)) ^ 2 +
              (-(a / cc) * yA) ^ 2 =
              ((a ^ 2 - b ^ 2 - cc ^ 2) / (2 * b * cc)) ^ 2 + (a / cc) ^ 2 * (1 - xA ^ 2) := by
            rw [mul_pow, neg_sq, hyA_sq]
          rw [hsub]
          simp only [xA, if_neg hc0]
          field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hc_pos]
          ring
      have hbal_x : a * xA + b * 1 + cc * xC = 0 := by
        by_cases hc0 : cc = 0
        · simp only [xA, xC, if_pos hc0]
          linarith
        · have hc_pos : 0 < cc := lt_of_le_of_ne hc_nn (Ne.symm hc0)
          simp only [xA, xC, if_neg hc0]
          field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hc_pos]
          ring
      have hbal_y : a * yA + b * 0 + cc * yC = 0 := by
        by_cases hc0 : cc = 0
        · simp [yA, yC, hc0]
        · have hc_pos : 0 < cc := lt_of_le_of_ne hc_nn (Ne.symm hc0)
          simp only [yC, if_neg hc0]
          field_simp [ne_of_gt hc_pos]
          ring
      -- Embed into Fin n → Fin n → ℝ using coordinates 0 and 1 (which exist since 2 ≤ n).
      let f : Fin n → Fin n → ℝ := fun v j =>
        if j.val = 0 then (if v.val < k₀ then xA else if v.val = k₀ then 1 else xC)
        else if j.val = 1 then (if v.val < k₀ then yA else if v.val = k₀ then 0 else yC)
        else 0
      have hvnorm : ∀ v : Fin n, vecNormSq (f v) = 1 := by
        intro v
        let j0 : Fin n := ⟨0, by omega⟩
        let j1 : Fin n := ⟨1, by omega⟩
        have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
        unfold vecNormSq
        have hsum2 : ∑ j : Fin n, (f v j) ^ 2 = (f v j0) ^ 2 + (f v j1) ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({j0, j1} : Finset (Fin n)))]
          · rw [Finset.sum_pair hj01]
          · intro j _ hjnot
            simp only [Finset.mem_insert, Finset.mem_singleton, j0, j1, Fin.ext_iff] at hjnot
            push Not at hjnot
            simp [f, hjnot.1, hjnot.2]
        have hf0 : f v j0 = if v.val < k₀ then xA else if v.val = k₀ then 1 else xC := by
          simp [f, j0]
        have hf1 : f v j1 = if v.val < k₀ then yA else if v.val = k₀ then 0 else yC := by
          simp [f, j1]
        rw [hsum2, hf0, hf1]
        split_ifs
        · exact huA_norm
        · norm_num
        · exact huC_norm
      have hcent : IsCentred π f := by
        intro j
        by_cases hj0 : j.val = 0
        · have hsplit : ∑ v : Fin n, π v * f v j = a * xA + b * 1 + cc * xC := by
            have hAB : Disjoint A B := by
              rw [Finset.disjoint_singleton_right]; simp [A]
            have hABC : Disjoint (A ∪ B) C := by
              rw [Finset.disjoint_left]
              intro v hv1 hv2
              simp only [Finset.mem_union, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff] at hv1 hv2
              omega
            have hunion : (A ∪ B) ∪ C = Finset.univ := by
              ext v
              simp only [Finset.mem_union, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff, iff_true]
              omega
            rw [← hunion, Finset.sum_union hABC, Finset.sum_union hAB]
            have hA : ∑ v ∈ A, π v * f v j = a * xA := by
              calc
                ∑ v ∈ A, π v * f v j = ∑ v ∈ A, π v * xA :=
                  Finset.sum_congr rfl (fun v hv => by
                    have hlt : v.val < k₀ := (Finset.mem_filter.mp hv).2
                    simp [f, hj0, hlt])
                _ = a * xA := (Finset.sum_mul _ _ _).symm
            have hB : ∑ v ∈ B, π v * f v j = b * 1 := by
              simp [B, f, hj0, b]
            have hC : ∑ v ∈ C, π v * f v j = cc * xC := by
              calc
                ∑ v ∈ C, π v * f v j = ∑ v ∈ C, π v * xC :=
                  Finset.sum_congr rfl (fun v hv => by
                    have hgt : k₀ < v.val := (Finset.mem_filter.mp hv).2
                    have h1 : ¬ v.val < k₀ := by omega
                    have h2 : v.val ≠ k₀ := by omega
                    simp [f, hj0, h1, h2])
                _ = cc * xC := (Finset.sum_mul _ _ _).symm
            rw [hA, hB, hC]
          rw [hsplit, hbal_x]
        · by_cases hj1 : j.val = 1
          · have hsplit : ∑ v : Fin n, π v * f v j = a * yA + b * 0 + cc * yC := by
              have hAB : Disjoint A B := by
                rw [Finset.disjoint_singleton_right]; simp [A]
              have hABC : Disjoint (A ∪ B) C := by
                rw [Finset.disjoint_left]
                intro v hv1 hv2
                simp only [Finset.mem_union, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton, Fin.ext_iff] at hv1 hv2
                omega
              have hunion : (A ∪ B) ∪ C = Finset.univ := by
                ext v
                simp only [Finset.mem_union, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton, Fin.ext_iff, iff_true]
                omega
              rw [← hunion, Finset.sum_union hABC, Finset.sum_union hAB]
              have hA : ∑ v ∈ A, π v * f v j = a * yA := by
                calc
                  ∑ v ∈ A, π v * f v j = ∑ v ∈ A, π v * yA :=
                    Finset.sum_congr rfl (fun v hv => by
                      have hlt : v.val < k₀ := (Finset.mem_filter.mp hv).2
                      simp [f, hj1, hlt])
                  _ = a * yA := (Finset.sum_mul _ _ _).symm
              have hB : ∑ v ∈ B, π v * f v j = b * 0 := by
                simp [B, f, hj1, b]
              have hC : ∑ v ∈ C, π v * f v j = cc * yC := by
                calc
                  ∑ v ∈ C, π v * f v j = ∑ v ∈ C, π v * yC :=
                    Finset.sum_congr rfl (fun v hv => by
                      have hgt : k₀ < v.val := (Finset.mem_filter.mp hv).2
                      have h1 : ¬ v.val < k₀ := by omega
                      have h2 : v.val ≠ k₀ := by omega
                      simp [f, hj1, h1, h2])
                  _ = cc * yC := (Finset.sum_mul _ _ _).symm
              rw [hA, hB, hC]
            rw [hsplit, hbal_y]
          · apply Finset.sum_eq_zero
            intro v _
            simp [f, hj0, hj1]
      refine ⟨f, ⟨hcent, ?_⟩, fun v => by rw [hvnorm v]; exact hκ⟩
      unfold normSq
      calc
        ∑ v : Fin n, π v * vecNormSq (f v) = ∑ v : Fin n, π v * 1 :=
          Finset.sum_congr rfl (fun v _ => by rw [hvnorm v])
        _ = 1 := by simp [π.sum_eq_one]

/-- **Feasibility Characterization (`gammaKappa_lt_top_iff`)**:
For `κ ≥ 1`, `γ_κ(G, π, c) < ∞ ↔ 2 ≤ n ∧ ∀ v, π(v) ≤ κ / (1 + κ)`. -/
theorem gammaKappa_lt_top_iff {n m : ℕ} (G : Digraph n m) (π : ProbMeasure n)
    (c : Capacities G) {κ : ℝ} (hκ : 1 ≤ κ) :
    gammaKappaEReal G π c κ < ⊤ ↔ 2 ≤ n ∧ ∀ v : Fin n, π v ≤ κ / (1 + κ) := by
  rw [← exists_isBalanced_iff π hκ]
  unfold gammaKappaEReal
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have htop :
        (⨅ (f : Fin n → Fin n → ℝ) (_ : IsBalanced π κ f), (embedCost G c f : EReal)) = ⊤ := by
      simp [hno]
    rw [htop] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨f, hf⟩
    exact lt_of_le_of_lt (iInf₂_le f hf) (EReal.coe_lt_top _)

end Formalgo.Algorithms.DirectedSpectralCuts.Math
