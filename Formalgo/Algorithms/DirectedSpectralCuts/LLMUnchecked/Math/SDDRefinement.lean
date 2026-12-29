import Mathlib

set_option linter.all false

/-!
# Grounded SDD Laplacians, Bidirected Electrical-Flow Dual, and Iterative Refinement

Pure-mathematics foundation for the near-linear SDD linear solver via `tCirc` + iterative
refinement (THEORY.md §4.1):

- Grounded symmetric Laplacian `M = diag(g) + L_w` (`g_v > 0`, `w_e ≥ 0`): symmetry,
  positive definiteness, quadratic form identity, and spectral bounds
  `g_min * ‖z‖₂² ≤ zᵀ M z ≤ (g_max + 2 m w_max) * ‖z‖₂²`.
- Energy norm `‖z‖_M = √(zᵀ M z)` and inverse-Laplacian energy bounds.
- Bidirected grounded electrical-flow Lagrangian dual on `V ∪ {⋆}` with box `[0, M_box]`
  and arc costs `f_a² / (2 w_a)`: explicit `O(m)` starting flow in `[1, 3]`, strict
  non-binding of box constraints when `M_box ≥ max(12, √(4 (K₀ + 1) w_max))` and
  `dual(p) > -1`, and the exact quadratic dual identity
  `dual(p) = ⟨p̃, r⟩ - (1/2) p̃ᵀ M p̃ = (1/2) ‖Δ*‖_M² - (1/2) ‖p̃ - Δ*‖_M²`.
- One-step contraction (`sdd_step_contraction`) and multi-step geometric convergence
  (`sdd_refinement_converges`) to `‖z^(T) - z*‖_M ≤ δ_vec` in `O(log(E₀ / δ_vec))` steps.
-/

set_option autoImplicit false

open scoped Matrix

namespace Formalgo.Algorithms.DirectedSpectralCuts.Math

/-! ## Symmetric Laplacian and Grounded Laplacian Matrices -/

/-- Weighted symmetric graph Laplacian `L_w` for indexed edges `(tail e, head e)` with
weights `w e`, defined as `∑ e, w e • (e_{tail e} - e_{head e})(e_{tail e} - e_{head e})ᵀ`. -/
def laplacianMatrix {n m : ℕ} (tail head : Fin m → Fin n) (w : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    ∑ e : Fin m, w e *
      ((if tail e = i then (1 : ℝ) else 0) - (if head e = i then (1 : ℝ) else 0)) *
      ((if tail e = j then (1 : ℝ) else 0) - (if head e = j then (1 : ℝ) else 0))

/-- Grounded symmetric Laplacian `M = diag(g) + L_w`. -/
def groundedLaplacian {n m : ℕ} (g : Fin n → ℝ) (tail head : Fin m → Fin n)
    (w : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal g + laplacianMatrix tail head w

/-- Squared Euclidean norm `‖z‖₂² = ∑_v z(v)²` of a real vector on `Fin n`. -/
def l2Sq {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  ∑ v : Fin n, (z v) ^ 2

theorem l2Sq_nonneg {n : ℕ} (z : Fin n → ℝ) : 0 ≤ l2Sq z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem l2Sq_pos_of_ne_zero {n : ℕ} {z : Fin n → ℝ} (hz : z ≠ 0) : 0 < l2Sq z := by
  have hex : ∃ v : Fin n, z v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (funext hall)
  obtain ⟨v, hv⟩ := hex
  exact Finset.sum_pos' (fun u _ => sq_nonneg (z u)) ⟨v, Finset.mem_univ v, sq_pos_of_ne_zero hv⟩

theorem laplacianMatrix_isSymm {n m : ℕ} (tail head : Fin m → Fin n) (w : Fin m → ℝ) :
    (laplacianMatrix tail head w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, laplacianMatrix, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem laplacianMatrix_isHermitian {n m : ℕ} (tail head : Fin m → Fin n) (w : Fin m → ℝ) :
    (laplacianMatrix tail head w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (laplacianMatrix_isSymm tail head w)

theorem laplacianMatrix_dotProduct_mulVec {n m : ℕ} (tail head : Fin m → Fin n)
    (w : Fin m → ℝ) (z : Fin n → ℝ) :
    z ⬝ᵥ (laplacianMatrix tail head w *ᵥ z) =
      ∑ e : Fin m, w e * (z (tail e) - z (head e)) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, laplacianMatrix, Matrix.of_apply]
  have h1 : ∀ i : Fin n,
      z i * ∑ j : Fin n,
        (∑ e : Fin m, w e *
          ((if tail e = i then (1 : ℝ) else 0) - (if head e = i then (1 : ℝ) else 0)) *
          ((if tail e = j then (1 : ℝ) else 0) - (if head e = j then (1 : ℝ) else 0))) * z j =
      ∑ e : Fin m, w e *
        (((if tail e = i then (1 : ℝ) else 0) - (if head e = i then (1 : ℝ) else 0)) * z i) *
        (∑ j : Fin n,
          ((if tail e = j then (1 : ℝ) else 0) - (if head e = j then (1 : ℝ) else 0)) * z j) := by
    intro i
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : ∀ e : Fin m,
      ∑ j : Fin n,
        ((if tail e = j then (1 : ℝ) else 0) - (if head e = j then (1 : ℝ) else 0)) * z j =
      z (tail e) - z (head e) := by
    intro e
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    simp
  calc
    ∑ i : Fin n, z i * ∑ j : Fin n,
        (∑ e : Fin m, w e *
          ((if tail e = i then (1 : ℝ) else 0) - (if head e = i then (1 : ℝ) else 0)) *
          ((if tail e = j then (1 : ℝ) else 0) - (if head e = j then (1 : ℝ) else 0))) * z j
        = ∑ i : Fin n, ∑ e : Fin m, w e *
            (((if tail e = i then (1 : ℝ) else 0) - (if head e = i then (1 : ℝ) else 0)) * z i) *
            (z (tail e) - z (head e)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [h1 i]
          apply Finset.sum_congr rfl
          intro e _
          rw [h2 e]
    _ = ∑ e : Fin m, ∑ i : Fin n, w e *
            (((if tail e = i then (1 : ℝ) else 0) - (if head e = i then (1 : ℝ) else 0)) * z i) *
            (z (tail e) - z (head e)) := Finset.sum_comm
    _ = ∑ e : Fin m, w e * (z (tail e) - z (head e)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro e _
          have hpull : ∑ i : Fin n, w e *
              (((if tail e = i then (1 : ℝ) else 0) - (if head e = i then (1 : ℝ) else 0)) * z i) *
              (z (tail e) - z (head e)) =
              w e * (∑ i : Fin n,
                ((if tail e = i then (1 : ℝ) else 0) - (if head e = i then (1 : ℝ) else 0)) * z i) *
                (z (tail e) - z (head e)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hpull, h2 e]
          ring

theorem laplacianMatrix_posSemidef {n m : ℕ} (tail head : Fin m → Fin n)
    {w : Fin m → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (laplacianMatrix tail head w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (laplacianMatrix_isHermitian tail head w) ?_
  intro z
  rw [star_trivial, laplacianMatrix_dotProduct_mulVec]
  exact Finset.sum_nonneg (fun e _ => mul_nonneg (hw e) (sq_nonneg _))

theorem laplacianMatrix_mulVec_one {n m : ℕ} (tail head : Fin m → Fin n) (w : Fin m → ℝ) :
    laplacianMatrix tail head w *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, laplacianMatrix, Matrix.of_apply, mul_one, Pi.zero_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.mul_sum]
  have h0 : ∑ j : Fin n,
      ((if tail e = j then (1 : ℝ) else 0) - (if head e = j then (1 : ℝ) else 0)) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [h0, mul_zero]

theorem laplacianMatrix_offDiag_nonpos {n m : ℕ} (tail head : Fin m → Fin n)
    {w : Fin m → ℝ} (hw : ∀ e, 0 ≤ w e) {i j : Fin n} (hij : i ≠ j) :
    laplacianMatrix tail head w i j ≤ 0 := by
  simp only [laplacianMatrix, Matrix.of_apply]
  apply Finset.sum_nonpos
  intro e _
  have hprod :
      ((if tail e = i then (1 : ℝ) else 0) - (if head e = i then (1 : ℝ) else 0)) *
      ((if tail e = j then (1 : ℝ) else 0) - (if head e = j then (1 : ℝ) else 0)) ≤ 0 := by
    by_cases hti : tail e = i <;> by_cases hhi : head e = i <;>
    by_cases htj : tail e = j <;> by_cases hhj : head e = j
    all_goals try (exfalso; exact hij (hti.symm.trans htj))
    all_goals try (exfalso; exact hij (hhi.symm.trans hhj))
    all_goals simp [hti, hhi, htj, hhj, hij, hij.symm]
  have hrew :
      w e * ((if tail e = i then (1 : ℝ) else 0) - (if head e = i then (1 : ℝ) else 0)) *
        ((if tail e = j then (1 : ℝ) else 0) - (if head e = j then (1 : ℝ) else 0)) =
      w e * (((if tail e = i then (1 : ℝ) else 0) - (if head e = i then (1 : ℝ) else 0)) *
        ((if tail e = j then (1 : ℝ) else 0) - (if head e = j then (1 : ℝ) else 0))) := by ring
  rw [hrew]
  exact mul_nonpos_of_nonneg_of_nonpos (hw e) hprod

theorem groundedLaplacian_isSymm {n m : ℕ} (g : Fin n → ℝ) (tail head : Fin m → Fin n)
    (w : Fin m → ℝ) :
    (groundedLaplacian g tail head w).IsSymm := by
  unfold groundedLaplacian
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.diagonal_transpose,
    (laplacianMatrix_isSymm tail head w).eq]

theorem groundedLaplacian_isHermitian {n m : ℕ} (g : Fin n → ℝ) (tail head : Fin m → Fin n)
    (w : Fin m → ℝ) :
    (groundedLaplacian g tail head w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (groundedLaplacian_isSymm g tail head w)

theorem groundedLaplacian_quadForm {n m : ℕ} (g : Fin n → ℝ) (tail head : Fin m → Fin n)
    (w : Fin m → ℝ) (z : Fin n → ℝ) :
    z ⬝ᵥ (groundedLaplacian g tail head w *ᵥ z) =
      (∑ v : Fin n, g v * (z v) ^ 2) + ∑ e : Fin m, w e * (z (tail e) - z (head e)) ^ 2 := by
  unfold groundedLaplacian
  rw [Matrix.add_mulVec, dotProduct_add, laplacianMatrix_dotProduct_mulVec]
  congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem groundedLaplacian_posDef {n m : ℕ} {g : Fin n → ℝ} (hg : ∀ v, 0 < g v)
    (tail head : Fin m → Fin n) {w : Fin m → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (groundedLaplacian g tail head w).PosDef :=
  (Matrix.PosDef.diagonal hg).add_posSemidef (laplacianMatrix_posSemidef tail head hw)

theorem groundedLaplacian_pos {n m : ℕ} {g : Fin n → ℝ} (hg : ∀ v, 0 < g v)
    (tail head : Fin m → Fin n) {w : Fin m → ℝ} (hw : ∀ e, 0 ≤ w e)
    {z : Fin n → ℝ} (hz : z ≠ 0) :
    0 < z ⬝ᵥ (groundedLaplacian g tail head w *ᵥ z) := by
  have h := (groundedLaplacian_posDef hg tail head hw).dotProduct_mulVec_pos hz
  simpa using h

/-- Spectral sandwich for the grounded Laplacian `M = diag(g) + L_w`:
`g_min * ‖z‖₂² ≤ zᵀ M z ≤ (g_max + 2 m w_max) * ‖z‖₂²`. -/
theorem groundedLaplacian_bounds {n m : ℕ} {g : Fin n → ℝ} {g_min g_max : ℝ}
    (hg_lo : ∀ v, g_min ≤ g v) (hg_hi : ∀ v, g v ≤ g_max)
    (tail head : Fin m → Fin n) {w : Fin m → ℝ} {w_max : ℝ}
    (hw_lo : ∀ e, 0 ≤ w e) (hw_hi : ∀ e, w e ≤ w_max)
    (z : Fin n → ℝ) :
    g_min * l2Sq z ≤ z ⬝ᵥ (groundedLaplacian g tail head w *ᵥ z) ∧
      z ⬝ᵥ (groundedLaplacian g tail head w *ᵥ z) ≤
        (g_max + 2 * (m : ℝ) * w_max) * l2Sq z := by
  rw [groundedLaplacian_quadForm]
  constructor
  · have h1 : g_min * l2Sq z ≤ ∑ v : Fin n, g v * (z v) ^ 2 := by
      unfold l2Sq
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (hg_lo v) (sq_nonneg _))
    have h2 : 0 ≤ ∑ e : Fin m, w e * (z (tail e) - z (head e)) ^ 2 :=
      Finset.sum_nonneg (fun e _ => mul_nonneg (hw_lo e) (sq_nonneg _))
    linarith
  · have h1 : ∑ v : Fin n, g v * (z v) ^ 2 ≤ g_max * l2Sq z := by
      unfold l2Sq
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_right (hg_hi v) (sq_nonneg _))
    have h2 : ∑ e : Fin m, w e * (z (tail e) - z (head e)) ^ 2 ≤
        2 * (m : ℝ) * w_max * l2Sq z := by
      have hedge : ∀ e : Fin m, (z (tail e) - z (head e)) ^ 2 ≤ 2 * l2Sq z := by
        intro e
        by_cases hth : tail e = head e
        · rw [hth, sub_self, sq, zero_mul]
          linarith [l2Sq_nonneg z]
        · have hsq : (z (tail e) - z (head e)) ^ 2 ≤
              2 * ((z (tail e)) ^ 2 + (z (head e)) ^ 2) := by
            nlinarith [sq_nonneg (z (tail e) + z (head e))]
          have hpair : (z (tail e)) ^ 2 + (z (head e)) ^ 2 ≤ l2Sq z := by
            unfold l2Sq
            have hsub : ({tail e, head e} : Finset (Fin n)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun v _ _ => sq_nonneg (z v))
            rwa [Finset.sum_pair hth] at hle
          linarith
      calc
        ∑ e : Fin m, w e * (z (tail e) - z (head e)) ^ 2
            ≤ ∑ e : Fin m, w_max * (2 * l2Sq z) := by
              apply Finset.sum_le_sum
              intro e _
              have hstep1 : w e * (z (tail e) - z (head e)) ^ 2 ≤ w e * (2 * l2Sq z) :=
                mul_le_mul_of_nonneg_left (hedge e) (hw_lo e)
              have hstep2 : w e * (2 * l2Sq z) ≤ w_max * (2 * l2Sq z) :=
                mul_le_mul_of_nonneg_right (hw_hi e) (by linarith [l2Sq_nonneg z])
              exact hstep1.trans hstep2
        _ = (m : ℝ) * (w_max * (2 * l2Sq z)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * (m : ℝ) * w_max * l2Sq z := by ring
    linarith

/-! ## Matrix Energy Norm `‖z‖_M` -/

/-- Squared `M`-energy `‖z‖_M² = zᵀ M z`. -/
def energySq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ :=
  z ⬝ᵥ (M *ᵥ z)

/-- Matrix energy norm `‖z‖_M = √(zᵀ M z)`. -/
noncomputable def energyNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ :=
  Real.sqrt (energySq M z)

theorem energySq_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (z : Fin n → ℝ) :
    0 ≤ energySq M z := by
  simpa [energySq] using hM.dotProduct_mulVec_nonneg z

theorem energyNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    0 ≤ energyNorm M z :=
  Real.sqrt_nonneg _

theorem energyNorm_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (z : Fin n → ℝ) :
    (energyNorm M z) ^ 2 = energySq M z :=
  Real.sq_sqrt (energySq_nonneg hM z)

theorem energySq_bilin_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x y : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  have hsymm : Mᵀ = M := Matrix.isHermitian_iff_isSymm.mp hM
  calc
    x ⬝ᵥ (M *ᵥ y) = (x ᵥ* M) ⬝ᵥ y := Matrix.dotProduct_mulVec x M y
    _ = (Mᵀ *ᵥ x) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
    _ = (M *ᵥ x) ⬝ᵥ y := by rw [hsymm]
    _ = y ⬝ᵥ (M *ᵥ x) := dotProduct_comm _ _

theorem energySq_add {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x y : Fin n → ℝ) :
    energySq M (x + y) = energySq M x + 2 * (x ⬝ᵥ (M *ᵥ y)) + energySq M y := by
  unfold energySq
  rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
    energySq_bilin_symm hM y x]
  ring

theorem energySq_sub {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (x y : Fin n → ℝ) :
    energySq M (x - y) = energySq M x - 2 * (x ⬝ᵥ (M *ᵥ y)) + energySq M y := by
  unfold energySq
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    energySq_bilin_symm hM y x]
  ring

theorem energySq_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    energySq M (-x) = energySq M x := by
  unfold energySq
  rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

theorem energyNorm_sub_comm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    energyNorm M (x - y) = energyNorm M (y - x) := by
  unfold energyNorm
  rw [← neg_sub y x, energySq_neg]

theorem energySq_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (x : Fin n → ℝ) :
    energySq M (a • x) = a ^ 2 * energySq M x := by
  unfold energySq
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

theorem energyNorm_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (x : Fin n → ℝ) :
    energyNorm M (a • x) = |a| * energyNorm M x := by
  unfold energyNorm
  rw [energySq_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

theorem energy_cauchy_schwarz {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x y : Fin n → ℝ) :
    (x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ energySq M x * energySq M y := by
  by_cases hx : energySq M x = 0
  · have hzero : ∀ t : ℝ, 0 ≤ 2 * t * (x ⬝ᵥ (M *ᵥ y)) + energySq M y := by
      intro t
      have h := energySq_nonneg hM (t • x + y)
      rw [energySq_add hM.1, energySq_smul, hx, mul_zero, zero_add] at h
      have hdot : (t • x) ⬝ᵥ (M *ᵥ y) = t * (x ⬝ᵥ (M *ᵥ y)) := by
        rw [smul_dotProduct, smul_eq_mul]
      rw [hdot] at h
      linarith
    have hxy : x ⬝ᵥ (M *ᵥ y) = 0 := by
      by_contra hne
      have h := hzero (-(energySq M y + 1) / (2 * (x ⬝ᵥ (M *ᵥ y))))
      have h2ne : 2 * (x ⬝ᵥ (M *ᵥ y)) ≠ 0 := mul_ne_zero two_ne_zero hne
      have hmul : 2 * (-(energySq M y + 1) / (2 * (x ⬝ᵥ (M *ᵥ y)))) * (x ⬝ᵥ (M *ᵥ y)) =
          -(energySq M y + 1) := by
        field_simp [hne]
      linarith
    rw [hxy, hx]
    simp
  · have hxpos : 0 < energySq M x := lt_of_le_of_ne (energySq_nonneg hM x) (Ne.symm hx)
    have h := energySq_nonneg hM ((-(x ⬝ᵥ (M *ᵥ y)) / energySq M x) • x + y)
    rw [energySq_add hM.1, energySq_smul] at h
    have hdot : ((-(x ⬝ᵥ (M *ᵥ y)) / energySq M x) • x) ⬝ᵥ (M *ᵥ y) =
        (-(x ⬝ᵥ (M *ᵥ y)) / energySq M x) * (x ⬝ᵥ (M *ᵥ y)) := by
      rw [smul_dotProduct, smul_eq_mul]
    rw [hdot] at h
    have hrew : (-(x ⬝ᵥ (M *ᵥ y)) / energySq M x) ^ 2 * energySq M x +
        2 * ((-(x ⬝ᵥ (M *ᵥ y)) / energySq M x) * (x ⬝ᵥ (M *ᵥ y))) + energySq M y =
        (energySq M x * energySq M y - (x ⬝ᵥ (M *ᵥ y)) ^ 2) / energySq M x := by
      field_simp [ne_of_gt hxpos]
      ring
    rw [hrew] at h
    have hnum : 0 ≤ energySq M x * energySq M y - (x ⬝ᵥ (M *ᵥ y)) ^ 2 := by
      have := mul_nonneg h (le_of_lt hxpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hxpos)] at this
    linarith

theorem energyNorm_add_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x y : Fin n → ℝ) :
    energyNorm M (x + y) ≤ energyNorm M x + energyNorm M y := by
  have hcs := energy_cauchy_schwarz hM x y
  have hdot : x ⬝ᵥ (M *ᵥ y) ≤ energyNorm M x * energyNorm M y := by
    have h1 : x ⬝ᵥ (M *ᵥ y) ≤ |x ⬝ᵥ (M *ᵥ y)| := le_abs_self _
    have h2 : |x ⬝ᵥ (M *ᵥ y)| ≤ energyNorm M x * energyNorm M y := by
      rw [← Real.sqrt_sq_eq_abs, energyNorm, energyNorm,
        ← Real.sqrt_mul (energySq_nonneg hM x)]
      exact Real.sqrt_le_sqrt hcs
    exact h1.trans h2
  have hsq : energySq M (x + y) ≤ (energyNorm M x + energyNorm M y) ^ 2 := by
    rw [energySq_add hM.1]
    have hxx := energyNorm_sq hM x
    have hyy := energyNorm_sq hM y
    nlinarith
  calc
    energyNorm M (x + y) = Real.sqrt (energySq M (x + y)) := rfl
    _ ≤ Real.sqrt ((energyNorm M x + energyNorm M y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = energyNorm M x + energyNorm M y :=
        Real.sqrt_sq (add_nonneg (energyNorm_nonneg M x) (energyNorm_nonneg M y))

theorem energyNorm_sub_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (x y z : Fin n → ℝ) :
    energyNorm M (x - z) ≤ energyNorm M (x - y) + energyNorm M (y - z) := by
  have heq : x - z = (x - y) + (y - z) := by abel
  rw [heq]
  exact energyNorm_add_le hM (x - y) (y - z)

/-- Completing the square for the quadratic objective `p ⬝ᵥ r - (1/2) pᵀ M p` around
`Δ* = M⁻¹ r`. -/
theorem quadratic_complete_square {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (r p : Fin n → ℝ) :
    p ⬝ᵥ r - (1 / 2 : ℝ) * energySq M p =
      (1 / 2 : ℝ) * energySq M (M⁻¹ *ᵥ r) - (1 / 2 : ℝ) * energySq M (p - M⁻¹ *ᵥ r) := by
  have hinv : M *ᵥ (M⁻¹ *ᵥ r) = r := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  rw [energySq_sub hM.1 p (M⁻¹ *ᵥ r), hinv]
  ring

theorem energySq_inv_mulVec_ge {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {Λ_max : ℝ} (hΛ_pos : 0 < Λ_max)
    (hΛ : ∀ z : Fin n → ℝ, energySq M z ≤ Λ_max * l2Sq z)
    (r : Fin n → ℝ) :
    l2Sq r / Λ_max ≤ energySq M (M⁻¹ *ᵥ r) := by
  let z : Fin n → ℝ := (1 / Λ_max) • r
  have hcomp := quadratic_complete_square hM r z
  have hnonneg : 0 ≤ energySq M (z - M⁻¹ *ᵥ r) := energySq_nonneg hM.posSemidef _
  have hquad : z ⬝ᵥ r - (1 / 2 : ℝ) * energySq M z ≤ (1 / 2 : ℝ) * energySq M (M⁻¹ *ᵥ r) := by
    linarith
  have hzr : z ⬝ᵥ r = l2Sq r / Λ_max := by
    simp only [z, dotProduct, l2Sq, Pi.smul_apply, smul_eq_mul, one_div]
    rw [div_eq_inv_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hzM : energySq M z ≤ l2Sq r / Λ_max := by
    rw [show z = (1 / Λ_max) • r from rfl, energySq_smul]
    have h1 := hΛ r
    have h2 : (1 / Λ_max) ^ 2 * energySq M r ≤ (1 / Λ_max) ^ 2 * (Λ_max * l2Sq r) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have h3 : (1 / Λ_max) ^ 2 * (Λ_max * l2Sq r) = l2Sq r / Λ_max := by
      field_simp [ne_of_gt hΛ_pos]
    exact h2.trans_eq h3
  linarith

theorem energySq_inv_mulVec_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {g_min : ℝ} (hg_pos : 0 < g_min)
    (hg : ∀ z : Fin n → ℝ, g_min * l2Sq z ≤ energySq M z)
    (r : Fin n → ℝ) :
    energySq M (M⁻¹ *ᵥ r) ≤ l2Sq r / g_min := by
  set v : Fin n → ℝ := M⁻¹ *ᵥ r
  have hMv : M *ᵥ v = r := by
    simp only [v, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM.isUnit),
      Matrix.one_mulVec]
  have hcs : (v ⬝ᵥ r) ^ 2 ≤ l2Sq v * l2Sq r := by
    simpa [dotProduct, l2Sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v r
  have heq : energySq M v = v ⬝ᵥ r := by
    simp only [energySq, hMv]
  have hlo : g_min * l2Sq v ≤ energySq M v := hg v
  have hE_nonneg : 0 ≤ energySq M v := energySq_nonneg hM.posSemidef v
  by_cases hE0 : energySq M v = 0
  · rw [hE0]
    exact div_nonneg (l2Sq_nonneg r) (le_of_lt hg_pos)
  · have hEpos : 0 < energySq M v := lt_of_le_of_ne hE_nonneg (Ne.symm hE0)
    have hmul : g_min * (energySq M v) ^ 2 ≤ energySq M v * l2Sq r := by
      calc
        g_min * (energySq M v) ^ 2 = g_min * (v ⬝ᵥ r) ^ 2 := by rw [heq]
        _ ≤ g_min * (l2Sq v * l2Sq r) := mul_le_mul_of_nonneg_left hcs (le_of_lt hg_pos)
        _ = (g_min * l2Sq v) * l2Sq r := by ring
        _ ≤ energySq M v * l2Sq r := mul_le_mul_of_nonneg_right hlo (l2Sq_nonneg r)
    have hstep : g_min * energySq M v ≤ l2Sq r := by nlinarith
    exact (le_div_iff₀ hg_pos).mpr (by linarith)

/-! ## Bidirected Grounded Electrical-Flow Lagrangian Dual -/

/-- Exact 1D box-constrained quadratic conjugate
`min_{f ∈ [0, M_box]} (f² / (2 c) - δ f)` for conductance `c > 0` and box bound `M_box ≥ 0`. -/
noncomputable def arcDual (c M_box δ : ℝ) : ℝ :=
  let f := min M_box (max 0 (c * δ))
  f ^ 2 / (2 * c) - δ * f

theorem arcDual_le {c M_box δ f : ℝ} (hc : 0 < c) (hf0 : 0 ≤ f) (hfM : f ≤ M_box) :
    arcDual c M_box δ ≤ f ^ 2 / (2 * c) - δ * f := by
  unfold arcDual
  set fStar : ℝ := min M_box (max 0 (c * δ))
  have hdiff : (f ^ 2 / (2 * c) - δ * f) - (fStar ^ 2 / (2 * c) - δ * fStar) =
      (f - fStar) ^ 2 / (2 * c) + (fStar / c - δ) * (f - fStar) := by
    field_simp [ne_of_gt hc]
    ring
  have hterm1 : 0 ≤ (f - fStar) ^ 2 / (2 * c) := div_nonneg (sq_nonneg _) (by linarith)
  have hterm2 : 0 ≤ (fStar / c - δ) * (f - fStar) := by
    by_cases h1 : c * δ ≤ 0
    · have hmax : max 0 (c * δ) = 0 := max_eq_left h1
      have hM0 : 0 ≤ M_box := hf0.trans hfM
      have hfS : fStar = 0 := by simp [fStar, hmax, min_eq_right hM0]
      rw [hfS, zero_div, zero_sub, sub_zero]
      have hδ : δ ≤ 0 := by nlinarith
      exact mul_nonneg (by linarith) hf0
    · push Not at h1
      have hmax : max 0 (c * δ) = c * δ := max_eq_right (le_of_lt h1)
      by_cases h2 : c * δ ≤ M_box
      · have hfS : fStar = c * δ := by simp [fStar, hmax, min_eq_right h2]
        rw [hfS, mul_div_cancel_left₀ _ (ne_of_gt hc), sub_self, zero_mul]
      · push Not at h2
        have hfS : fStar = M_box := by simp [fStar, hmax, min_eq_left (le_of_lt h2)]
        rw [hfS]
        have hfac1 : M_box / c - δ ≤ 0 := by
          have : M_box / c < δ := (div_lt_iff₀ hc).mpr (by linarith)
          linarith
        have hfac2 : f - M_box ≤ 0 := by linarith
        exact mul_nonneg_of_nonpos_of_nonpos hfac1 hfac2
  linarith

theorem arcDual_eq_sInf {c M_box δ : ℝ} (hc : 0 < c) (hM : 0 ≤ M_box) :
    arcDual c M_box δ =
      sInf { y : ℝ | ∃ f ∈ Set.Icc (0 : ℝ) M_box, y = f ^ 2 / (2 * c) - δ * f } := by
  set fStar : ℝ := min M_box (max 0 (c * δ))
  have hfStar_mem : fStar ∈ Set.Icc (0 : ℝ) M_box :=
    ⟨le_min hM (le_max_left _ _), min_le_left _ _⟩
  apply le_antisymm
  · apply le_csInf
    · exact ⟨fStar ^ 2 / (2 * c) - δ * fStar, fStar, hfStar_mem, rfl⟩
    · rintro y ⟨f, ⟨hf0, hfM⟩, rfl⟩
      exact arcDual_le hc hf0 hfM
  · apply csInf_le
    · refine ⟨arcDual c M_box δ, ?_⟩
      rintro y ⟨f, ⟨hf0, hfM⟩, rfl⟩
      exact arcDual_le hc hf0 hfM
    · exact ⟨fStar, hfStar_mem, rfl⟩

theorem arcDual_nonbinding_eq {c M_box δ : ℝ} (hc : 0 < c)
    (hnb : c * max 0 δ ≤ M_box) :
    arcDual c M_box δ = -(1 / 2 : ℝ) * c * (max 0 δ) ^ 2 := by
  unfold arcDual
  have hmax_eq : max 0 (c * δ) = c * max 0 δ := by
    by_cases hδ : 0 ≤ δ
    · rw [max_eq_right hδ, max_eq_right (mul_nonneg (le_of_lt hc) hδ)]
    · push Not at hδ
      rw [max_eq_left (le_of_lt hδ), mul_zero,
        max_eq_left (le_of_lt (mul_neg_of_pos_of_neg hc hδ))]
  rw [hmax_eq, min_eq_right hnb]
  by_cases hδ : 0 ≤ δ
  · rw [max_eq_right hδ]
    field_simp [ne_of_gt hc]
    ring
  · push Not at hδ
    rw [max_eq_left (le_of_lt hδ)]
    ring

theorem arcDual_pair_nonbinding {c M_box δ : ℝ} (hc : 0 < c)
    (hnb1 : c * max 0 δ ≤ M_box) (hnb2 : c * max 0 (-δ) ≤ M_box) :
    arcDual c M_box δ + arcDual c M_box (-δ) = -(1 / 2 : ℝ) * c * δ ^ 2 := by
  rw [arcDual_nonbinding_eq hc hnb1, arcDual_nonbinding_eq hc hnb2]
  by_cases hδ : 0 ≤ δ
  · rw [max_eq_right hδ, max_eq_left (by linarith)]
    ring
  · push Not at hδ
    rw [max_eq_left (le_of_lt hδ), max_eq_right (by linarith)]
    ring

/-- Lower bound on the single-arc Lagrangian gap when the box constraint `M_box` is hit
(`M_box ≤ c * δ`). -/
theorem arcDual_gap_of_binding {c M_box δ f : ℝ} (hc : 0 < c)
    (hf0 : 0 ≤ f) (hfM : f ≤ M_box) (hbind : M_box ≤ c * δ) :
    (M_box - f) ^ 2 / (2 * c) ≤ (f ^ 2 / (2 * c) - δ * f) - arcDual c M_box δ := by
  have hM0 : 0 ≤ M_box := hf0.trans hfM
  have hfStar : min M_box (max 0 (c * δ)) = M_box := by
    rw [max_eq_right (hM0.trans hbind), min_eq_left hbind]
  have hdual : arcDual c M_box δ = M_box ^ 2 / (2 * c) - δ * M_box := by
    unfold arcDual
    rw [hfStar]
  rw [hdual]
  have hδ : M_box / c ≤ δ := (div_le_iff₀ hc).mpr (by linarith)
  have h1 : (M_box / c) * (M_box - f) ≤ δ * (M_box - f) :=
    mul_le_mul_of_nonneg_right hδ (by linarith)
  have hident : (M_box / c) * (M_box - f) - (M_box ^ 2 - f ^ 2) / (2 * c) =
      (M_box - f) ^ 2 / (2 * c) := by
    field_simp [ne_of_gt hc]
    ring
  have hrew : (f ^ 2 / (2 * c) - δ * f) - (M_box ^ 2 / (2 * c) - δ * M_box) =
      δ * (M_box - f) - (M_box ^ 2 - f ^ 2) / (2 * c) := by
    ring
  linarith

/-- Feasible flow on the bidirected grounded network `V ∪ {⋆}` with box `[0, M_box]` and
demands `r` on `V` (and `-∑ v, r v` on `⋆`). -/
structure BidirFlow {n m : ℕ} (tail head : Fin m → Fin n) (r : Fin n → ℝ)
    (M_box : ℝ) where
  /-- Ground arc flow `⋆ → v`. -/
  gIn : Fin n → ℝ
  /-- Ground arc flow `v → ⋆`. -/
  gOut : Fin n → ℝ
  /-- Forward edge flow `tail e → head e`. -/
  eFwd : Fin m → ℝ
  /-- Backward edge flow `head e → tail e`. -/
  eBwd : Fin m → ℝ
  gIn_nonneg : ∀ v, 0 ≤ gIn v
  gIn_le : ∀ v, gIn v ≤ M_box
  gOut_nonneg : ∀ v, 0 ≤ gOut v
  gOut_le : ∀ v, gOut v ≤ M_box
  eFwd_nonneg : ∀ e, 0 ≤ eFwd e
  eFwd_le : ∀ e, eFwd e ≤ M_box
  eBwd_nonneg : ∀ e, 0 ≤ eBwd e
  eBwd_le : ∀ e, eBwd e ≤ M_box
  /-- Flow conservation at every vertex `v ∈ V`: `inflow(f, v) = r v`. -/
  demand : ∀ v : Fin n,
    (gIn v - gOut v) +
      (∑ e : Fin m, if head e = v then eFwd e else 0) -
      (∑ e : Fin m, if tail e = v then eFwd e else 0) +
      (∑ e : Fin m, if tail e = v then eBwd e else 0) -
      (∑ e : Fin m, if head e = v then eBwd e else 0) = r v

/-- Quadratic electrical energy cost of a bidirected grounded flow. -/
noncomputable def bidirCost {n m : ℕ} (g : Fin n → ℝ) (tail head : Fin m → Fin n) (w : Fin m → ℝ)
    {r : Fin n → ℝ} {M_box : ℝ} (f : BidirFlow tail head r M_box) : ℝ :=
  (∑ v : Fin n, ((f.gIn v) ^ 2 / (2 * g v) + (f.gOut v) ^ 2 / (2 * g v))) +
    (∑ e : Fin m, ((f.eFwd e) ^ 2 / (2 * w e) + (f.eBwd e) ^ 2 / (2 * w e)))

/-- Exact Lagrangian dual of the bidirected grounded electrical-flow problem at vertex
potentials `p : Option (Fin n) → ℝ` (`none` is the ground vertex `⋆`). -/
noncomputable def bidirDual {n m : ℕ} (g : Fin n → ℝ) (tail head : Fin m → Fin n) (w : Fin m → ℝ)
    (r : Fin n → ℝ) (M_box : ℝ) (p : Option (Fin n) → ℝ) : ℝ :=
  (∑ v : Fin n, (p (some v) - p none) * r v) +
    (∑ v : Fin n,
      (arcDual (g v) M_box (p (some v) - p none) +
        arcDual (g v) M_box (p none - p (some v)))) +
    (∑ e : Fin m,
      (arcDual (w e) M_box (p (some (head e)) - p (some (tail e))) +
        arcDual (w e) M_box (p (some (tail e)) - p (some (head e)))))

/-- Exact gap decomposition between primal cost `bidirCost f` and Lagrangian dual
`bidirDual p` for any feasible flow `f`. -/
theorem bidirCost_sub_bidirDual {n m : ℕ} (g : Fin n → ℝ) (tail head : Fin m → Fin n)
    (w : Fin m → ℝ) {r : Fin n → ℝ} {M_box : ℝ}
    (f : BidirFlow tail head r M_box) (p : Option (Fin n) → ℝ) :
    bidirCost g tail head w f - bidirDual g tail head w r M_box p =
      (∑ v : Fin n,
        (((f.gIn v) ^ 2 / (2 * g v) - (p (some v) - p none) * f.gIn v -
            arcDual (g v) M_box (p (some v) - p none)) +
         ((f.gOut v) ^ 2 / (2 * g v) - (p none - p (some v)) * f.gOut v -
            arcDual (g v) M_box (p none - p (some v))))) +
      (∑ e : Fin m,
        (((f.eFwd e) ^ 2 / (2 * w e) - (p (some (head e)) - p (some (tail e))) * f.eFwd e -
            arcDual (w e) M_box (p (some (head e)) - p (some (tail e)))) +
         ((f.eBwd e) ^ 2 / (2 * w e) - (p (some (tail e)) - p (some (head e))) * f.eBwd e -
            arcDual (w e) M_box (p (some (tail e)) - p (some (head e)))))) := by
  let pt : Fin n → ℝ := fun v => p (some v) - p none
  have hsum_r : ∑ v : Fin n, pt v * r v =
      (∑ v : Fin n, (pt v * f.gIn v + (-pt v) * f.gOut v)) +
      (∑ e : Fin m,
        ((pt (head e) - pt (tail e)) * f.eFwd e + (pt (tail e) - pt (head e)) * f.eBwd e)) := by
    have hdem : ∑ v : Fin n, pt v * r v =
        ∑ v : Fin n, pt v *
          ((f.gIn v - f.gOut v) +
            (∑ e : Fin m, if head e = v then f.eFwd e else 0) -
            (∑ e : Fin m, if tail e = v then f.eFwd e else 0) +
            (∑ e : Fin m, if tail e = v then f.eBwd e else 0) -
            (∑ e : Fin m, if head e = v then f.eBwd e else 0)) :=
      Finset.sum_congr rfl (fun v _ => by rw [f.demand v])
    rw [hdem]
    have hswap : ∀ (idx : Fin m → Fin n) (val : Fin m → ℝ),
        ∑ v : Fin n, pt v * (∑ e : Fin m, if idx e = v then val e else 0) =
          ∑ e : Fin m, pt (idx e) * val e := by
      intro idx val
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_eq_single (idx e)]
      · simp
      · intro v _ hv
        simp [Ne.symm hv]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hsplit : ∑ v : Fin n, pt v *
          ((f.gIn v - f.gOut v) +
            (∑ e : Fin m, if head e = v then f.eFwd e else 0) -
            (∑ e : Fin m, if tail e = v then f.eFwd e else 0) +
            (∑ e : Fin m, if tail e = v then f.eBwd e else 0) -
            (∑ e : Fin m, if head e = v then f.eBwd e else 0)) =
        (∑ v : Fin n, pt v * (f.gIn v - f.gOut v)) +
        (∑ v : Fin n, pt v * (∑ e : Fin m, if head e = v then f.eFwd e else 0)) -
        (∑ v : Fin n, pt v * (∑ e : Fin m, if tail e = v then f.eFwd e else 0)) +
        (∑ v : Fin n, pt v * (∑ e : Fin m, if tail e = v then f.eBwd e else 0)) -
        (∑ v : Fin n, pt v * (∑ e : Fin m, if head e = v then f.eBwd e else 0)) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsplit, hswap head f.eFwd, hswap tail f.eFwd, hswap tail f.eBwd, hswap head f.eBwd]
    have hg_eq : ∑ v : Fin n, pt v * (f.gIn v - f.gOut v) =
        ∑ v : Fin n, (pt v * f.gIn v + (-pt v) * f.gOut v) :=
      Finset.sum_congr rfl (fun v _ => by ring)
    have he_eq : (∑ e : Fin m, pt (head e) * f.eFwd e) -
          (∑ e : Fin m, pt (tail e) * f.eFwd e) +
          (∑ e : Fin m, pt (tail e) * f.eBwd e) -
          (∑ e : Fin m, pt (head e) * f.eBwd e) =
        ∑ e : Fin m,
          ((pt (head e) - pt (tail e)) * f.eFwd e + (pt (tail e) - pt (head e)) * f.eBwd e) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    linarith
  have hdiff_pt : ∀ u v : Fin n, pt u - pt v = p (some u) - p (some v) := by
    intro u v; simp only [pt]; ring
  have hneg_pt : ∀ v : Fin n, -pt v = p none - p (some v) := by
    intro v; simp only [pt]; ring
  unfold bidirCost bidirDual
  change (∑ v : Fin n, ((f.gIn v) ^ 2 / (2 * g v) + (f.gOut v) ^ 2 / (2 * g v))) +
    (∑ e : Fin m, ((f.eFwd e) ^ 2 / (2 * w e) + (f.eBwd e) ^ 2 / (2 * w e))) -
    ((∑ v : Fin n, pt v * r v) +
      (∑ v : Fin n,
        (arcDual (g v) M_box (p (some v) - p none) +
          arcDual (g v) M_box (p none - p (some v)))) +
      (∑ e : Fin m,
        (arcDual (w e) M_box (p (some (head e)) - p (some (tail e))) +
          arcDual (w e) M_box (p (some (tail e)) - p (some (head e)))))) = _
  rw [hsum_r]
  simp_rw [hdiff_pt, hneg_pt]
  have hG : (∑ v : Fin n, ((f.gIn v) ^ 2 / (2 * g v) + (f.gOut v) ^ 2 / (2 * g v))) -
      (∑ v : Fin n, (pt v * f.gIn v + (p none - p (some v)) * f.gOut v)) -
      (∑ v : Fin n,
        (arcDual (g v) M_box (p (some v) - p none) +
          arcDual (g v) M_box (p none - p (some v)))) =
      ∑ v : Fin n,
        (((f.gIn v) ^ 2 / (2 * g v) - (p (some v) - p none) * f.gIn v -
            arcDual (g v) M_box (p (some v) - p none)) +
         ((f.gOut v) ^ 2 / (2 * g v) - (p none - p (some v)) * f.gOut v -
            arcDual (g v) M_box (p none - p (some v)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    simp only [pt]
    ring
  have hE : (∑ e : Fin m, ((f.eFwd e) ^ 2 / (2 * w e) + (f.eBwd e) ^ 2 / (2 * w e))) -
      (∑ e : Fin m,
        ((p (some (head e)) - p (some (tail e))) * f.eFwd e +
          (p (some (tail e)) - p (some (head e))) * f.eBwd e)) -
      (∑ e : Fin m,
        (arcDual (w e) M_box (p (some (head e)) - p (some (tail e))) +
          arcDual (w e) M_box (p (some (tail e)) - p (some (head e))))) =
      ∑ e : Fin m,
        (((f.eFwd e) ^ 2 / (2 * w e) - (p (some (head e)) - p (some (tail e))) * f.eFwd e -
            arcDual (w e) M_box (p (some (head e)) - p (some (tail e)))) +
         ((f.eBwd e) ^ 2 / (2 * w e) - (p (some (tail e)) - p (some (head e))) * f.eBwd e -
            arcDual (w e) M_box (p (some (tail e)) - p (some (head e))))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  linarith

/-- Explicit interior feasible starting flow `f₀` in `[1, 3]` for any demand `r` with
`‖r‖_∞ ≤ 2` and box bound `M_box ≥ 3` (THEORY.md §4.1). -/
noncomputable def bidirStartFlow {n m : ℕ} (tail head : Fin m → Fin n) {r : Fin n → ℝ}
    (hr : ∀ v, |r v| ≤ 2) {M_box : ℝ} (hM : 3 ≤ M_box) :
    BidirFlow tail head r M_box where
  gIn v := if 0 ≤ r v then 1 + r v else 1
  gOut v := if 0 ≤ r v then 1 else 1 - r v
  eFwd _ := 1
  eBwd _ := 1
  gIn_nonneg v := by split_ifs with h <;> linarith
  gIn_le v := by
    have hle := (abs_le.mp (hr v)).2
    split_ifs with h <;> linarith
  gOut_nonneg v := by split_ifs with h <;> linarith
  gOut_le v := by
    have hge := (abs_le.mp (hr v)).1
    split_ifs with h <;> linarith
  eFwd_nonneg _ := by linarith
  eFwd_le _ := by linarith
  eBwd_nonneg _ := by linarith
  eBwd_le _ := by linarith
  demand v := by
    split_ifs with h <;> ring

theorem bidirStartFlow_le_three {n m : ℕ} (tail head : Fin m → Fin n) {r : Fin n → ℝ}
    (hr : ∀ v, |r v| ≤ 2) {M_box : ℝ} (hM : 3 ≤ M_box) :
    (∀ v, (bidirStartFlow tail head hr hM).gIn v ≤ 3) ∧
    (∀ v, (bidirStartFlow tail head hr hM).gOut v ≤ 3) ∧
    (∀ e, (bidirStartFlow tail head hr hM).eFwd e ≤ 3) ∧
    (∀ e, (bidirStartFlow tail head hr hM).eBwd e ≤ 3) := by
  refine ⟨?_, ?_, fun _ => by norm_num [bidirStartFlow], fun _ => by norm_num [bidirStartFlow]⟩
  · intro v
    have hle := (abs_le.mp (hr v)).2
    simp only [bidirStartFlow]
    split_ifs <;> linarith
  · intro v
    have hge := (abs_le.mp (hr v)).1
    simp only [bidirStartFlow]
    split_ifs <;> linarith

theorem bidirStartFlow_cost_le {n m : ℕ} {g : Fin n → ℝ} {g_min : ℝ}
    (hg_pos : 0 < g_min) (hg_lo : ∀ v, g_min ≤ g v)
    (tail head : Fin m → Fin n) {w : Fin m → ℝ} {w_min : ℝ}
    (hw_pos : 0 < w_min) (hw_lo : ∀ e, w_min ≤ w e)
    {r : Fin n → ℝ} (hr : ∀ v, |r v| ≤ 2) {M_box : ℝ} (hM : 3 ≤ M_box) :
    bidirCost g tail head w (bidirStartFlow tail head hr hM) ≤
      5 * (n : ℝ) / g_min + (m : ℝ) / w_min := by
  have hb := bidirStartFlow_le_three tail head hr hM
  unfold bidirCost
  have hG : ∑ v : Fin n,
      (((bidirStartFlow tail head hr hM).gIn v) ^ 2 / (2 * g v) +
        ((bidirStartFlow tail head hr hM).gOut v) ^ 2 / (2 * g v)) ≤
      5 * (n : ℝ) / g_min := by
    calc
      ∑ v : Fin n,
          (((bidirStartFlow tail head hr hM).gIn v) ^ 2 / (2 * g v) +
            ((bidirStartFlow tail head hr hM).gOut v) ^ 2 / (2 * g v))
          ≤ ∑ _v : Fin n, (5 : ℝ) / g_min := by
            apply Finset.sum_le_sum
            intro v _
            have hgv : 0 < g v := lt_of_lt_of_le hg_pos (hg_lo v)
            have hnum : ((bidirStartFlow tail head hr hM).gIn v) ^ 2 +
                ((bidirStartFlow tail head hr hM).gOut v) ^ 2 ≤ 10 := by
              have hle := (abs_le.mp (hr v)).2
              have hge := (abs_le.mp (hr v)).1
              simp only [bidirStartFlow]
              split_ifs with h
              · nlinarith
              · nlinarith
            have h1 : ((bidirStartFlow tail head hr hM).gIn v) ^ 2 / (2 * g v) +
                ((bidirStartFlow tail head hr hM).gOut v) ^ 2 / (2 * g v) =
                (((bidirStartFlow tail head hr hM).gIn v) ^ 2 +
                  ((bidirStartFlow tail head hr hM).gOut v) ^ 2) / (2 * g v) := by
              rw [add_div]
            rw [h1]
            have h2 : (((bidirStartFlow tail head hr hM).gIn v) ^ 2 +
                ((bidirStartFlow tail head hr hM).gOut v) ^ 2) / (2 * g v) ≤
                10 / (2 * g v) :=
              div_le_div_of_nonneg_right hnum (by linarith)
            have h3 : 10 / (2 * g v) = 5 / g v := by field_simp [ne_of_gt hgv]; ring
            have h4 : 5 / g v ≤ 5 / g_min :=
              div_le_div_of_nonneg_left (by norm_num) hg_pos (hg_lo v)
            linarith
      _ = 5 * (n : ℝ) / g_min := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hE : ∑ e : Fin m,
      (((bidirStartFlow tail head hr hM).eFwd e) ^ 2 / (2 * w e) +
        ((bidirStartFlow tail head hr hM).eBwd e) ^ 2 / (2 * w e)) ≤
      (m : ℝ) / w_min := by
    calc
      ∑ e : Fin m,
          (((bidirStartFlow tail head hr hM).eFwd e) ^ 2 / (2 * w e) +
            ((bidirStartFlow tail head hr hM).eBwd e) ^ 2 / (2 * w e))
          ≤ ∑ _e : Fin m, (1 : ℝ) / w_min := by
            apply Finset.sum_le_sum
            intro e _
            have hwe : 0 < w e := lt_of_lt_of_le hw_pos (hw_lo e)
            simp only [bidirStartFlow, one_pow]
            have h1 : 1 / (2 * w e) + 1 / (2 * w e) = 1 / w e := by
              field_simp [ne_of_gt hwe]; ring
            rw [h1]
            exact div_le_div_of_nonneg_left (by norm_num) hw_pos (hw_lo e)
      _ = (m : ℝ) / w_min := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

/-- **Bidirected Electrical-Flow Lagrangian Dual Identity (THEORY.md §4.1)**:
Given any feasible flow `f₀` with all arc values `≤ 3` and cost `≤ K₀`, if
`M_box ≥ max(12, √(4 (K₀ + 1) w_max))` (where `w_max` bounds all conductances `g v, w e`)
and `bidirDual ... p > -1`, then:
1. Every box constraint is strictly non-binding, and
2. `bidirDual ... p = ⟨p̃, r⟩ - (1/2) p̃ᵀ M p̃ = (1/2) ‖Δ*‖_M² - (1/2) ‖p̃ - Δ*‖_M²`,
   where `p̃ v = p (some v) - p none` and `Δ* = M⁻¹ r`. -/
theorem bidirDual_nonbinding_and_exact {n m : ℕ}
    {g : Fin n → ℝ} (hg : ∀ v, 0 < g v)
    (tail head : Fin m → Fin n) {w : Fin m → ℝ} (hw : ∀ e, 0 < w e)
    {r : Fin n → ℝ} {M_box K₀ w_max : ℝ}
    (hK₀ : 0 ≤ K₀) (hw_max_pos : 0 < w_max)
    (hg_max : ∀ v, g v ≤ w_max) (hw_max : ∀ e, w e ≤ w_max)
    (hM_ge : max 12 (Real.sqrt (4 * (K₀ + 1) * w_max)) ≤ M_box)
    (f₀ : BidirFlow tail head r M_box)
    (hf₀_gIn : ∀ v, f₀.gIn v ≤ 3) (hf₀_gOut : ∀ v, f₀.gOut v ≤ 3)
    (hf₀_eFwd : ∀ e, f₀.eFwd e ≤ 3) (hf₀_eBwd : ∀ e, f₀.eBwd e ≤ 3)
    (hf₀_cost : bidirCost g tail head w f₀ ≤ K₀)
    {p : Option (Fin n) → ℝ} (hdual_gt : -1 < bidirDual g tail head w r M_box p) :
    (∀ v, g v * max 0 (p (some v) - p none) ≤ M_box ∧
          g v * max 0 (p none - p (some v)) ≤ M_box) ∧
    (∀ e, w e * max 0 (p (some (head e)) - p (some (tail e))) ≤ M_box ∧
          w e * max 0 (p (some (tail e)) - p (some (head e))) ≤ M_box) ∧
    bidirDual g tail head w r M_box p =
      (fun v => p (some v) - p none) ⬝ᵥ r -
        (1 / 2 : ℝ) * energySq (groundedLaplacian g tail head w) (fun v => p (some v) - p none) ∧
    bidirDual g tail head w r M_box p =
      (1 / 2 : ℝ) * energySq (groundedLaplacian g tail head w)
          ((groundedLaplacian g tail head w)⁻¹ *ᵥ r) -
        (1 / 2 : ℝ) * energySq (groundedLaplacian g tail head w)
          ((fun v => p (some v) - p none) - (groundedLaplacian g tail head w)⁻¹ *ᵥ r) := by
  have hM12 : 12 ≤ M_box := (le_max_left _ _).trans hM_ge
  have hMsqrt : Real.sqrt (4 * (K₀ + 1) * w_max) ≤ M_box := (le_max_right _ _).trans hM_ge
  have hMsq : 4 * (K₀ + 1) * w_max ≤ M_box ^ 2 := by
    have hnonneg : 0 ≤ 4 * (K₀ + 1) * w_max := by positivity
    calc
      4 * (K₀ + 1) * w_max = (Real.sqrt (4 * (K₀ + 1) * w_max)) ^ 2 :=
        (Real.sq_sqrt hnonneg).symm
      _ ≤ M_box ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (4 * (K₀ + 1) * w_max)]) hMsqrt
  have hgap_total : bidirCost g tail head w f₀ - bidirDual g tail head w r M_box p < K₀ + 1 := by
    linarith
  have hdecomp := bidirCost_sub_bidirDual g tail head w f₀ p
  -- Every individual arc gap is nonnegative.
  have hgIn_nn : ∀ v, 0 ≤ (f₀.gIn v) ^ 2 / (2 * g v) - (p (some v) - p none) * f₀.gIn v -
      arcDual (g v) M_box (p (some v) - p none) := fun v => by
    linarith [arcDual_le (hg v) (f₀.gIn_nonneg v) (f₀.gIn_le v) (δ := p (some v) - p none)]
  have hgOut_nn : ∀ v, 0 ≤ (f₀.gOut v) ^ 2 / (2 * g v) - (p none - p (some v)) * f₀.gOut v -
      arcDual (g v) M_box (p none - p (some v)) := fun v => by
    linarith [arcDual_le (hg v) (f₀.gOut_nonneg v) (f₀.gOut_le v) (δ := p none - p (some v))]
  have heFwd_nn : ∀ e, 0 ≤ (f₀.eFwd e) ^ 2 / (2 * w e) -
      (p (some (head e)) - p (some (tail e))) * f₀.eFwd e -
      arcDual (w e) M_box (p (some (head e)) - p (some (tail e))) := fun e => by
    linarith [arcDual_le (hw e) (f₀.eFwd_nonneg e) (f₀.eFwd_le e)
      (δ := p (some (head e)) - p (some (tail e)))]
  have heBwd_nn : ∀ e, 0 ≤ (f₀.eBwd e) ^ 2 / (2 * w e) -
      (p (some (tail e)) - p (some (head e))) * f₀.eBwd e -
      arcDual (w e) M_box (p (some (tail e)) - p (some (head e))) := fun e => by
    linarith [arcDual_le (hw e) (f₀.eBwd_nonneg e) (f₀.eBwd_le e)
      (δ := p (some (tail e)) - p (some (head e)))]
  -- Helper: any single arc with flow ≤ 3 and gap < K₀ + 1 is strictly non-binding.
  have hnb_of_gap : ∀ {c f δ : ℝ}, 0 < c → c ≤ w_max → 0 ≤ f → f ≤ 3 →
      (f ^ 2 / (2 * c) - δ * f) - arcDual c M_box δ < K₀ + 1 →
      c * max 0 δ ≤ M_box := by
    intro c f δ hc hcmax hf0 hf3 hgap
    by_contra hlt
    push Not at hlt
    have hδpos : 0 < δ := by
      by_contra hδle
      push Not at hδle
      rw [max_eq_left hδle, mul_zero] at hlt
      linarith
    rw [max_eq_right (le_of_lt hδpos)] at hlt
    have hbind : (M_box - f) ^ 2 / (2 * c) ≤ (f ^ 2 / (2 * c) - δ * f) - arcDual c M_box δ :=
      arcDual_gap_of_binding hc hf0 (hf3.trans (by linarith)) (le_of_lt hlt)
    have hMf : (3 / 4 : ℝ) * M_box ≤ M_box - f := by linarith
    have hsq : (9 / 16 : ℝ) * M_box ^ 2 ≤ (M_box - f) ^ 2 := by nlinarith
    have hdiv1 : (9 / 32 : ℝ) * M_box ^ 2 / w_max ≤ (M_box - f) ^ 2 / (2 * c) := by
      have h1 : (9 / 32 : ℝ) * M_box ^ 2 / w_max = (9 / 16 : ℝ) * M_box ^ 2 / (2 * w_max) := by
        ring
      rw [h1]
      exact (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)).trans
        (div_le_div_of_nonneg_right hsq (by linarith))
    have hdiv2 : (9 / 8 : ℝ) * (K₀ + 1) ≤ (9 / 32 : ℝ) * M_box ^ 2 / w_max := by
      rw [le_div_iff₀ hw_max_pos]
      nlinarith
    linarith
  have hGsum_nn : 0 ≤ ∑ v : Fin n,
      (((f₀.gIn v) ^ 2 / (2 * g v) - (p (some v) - p none) * f₀.gIn v -
          arcDual (g v) M_box (p (some v) - p none)) +
       ((f₀.gOut v) ^ 2 / (2 * g v) - (p none - p (some v)) * f₀.gOut v -
          arcDual (g v) M_box (p none - p (some v)))) :=
    Finset.sum_nonneg (fun v _ => add_nonneg (hgIn_nn v) (hgOut_nn v))
  have hEsum_nn : 0 ≤ ∑ e : Fin m,
      (((f₀.eFwd e) ^ 2 / (2 * w e) - (p (some (head e)) - p (some (tail e))) * f₀.eFwd e -
          arcDual (w e) M_box (p (some (head e)) - p (some (tail e)))) +
       ((f₀.eBwd e) ^ 2 / (2 * w e) - (p (some (tail e)) - p (some (head e))) * f₀.eBwd e -
          arcDual (w e) M_box (p (some (tail e)) - p (some (head e))))) :=
    Finset.sum_nonneg (fun e _ => add_nonneg (heFwd_nn e) (heBwd_nn e))
  have hnbG : ∀ v, g v * max 0 (p (some v) - p none) ≤ M_box ∧
      g v * max 0 (p none - p (some v)) ≤ M_box := by
    intro v
    have hsingle := Finset.single_le_sum
      (f := fun u : Fin n =>
        (((f₀.gIn u) ^ 2 / (2 * g u) - (p (some u) - p none) * f₀.gIn u -
            arcDual (g u) M_box (p (some u) - p none)) +
         ((f₀.gOut u) ^ 2 / (2 * g u) - (p none - p (some u)) * f₀.gOut u -
            arcDual (g u) M_box (p none - p (some u)))))
      (fun u _ => add_nonneg (hgIn_nn u) (hgOut_nn u)) (Finset.mem_univ v)
    constructor
    · exact hnb_of_gap (hg v) (hg_max v) (f₀.gIn_nonneg v) (hf₀_gIn v)
        (by linarith [hgOut_nn v])
    · exact hnb_of_gap (hg v) (hg_max v) (f₀.gOut_nonneg v) (hf₀_gOut v)
        (by linarith [hgIn_nn v])
  have hnbE : ∀ e, w e * max 0 (p (some (head e)) - p (some (tail e))) ≤ M_box ∧
      w e * max 0 (p (some (tail e)) - p (some (head e))) ≤ M_box := by
    intro e
    have hsingle := Finset.single_le_sum
      (f := fun e' : Fin m =>
        (((f₀.eFwd e') ^ 2 / (2 * w e') - (p (some (head e')) - p (some (tail e'))) * f₀.eFwd e' -
            arcDual (w e') M_box (p (some (head e')) - p (some (tail e')))) +
         ((f₀.eBwd e') ^ 2 / (2 * w e') - (p (some (tail e')) - p (some (head e'))) * f₀.eBwd e' -
            arcDual (w e') M_box (p (some (tail e')) - p (some (head e'))))))
      (fun e' _ => add_nonneg (heFwd_nn e') (heBwd_nn e')) (Finset.mem_univ e)
    constructor
    · exact hnb_of_gap (hw e) (hw_max e) (f₀.eFwd_nonneg e) (hf₀_eFwd e)
        (by linarith [heBwd_nn e])
    · exact hnb_of_gap (hw e) (hw_max e) (f₀.eBwd_nonneg e) (hf₀_eBwd e)
        (by linarith [heFwd_nn e])
  -- Now evaluate bidirDual explicitly using non-binding.
  let pt : Fin n → ℝ := fun v => p (some v) - p none
  have hdual_eq : bidirDual g tail head w r M_box p =
      pt ⬝ᵥ r - (1 / 2 : ℝ) * energySq (groundedLaplacian g tail head w) pt := by
    unfold bidirDual energySq
    rw [groundedLaplacian_quadForm]
    have hG_eval : ∑ v : Fin n,
        (arcDual (g v) M_box (p (some v) - p none) +
          arcDual (g v) M_box (p none - p (some v))) =
        -(1 / 2 : ℝ) * ∑ v : Fin n, g v * (pt v) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      have hpair := arcDual_pair_nonbinding (hg v) (hnbG v).1
        (by simpa [neg_sub] using (hnbG v).2)
      have hneg : -(p (some v) - p none) = p none - p (some v) := by ring
      rw [hneg] at hpair
      rw [hpair]
      simp only [pt]
      ring
    have hE_eval : ∑ e : Fin m,
        (arcDual (w e) M_box (p (some (head e)) - p (some (tail e))) +
          arcDual (w e) M_box (p (some (tail e)) - p (some (head e)))) =
        -(1 / 2 : ℝ) * ∑ e : Fin m, w e * (pt (tail e) - pt (head e)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      have hpair := arcDual_pair_nonbinding (hw e) (hnbE e).1
        (by simpa [neg_sub] using (hnbE e).2)
      have hneg : -(p (some (head e)) - p (some (tail e))) =
          p (some (tail e)) - p (some (head e)) := by ring
      rw [hneg] at hpair
      rw [hpair]
      simp only [pt]
      ring
    rw [hG_eval, hE_eval]
    change (pt ⬝ᵥ r) + _ + _ = _
    ring
  have hM_pd : (groundedLaplacian g tail head w).PosDef :=
    groundedLaplacian_posDef hg tail head (fun e => le_of_lt (hw e))
  refine ⟨hnbG, hnbE, hdual_eq, ?_⟩
  rw [hdual_eq]
  exact quadratic_complete_square hM_pd r pt

/-! ## One-Step Contraction and Multi-Step Geometric Convergence -/

/-- A `(1 + 1/16) * dual + 1 / (32 Λ_max)` approximation guarantee forces `0 < dual`
(and hence `dual > -1` for non-binding) whenever `9 / (16 Λ_max) ≤ ‖Δ*‖_M²`. -/
theorem sdd_dual_pos_of_approx {D dualVal Λ_max : ℝ} (hΛ : 0 < Λ_max)
    (hD_lo : 9 / (16 * Λ_max) ≤ D)
    (happrox : (1 / 2 : ℝ) * D ≤ (1 + 1 / 16 : ℝ) * dualVal + 1 / (32 * Λ_max)) :
    0 < dualVal := by
  have h1 : 1 / (32 * Λ_max) ≤ (1 / 18 : ℝ) * D := by
    have : 1 / (32 * Λ_max) = (1 / 18 : ℝ) * (9 / (16 * Λ_max)) := by
      field_simp [ne_of_gt hΛ]; ring
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo
  linarith

/-- **One-Step Contraction (`sdd_step_contraction`)**:
From `(1/2) ‖Δ*‖_M² ≤ (1 + 1/16) * dual + 1 / (32 Λ_max)`, `9 / (16 Λ_max) ≤ ‖Δ*‖_M²`,
and `dual = (1/2) ‖Δ*‖_M² - (1/2) ‖p̃ - Δ*‖_M²`, deduce
`‖p̃ - Δ*‖_M ≤ (1/2) ‖Δ*‖_M`. -/
theorem sdd_step_contraction {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {pTilde Δstar : Fin n → ℝ} {dualVal Λ_max : ℝ} (hΛ : 0 < Λ_max)
    (hD_lo : 9 / (16 * Λ_max) ≤ energySq M Δstar)
    (hdual : dualVal =
      (1 / 2 : ℝ) * energySq M Δstar - (1 / 2 : ℝ) * energySq M (pTilde - Δstar))
    (happrox : (1 / 2 : ℝ) * energySq M Δstar ≤
      (1 + 1 / 16 : ℝ) * dualVal + 1 / (32 * Λ_max)) :
    energyNorm M (pTilde - Δstar) ≤ (1 / 2 : ℝ) * energyNorm M Δstar := by
  have hinv : 1 / Λ_max ≤ (16 / 9 : ℝ) * energySq M Δstar := by
    have : 1 / Λ_max = (16 / 9 : ℝ) * (9 / (16 * Λ_max)) := by
      field_simp [ne_of_gt hΛ]
    linarith
  have hE_le : energySq M (pTilde - Δstar) ≤ (1 / 4 : ℝ) * energySq M Δstar := by
    have h1 : 1 / (32 * Λ_max) = (1 / 32 : ℝ) * (1 / Λ_max) := by ring
    rw [hdual, h1] at happrox
    nlinarith [energySq_nonneg hM (pTilde - Δstar)]
  calc
    energyNorm M (pTilde - Δstar) = Real.sqrt (energySq M (pTilde - Δstar)) := rfl
    _ ≤ Real.sqrt ((1 / 4 : ℝ) * energySq M Δstar) := Real.sqrt_le_sqrt hE_le
    _ = Real.sqrt (1 / 4 : ℝ) * Real.sqrt (energySq M Δstar) :=
        Real.sqrt_mul (by norm_num) _
    _ = (1 / 2 : ℝ) * energyNorm M Δstar := by
        have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsqrt]; rfl

/-- One-step iterative refinement error propagation with residual scaling `S_r`, grid
snapping `η_r = 1 / (100 √(n Λ_max / g_min))`, and iterate rounding `δ_round`:
`‖z_next - z*‖_M ≤ (3/5) ‖z - z*‖_M + δ_round`. -/
theorem sdd_one_step_refinement {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {g_min Λ_max : ℝ} (hg_pos : 0 < g_min) (hΛ_pos : 0 < Λ_max)
    (hg_lo : ∀ z : Fin n → ℝ, g_min * l2Sq z ≤ energySq M z)
    (hΛ_hi : ∀ z : Fin n → ℝ, energySq M z ≤ Λ_max * l2Sq z)
    {b z z_next r_grid pTilde : Fin n → ℝ} {S_r δ_round : ℝ} (hS : 0 < S_r)
    (hr_norm : ∃ v : Fin n, 1 ≤ |(b - M *ᵥ z) v / S_r|)
    (hr_grid : ∀ v : Fin n,
      |r_grid v - (b - M *ᵥ z) v / S_r| ≤ 1 / (100 * Real.sqrt ((n : ℝ) * Λ_max / g_min)))
    (hstep : energyNorm M (pTilde - M⁻¹ *ᵥ r_grid) ≤ (1 / 2 : ℝ) * energyNorm M (M⁻¹ *ᵥ r_grid))
    (hround : energyNorm M (z_next - (z + S_r • pTilde)) ≤ δ_round) :
    energyNorm M (z_next - M⁻¹ *ᵥ b) ≤ (3 / 5 : ℝ) * energyNorm M (z - M⁻¹ *ᵥ b) + δ_round := by
  let zStar : Fin n → ℝ := M⁻¹ *ᵥ b
  let rTilde : Fin n → ℝ := (1 / S_r) • (b - M *ᵥ z)
  let ΔStar : Fin n → ℝ := M⁻¹ *ᵥ rTilde
  let ΔGrid : Fin n → ℝ := M⁻¹ *ᵥ r_grid
  have hunit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  -- ΔStar = (1 / S_r) • (zStar - z)
  have hΔStar_eq : ΔStar = (1 / S_r) • (zStar - z) := by
    simp only [ΔStar, rTilde, zStar, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
  -- 1 ≤ l2Sq rTilde
  have hrTilde_ge : 1 ≤ l2Sq rTilde := by
    obtain ⟨v, hv⟩ := hr_norm
    have hv_eq : |rTilde v| = |(b - M *ᵥ z) v / S_r| := by
      simp [rTilde, div_eq_inv_mul]
    have h1 : 1 ≤ (rTilde v) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (rTilde v)]
    exact h1.trans (Finset.single_le_sum (fun u _ => sq_nonneg (rTilde u)) (Finset.mem_univ v))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    obtain ⟨v, _⟩ := hr_norm
    exact Nat.cast_pos.mpr (Nat.zero_lt_of_lt v.isLt)
  -- Lower bound 1 / √Λ_max ≤ energyNorm M ΔStar
  have hΔStar_lo : 1 / Real.sqrt Λ_max ≤ energyNorm M ΔStar := by
    have hsq := energySq_inv_mulVec_ge hM hΛ_pos hΛ_hi rTilde
    have h1 : 1 / Λ_max ≤ energySq M ΔStar :=
      (div_le_div_of_nonneg_right hrTilde_ge (le_of_lt hΛ_pos)).trans hsq
    calc
      1 / Real.sqrt Λ_max = Real.sqrt (1 / Λ_max) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      _ ≤ Real.sqrt (energySq M ΔStar) := Real.sqrt_le_sqrt h1
  -- Upper bound energyNorm M (ΔGrid - ΔStar) ≤ (1 / 100) / √Λ_max
  have hgrid_err : energyNorm M (ΔGrid - ΔStar) ≤ (1 / 100 : ℝ) * energyNorm M ΔStar := by
    have hdiff_eq : ΔGrid - ΔStar = M⁻¹ *ᵥ (r_grid - rTilde) := by
      simp only [ΔGrid, ΔStar, Matrix.mulVec_sub]
    have hl2 : l2Sq (r_grid - rTilde) ≤
        (n : ℝ) * (1 / (100 * Real.sqrt ((n : ℝ) * Λ_max / g_min))) ^ 2 := by
      unfold l2Sq
      calc
        ∑ v : Fin n, ((r_grid - rTilde) v) ^ 2
            ≤ ∑ _v : Fin n, (1 / (100 * Real.sqrt ((n : ℝ) * Λ_max / g_min))) ^ 2 := by
              apply Finset.sum_le_sum
              intro v _
              have hv := hr_grid v
              have hveq : (r_grid - rTilde) v = r_grid v - (b - M *ᵥ z) v / S_r := by
                simp [rTilde, div_eq_inv_mul]
              rw [hveq, ← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (r_grid v - (b - M *ᵥ z) v / S_r)]) hv
        _ = (n : ℝ) * (1 / (100 * Real.sqrt ((n : ℝ) * Λ_max / g_min))) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hsq_le : energySq M (ΔGrid - ΔStar) ≤ (1 / (100 * Real.sqrt Λ_max)) ^ 2 := by
      rw [hdiff_eq]
      have h1 := energySq_inv_mulVec_le hM hg_pos hg_lo (r_grid - rTilde)
      have h2 : l2Sq (r_grid - rTilde) / g_min ≤
          ((n : ℝ) * (1 / (100 * Real.sqrt ((n : ℝ) * Λ_max / g_min))) ^ 2) / g_min :=
        div_le_div_of_nonneg_right hl2 (le_of_lt hg_pos)
      have h3 : ((n : ℝ) * (1 / (100 * Real.sqrt ((n : ℝ) * Λ_max / g_min))) ^ 2) / g_min =
          (1 / (100 * Real.sqrt Λ_max)) ^ 2 := by
        have hpos_arg : 0 < (n : ℝ) * Λ_max / g_min := by positivity
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hpos_arg),
          div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hΛ_pos)]
        field_simp [ne_of_gt hg_pos, ne_of_gt hΛ_pos, ne_of_gt hn_pos]
      exact h1.trans (h2.trans_eq h3)
    have hnorm_le : energyNorm M (ΔGrid - ΔStar) ≤ 1 / (100 * Real.sqrt Λ_max) := by
      calc
        energyNorm M (ΔGrid - ΔStar) = Real.sqrt (energySq M (ΔGrid - ΔStar)) := rfl
        _ ≤ Real.sqrt ((1 / (100 * Real.sqrt Λ_max)) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = 1 / (100 * Real.sqrt Λ_max) := Real.sqrt_sq (by positivity)
    have hrew : 1 / (100 * Real.sqrt Λ_max) = (1 / 100 : ℝ) * (1 / Real.sqrt Λ_max) := by ring
    linarith
  -- Triangle inequality on pTilde - ΔStar
  have htri1 : energyNorm M (pTilde - ΔStar) ≤
      energyNorm M (pTilde - ΔGrid) + energyNorm M (ΔGrid - ΔStar) :=
    energyNorm_sub_le hM.posSemidef pTilde ΔGrid ΔStar
  have htri2 : energyNorm M ΔGrid ≤ energyNorm M ΔStar + energyNorm M (ΔGrid - ΔStar) := by
    have heq : ΔGrid = ΔStar + (ΔGrid - ΔStar) := by abel
    nth_rw 1 [heq]
    exact energyNorm_add_le hM.posSemidef ΔStar (ΔGrid - ΔStar)
  have hpTilde_err : energyNorm M (pTilde - ΔStar) ≤ (3 / 5 : ℝ) * energyNorm M ΔStar := by
    linarith [energyNorm_nonneg M ΔStar]
  -- Rescale by S_r
  have hscaled : energyNorm M ((z + S_r • pTilde) - zStar) ≤
      (3 / 5 : ℝ) * energyNorm M (z - zStar) := by
    have heq1 : (z + S_r • pTilde) - zStar = S_r • (pTilde - ΔStar) := by
      rw [hΔStar_eq, smul_sub, smul_smul, mul_one_div_cancel (ne_of_gt hS), one_smul]
      abel
    have hnorm_Δ : S_r * energyNorm M ΔStar = energyNorm M (z - zStar) := by
      rw [hΔStar_eq, energyNorm_smul, abs_of_pos (one_div_pos.mpr hS),
        ← mul_assoc, mul_one_div_cancel (ne_of_gt hS), one_mul, energyNorm_sub_comm]
    rw [heq1, energyNorm_smul, abs_of_pos hS]
    have hmul := mul_le_mul_of_nonneg_left hpTilde_err (le_of_lt hS)
    linarith
  have hfinal := energyNorm_sub_le hM.posSemidef z_next (z + S_r • pTilde) zStar
  linarith

/-- Geometric error bound after `T` steps of iterative refinement:
`‖z^(T) - z*‖_M ≤ (3/5)^T * ‖z^(0) - z*‖_M + (5/2) * δ_round`. -/
theorem sdd_refinement_geometric {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {z : ℕ → Fin n → ℝ} {zStar : Fin n → ℝ} {δ_round : ℝ}
    (hδ_nn : 0 ≤ δ_round)
    (hstep : ∀ t : ℕ,
      energyNorm M (z (t + 1) - zStar) ≤
        (3 / 5 : ℝ) * energyNorm M (z t - zStar) + δ_round) :
    ∀ T : ℕ,
      energyNorm M (z T - zStar) ≤
        (3 / 5 : ℝ) ^ T * energyNorm M (z 0 - zStar) + (5 / 2 : ℝ) * δ_round := by
  intro T
  induction T with
  | zero =>
    simp only [pow_zero, one_mul]
    linarith
  | succ t ih =>
    have hs := hstep t
    rw [pow_succ']
    linarith

/-- **Multi-Step Geometric Convergence (`sdd_refinement_converges`)**:
If every step contracts by `‖z^(t+1) - z*‖_M ≤ (3/5) ‖z^(t) - z*‖_M + δ_round` with
`0 ≤ δ_round ≤ δ_vec / 5`, then after `T` steps with
`(T : ℝ) ≥ 2 * Real.log (2 * ‖z^(0) - z*‖_M / δ_vec)` (or `‖z^(0) - z*‖_M = 0`),
we have `‖z^(T) - z*‖_M ≤ δ_vec`. -/
theorem sdd_refinement_converges {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {z : ℕ → Fin n → ℝ} {zStar : Fin n → ℝ} {δ_round δ_vec : ℝ}
    (hδ_nn : 0 ≤ δ_round) (hδ_pos : 0 < δ_vec)
    (hδ_le : δ_round ≤ δ_vec / 5)
    (hstep : ∀ t : ℕ,
      energyNorm M (z (t + 1) - zStar) ≤
        (3 / 5 : ℝ) * energyNorm M (z t - zStar) + δ_round)
    {T : ℕ}
    (hT : energyNorm M (z 0 - zStar) = 0 ∨
      2 * Real.log (2 * energyNorm M (z 0 - zStar) / δ_vec) ≤ (T : ℝ)) :
    energyNorm M (z T - zStar) ≤ δ_vec := by
  have hbase := sdd_refinement_geometric hδ_nn hstep T
  rcases hT with hE0 | hlog
  · rw [hE0, mul_zero, zero_add] at hbase
    linarith
  · -- Show 3 / 5 ≤ exp (-1 / 2) using Real.exp_one_lt_d9
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 5 / 3 := by
      have h1 : Real.exp 1 < 25 / 9 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]
        norm_num
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      nlinarith
    have h35 : (3 / 5 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hpos]
      simpa using hexp_half
    have hpow : (3 / 5 : ℝ) ^ T ≤ Real.exp (-(T : ℝ) / 2) := by
      calc
        (3 / 5 : ℝ) ^ T ≤ (Real.exp (-(1 / 2 : ℝ))) ^ T :=
          pow_le_pow_left₀ (by norm_num) h35 T
        _ = Real.exp ((T : ℝ) * (-(1 / 2 : ℝ))) := (Real.exp_nat_mul _ T).symm
        _ = Real.exp (-(T : ℝ) / 2) := by ring_nf
    set E₀ : ℝ := energyNorm M (z 0 - zStar)
    by_cases hE0 : E₀ = 0
    · rw [hE0, mul_zero, zero_add] at hbase
      linarith
    · have hE0_pos : 0 < E₀ := lt_of_le_of_ne (energyNorm_nonneg M _) (Ne.symm hE0)
      have harg_pos : 0 < 2 * E₀ / δ_vec := by positivity
      have hexp_le : Real.exp (-(T : ℝ) / 2) ≤ δ_vec / (2 * E₀) := by
        calc
          Real.exp (-(T : ℝ) / 2) ≤ Real.exp (-Real.log (2 * E₀ / δ_vec)) := by
            apply Real.exp_le_exp.mpr
            linarith
          _ = (Real.exp (Real.log (2 * E₀ / δ_vec)))⁻¹ := Real.exp_neg _
          _ = (2 * E₀ / δ_vec)⁻¹ := by rw [Real.exp_log harg_pos]
          _ = δ_vec / (2 * E₀) := inv_div _ _
      have hterm1 : (3 / 5 : ℝ) ^ T * E₀ ≤ δ_vec / 2 := by
        calc
          (3 / 5 : ℝ) ^ T * E₀ ≤ Real.exp (-(T : ℝ) / 2) * E₀ :=
            mul_le_mul_of_nonneg_right hpow (le_of_lt hE0_pos)
          _ ≤ (δ_vec / (2 * E₀)) * E₀ :=
            mul_le_mul_of_nonneg_right hexp_le (le_of_lt hE0_pos)
          _ = δ_vec / 2 := by field_simp [ne_of_gt hE0_pos]
      linarith

end Formalgo.Algorithms.DirectedSpectralCuts.Math
