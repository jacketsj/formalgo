import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith

/-! Quadratic forms and determinant identities for real rank-one perturbations. -/

namespace Engine.RankOne

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The quadratic form of an outer product factors into two dot products. -/
theorem dotProduct_vecMulVec_mulVec (x u v : ι → ℝ) :
    x ⬝ᵥ (vecMulVec u v *ᵥ x) = (x ⬝ᵥ u) * (v ⬝ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul]

theorem dotProduct_outer (x a : ι → ℝ) :
    x ⬝ᵥ (vecMulVec a a *ᵥ x) = (x ⬝ᵥ a)^2 := by
  rw [dotProduct_vecMulVec_mulVec, dotProduct_comm a x, pow_two]

/-- Cauchy-Schwarz for the bilinear form induced by a real positive semidefinite matrix. -/
theorem sq_dotProduct_mulVec_le {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (x a : ι → ℝ) :
    (x ⬝ᵥ (D *ᵥ a))^2 ≤ (x ⬝ᵥ (D *ᵥ x)) * (a ⬝ᵥ (D *ᵥ a)) := by
  have hs : Dᵀ = D := by
    ext i j
    simpa using hD.isHermitian.apply i j
  have hc : a ⬝ᵥ (D *ᵥ x) = x ⬝ᵥ (D *ᵥ a) := by
    simpa only [hs] using dotProduct_transpose_mulVec D a x
  have hp (t : ℝ) :
      0 ≤ (a ⬝ᵥ (D *ᵥ a)) * (t*t) +
        (2 * (x ⬝ᵥ (D *ᵥ a))) * t + (x ⬝ᵥ (D *ᵥ x)) := by
    have hh : 0 ≤ (x + t • a) ⬝ᵥ (D *ᵥ (x + t • a)) := by
      simpa using hD.dotProduct_mulVec_nonneg (x + t • a)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hc] at hh
    nlinarith
  have hd := discrim_le_zero hp
  unfold discrim at hd
  nlinarith

/-- A nonnegative multiple of a symmetric outer product is positive semidefinite. -/
theorem posSemidef_smul_outer (u : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (c • vecMulVec u u).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · apply IsHermitian.ext
    intro i j
    simp only [star_trivial, smul_apply, vecMulVec_apply, smul_eq_mul]
    rw [mul_comm (u j) (u i)]
  · simp only [star_trivial, smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_outer]
    exact mul_nonneg hc (sq_nonneg _)

/-- A sufficiently small nonnegative downdate preserves positive definiteness. -/
theorem posDef_sub {D : Matrix ι ι ℝ} (hD : D.PosDef) (a : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hsmall : c * (a ⬝ᵥ (D *ᵥ a)) < 1) :
    (D - c • vecMulVec (D *ᵥ a) (D *ᵥ a)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (hD.isHermitian.sub (posSemidef_smul_outer (D *ᵥ a) hc).isHermitian) fun x hx => ?_
  have hp : 0 < x ⬝ᵥ (D *ᵥ x) := by simpa using hD.dotProduct_mulVec_pos hx
  have hs := mul_le_mul_of_nonneg_left (sq_dotProduct_mulVec_le hD.posSemidef x a) hc
  have ht := mul_pos hp (sub_pos.mpr hsmall)
  simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_outer]
  nlinarith

/-- A nonnegative rank-one update preserves positive definiteness. -/
theorem posDef_add {D : Matrix ι ι ℝ} (hD : D.PosDef) (u : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) : (D + c • vecMulVec u u).PosDef := by
  exact hD.add_posSemidef (posSemidef_smul_outer u hc)

variable [DecidableEq ι]

/-- The determinant of the identity plus an outer product. -/
theorem det_one_add_outer (u v : ι → ℝ) :
    (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]

/-- Determinant identity for a scaled update in the direction of `D *ᵥ a`. -/
theorem det_add (D : Matrix ι ι ℝ) (a : ι → ℝ) (c : ℝ) :
    (D + c • vecMulVec (D *ᵥ a) (D *ᵥ a)).det =
      D.det * (1 + c * (a ⬝ᵥ (D *ᵥ a))) := by
  have he : D + c • vecMulVec (D *ᵥ a) (D *ᵥ a) =
      D * (1 + vecMulVec (c • a) (D *ᵥ a)) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, mulVec_smul, smul_vecMulVec]
  rw [he, det_mul, det_one_add_outer, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (D *ᵥ a) a]

/-- Determinant identity for a scaled downdate. -/
theorem det_sub (D : Matrix ι ι ℝ) (a : ι → ℝ) (c : ℝ) :
    (D - c • vecMulVec (D *ᵥ a) (D *ᵥ a)).det =
      D.det * (1 - c * (a ⬝ᵥ (D *ᵥ a))) := by
  simpa [neg_smul, neg_mul, sub_eq_add_neg] using det_add D a (-c)

/-- Determinant ratio of a scaled downdate. -/
theorem det_sub_div {D : Matrix ι ι ℝ} (hD : D.PosDef) (a : ι → ℝ) (c : ℝ) :
    (D - c • vecMulVec (D *ᵥ a) (D *ᵥ a)).det / D.det =
      1 - c * (a ⬝ᵥ (D *ᵥ a)) := by
  rw [det_sub, mul_comm, mul_div_cancel_right₀ _ ((isUnit_iff_isUnit_det D).mp hD.isUnit).ne_zero]

/-- Determinant ratio of a scaled update. -/
theorem det_add_div {D : Matrix ι ι ℝ} (hD : D.PosDef) (a : ι → ℝ) (c : ℝ) :
    (D + c • vecMulVec (D *ᵥ a) (D *ᵥ a)).det / D.det =
      1 + c * (a ⬝ᵥ (D *ᵥ a)) := by
  rw [det_add, mul_comm, mul_div_cancel_right₀ _ ((isUnit_iff_isUnit_det D).mp hD.isUnit).ne_zero]

end Engine.RankOne
