import BlockFlow.Rbcd.Ellipsoid.Affine
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A strictly positive symmetric grid shape has a real factor
for the geometric proof. Execution stores only the grid matrix. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
open Matrix
open scoped MatrixOrder RealInnerProductSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem factor {r : ℝ} (hr : 0 < r) (P : Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ i j, P i j = P j i)
    (hp : ∀ x : Fin n → ℝ, r^2 * (∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * P i j * x j) :
    ∃ Q Qt : E →ₗ[ℝ] E, Transpose Q Qt ∧ Function.Surjective Q ∧ Function.Surjective Qt ∧
      ∀ x : E, ‖Qt x‖^2 = ∑ i, ∑ j, x i * P i j * x j := by
  have quad (x : Fin n → ℝ) : star x ⬝ᵥ P *ᵥ x = ∑ i, ∑ j, x i * P i j * x j := by
    simp only [star_trivial,dotProduct,mulVec,Finset.mul_sum,mul_assoc]
  have hP : P.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
    · ext i j
      simp [conjTranspose_apply,hs j i]
    · rw [quad]
      exact le_trans (by positivity) (hp x)
  let B := CFC.sqrt P
  have hb : Bᴴ = B := (CFC.sqrt_nonneg P).posSemidef.isHermitian
  have hsq : Bᴴ * B = P := by rw [hb,← sq]; exact CFC.sq_sqrt P
  let Q := B.toEuclideanLin
  have ht : Transpose Q Q := by
    intro x y
    have he : LinearMap.adjoint Q = Q := by
      unfold Q
      rw [← toEuclideanLin_conjTranspose_eq_adjoint,hb]
    simpa only [he] using LinearMap.adjoint_inner_left Q y x
  have hq (x : E) : ‖Q x‖^2 = ∑ i, ∑ j, x i * P i j * x j := by
    rw [← quad x.ofLp,← hsq,← mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose,star_star,
      ← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rfl
  have hin : Function.Injective Q := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have he := hp x.ofLp
    rw [← hq x,hx,norm_zero,zero_pow (by decide : 2≠0)] at he
    have h : ‖x‖^2 ≤ 0 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs] using nonpos_of_mul_nonpos_right he (by positivity : 0 < r^2)
    exact norm_eq_zero.mp (by nlinarith)
  have hsur := (LinearMap.injective_iff_surjective).mp hin
  exact ⟨Q,Q,ht,hsur,hsur,hq⟩

end BlockFlow.Rbcd.Ellipsoid.Solver.Regrid
