import BlockFlow.Rbcd.Ellipsoid.Shape
import BlockFlow.Rbcd.Ellipsoid.Volume
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

/-! Determinant of the central-cut factor. An orthonormal basis
extending the cut normal diagonalizes the stretch. Thus the scalar
volume factor is the actual determinant, and composition with the
original ellipsoid factor multiplies its absolute determinant. -/
namespace BlockFlow.Rbcd.Ellipsoid
open scoped RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Sketch: The chosen normal basis vector has the parallel radius;
-- all other orthonormal basis vectors have the perpendicular one.
theorem stretch_on_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (d : ℝ) (i j : ι) :
    stretch d (b i) (b j) = (if j = i then parallel d else perpendicular d) • b j := by
  by_cases h : j = i
  · subst j
    rw [stretch_apply, transverse_apply, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one]
    simp
  · rw [stretch_apply, transverse_apply, b.orthonormal.inner_eq_zero (Ne.symm h)]
    simp [h]

-- Sketch: In this basis the operator is exactly diagonal, with
-- one parallel entry and n−1 perpendicular entries.
theorem stretch_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (d : ℝ) (i : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis (stretch d (b i)) =
      Matrix.diagonal (fun j => if j = i then parallel d else perpendicular d) := by
  ext j k
  rw [LinearMap.toMatrix_apply]
  change b.toBasis.repr (stretch d (b i) (b k)) j = _
  rw [stretch_on_basis b d i k, map_smul]
  change ((if k = i then parallel d else perpendicular d) • b.toBasis.repr (b.toBasis k)) j = _
  rw [Module.Basis.repr_self]
  by_cases h : j = k
  · subst k
    by_cases hj : j = i <;> simp [hj]
  · by_cases hk : k = i
    · subst k
      simp [h]
    · simp [hk, h]

-- Sketch: Take the product of diagonal elements and remove the
-- one normal index. Every remaining factor is the same.
theorem det_stretch_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (d : ℝ) (i : ι) :
    LinearMap.det (stretch d (b i)) = parallel d * perpendicular d ^ (Fintype.card ι-1) := by
  classical
  rw [← LinearMap.det_toMatrix b.toBasis, stretch_matrix, Matrix.det_diagonal]
  let f := fun j : ι => if j = i then parallel d else perpendicular d
  change (∏ j, f j) = _
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)]
  have h : ∏ j ∈ (Finset.univ.erase i), f j = perpendicular d ^ (Fintype.card ι-1) := by
    calc
      _ = ∏ _j ∈ (Finset.univ.erase i), perpendicular d := by
        apply Finset.prod_congr rfl
        intro j hj
        exact if_neg (Finset.mem_erase.mp hj).1
      _ = _ := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  rw [h]
  simp [f, mul_comm]

-- Sketch: Extend the singleton unit normal to an orthonormal
-- basis of the finite-dimensional space, then apply the exact
-- diagonal determinant formula in that basis.
theorem det_stretch [FiniteDimensional ℝ E] (d : ℝ) {u : E} (hu : ‖u‖ = 1) :
    LinearMap.det (stretch d u) = parallel d * perpendicular d ^ (Module.finrank ℝ E - 1) := by
  classical
  let v : Set E := {u}
  have hv : Orthonormal ℝ ((↑) : v → E) := by
    constructor
    · intro x
      have hx : (x:E) = u := x.property
      simpa [hx] using hu
    · intro x y hxy
      exfalso
      apply hxy
      apply Subtype.ext
      exact (show (x:E) = u from x.property).trans (show (y:E) = u from y.property).symm
  obtain ⟨s, b, hs, hb⟩ := hv.exists_orthonormalBasis_extension
  let i : s := ⟨u, hs (by simp [v])⟩
  have hi : b i = u := congrFun hb i
  have hdim := Module.finrank_eq_card_basis b.toBasis
  rw [hdim, ← hi]
  exact det_stretch_basis b d i

-- Sketch: In the actual dimension, the determinant is exactly
-- the volume factor bounded by the logarithmic estimate.
theorem determinant_progress [FiniteDimensional ℝ E] {u : E} (hu : ‖u‖ = 1)
    (h : 2 ≤ Module.finrank ℝ E) :
    LinearMap.det (stretch (Module.finrank ℝ E) u) ≤
      Real.exp (-1 / (2 * ((Module.finrank ℝ E:ℝ) + 1))) := by
  rw [det_stretch _ hu]
  exact volume_progress h

-- Sketch: Determinants multiply under composition with the old
-- factor. Positivity of the two stretch radii allows the absolute
-- determinant comparison even for an arbitrary original factor.
theorem factor_progress [FiniteDimensional ℝ E] (Q : E →ₗ[ℝ] E)
    {u : E} (hu : ‖u‖ = 1) (h : 2 ≤ Module.finrank ℝ E) :
    |LinearMap.det (newFactor (Module.finrank ℝ E) Q u)| ≤
      Real.exp (-1 / (2 * ((Module.finrank ℝ E:ℝ) + 1))) * |LinearMap.det Q| := by
  have hd : 2 ≤ (Module.finrank ℝ E:ℝ) := by exact_mod_cast h
  have hp : 0 ≤ LinearMap.det (stretch (Module.finrank ℝ E) u) := by
    rw [det_stretch _ hu]
    unfold parallel perpendicular
    positivity
  rw [newFactor, LinearMap.det_comp, abs_mul, abs_of_nonneg hp]
  rw [mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (determinant_progress hu h) (abs_nonneg _)

end BlockFlow.Rbcd.Ellipsoid
