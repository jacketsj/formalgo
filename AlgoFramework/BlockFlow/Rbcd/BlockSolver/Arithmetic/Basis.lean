import BlockFlow.Rbcd.BlockSolver.Domain
import BlockFlow.Rbcd.Ellipsoid.Solver.DenseBridge

/-! # Local coordinate layout

Reindex the ordinary Euclidean basis by the local finite axis
set. The axis equivalence and its inverse can be supplied as
precomputed local indices to all arithmetic callbacks. -/
namespace BlockFlow.Rbcd.BlockSolver
open Ellipsoid.Solver.Dense

variable (S : SaddleSystem) (i : Fin S.q)

abbrev dim := Fintype.card (Axis S i)

noncomputable def axisIndex : Axis S i ≃ Fin (dim S i) := Fintype.equivFin _

noncomputable def basis : OrthonormalBasis (Fin (dim S i)) ℝ (Space S i) :=
  (EuclideanSpace.basisFun (Axis S i) ℝ).reindex (axisIndex S i)

theorem basis_coordinates (x : Space S i) (j : Fin (dim S i)) :
    coordinates (basis S i) x j=x ((axisIndex S i).symm j) := by
  unfold coordinates basis
  rw [OrthonormalBasis.repr_reindex,EuclideanSpace.basisFun_repr]

theorem basis_at_axis (x : Space S i) (a : Axis S i) :
    coordinates (basis S i) x (axisIndex S i a)=x a := by
  rw [basis_coordinates,Equiv.symm_apply_apply]

theorem dim_eq : dim S i=2+S.blockDim i := by
  have hn : Module.finrank ℝ (Space S i)=dim S i := by simpa using Module.finrank_eq_card_basis (basis S i).toBasis
  exact hn.symm.trans (dimension S i)

theorem dim_ge_two : 2≤dim S i := by rw [dim_eq]; omega

end BlockFlow.Rbcd.BlockSolver
