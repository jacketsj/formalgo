import SdpBounds.Proofs.GramWitness
import SdpBounds.Proofs.SdpBasic
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Realizing a feasible Gram matrix in the prescribed Euclidean target

The minimax theorem returns a positive-semidefinite matrix.  This file factors
that matrix as `BᵀB`, uses the columns of `B` as vectors, and transports their
coordinates along the canonical equivalence with `Fin |V|`.
-/

open scoped BigOperators MatrixOrder RealInnerProductSpace

namespace SdpBounds
namespace GramFactor

open Multigraph
open FiniteMinimax
open Matrix

variable {G : Multigraph}

noncomputable def factorMatrix (X : GramMatrix G) (hX : X.PosSemidef) :
    GramMatrix G :=
  Classical.choose (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg)

theorem factorMatrix_spec (X : GramMatrix G) (hX : X.PosSemidef) :
    X = (factorMatrix X hX)ᴴ * factorMatrix X hX :=
  Classical.choose_spec
    (CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg)

noncomputable def assignmentOfGram (X : GramMatrix G) (hX : X.PosSemidef) :
    G.Assignment :=
  fun v => WithLp.toLp 2 fun k : Fin (Fintype.card G.Vertex) =>
    factorMatrix X hX ((Fintype.equivFin G.Vertex).symm k) v

theorem inner_assignmentOfGram
    (X : GramMatrix G) (hX : X.PosSemidef) (i j : G.Vertex) :
    inner ℝ (assignmentOfGram X hX i) (assignmentOfGram X hX j) = X i j := by
  classical
  let B := factorMatrix X hX
  let e := Fintype.equivFin G.Vertex
  have hsum :
      (∑ k : Fin (Fintype.card G.Vertex),
          B (e.symm k) i * B (e.symm k) j) =
        ∑ v : G.Vertex, B v i * B v j := by
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hXij :=
    congrFun (congrFun (factorMatrix_spec X hX) i) j
  rw [hXij]
  simp only [assignmentOfGram, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, B, e, Matrix.mul_apply, Matrix.conjTranspose_apply,
    starRingEnd_apply, star_id_of_comm]
  simpa only [mul_comm, B, e] using hsum

theorem normSq_assignmentOfGram
    (X : GramMatrix G) (hX : X.PosSemidef) (v : G.Vertex) :
    normSq (assignmentOfGram X hX v) = X v v := by
  rw [normSq, ← real_inner_self_eq_norm_sq, inner_assignmentOfGram]

theorem sum_assignmentOfGram_eq_zero
    (X : GramMatrix G) (hX : X.PosSemidef)
    (hcenter : IsCentered G X) :
    ∑ v, assignmentOfGram X hX v = 0 := by
  classical
  apply PiLp.ext
  intro k
  simp only [WithLp.ofLp_sum, Finset.sum_apply, assignmentOfGram,
    PiLp.toLp_apply, PiLp.zero_apply]
  let B := factorMatrix X hX
  let u : G.Vertex → ℝ := fun _ => 1
  have hXu : X *ᵥ u = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, u, mul_one, Pi.zero_apply]
    exact hcenter i
  have hBu : B *ᵥ u = 0 := by
    have hquad :
        star u ⬝ᵥ ((Bᴴ * B) *ᵥ u) = 0 := by
      rw [← factorMatrix_spec X hX, hXu, dotProduct_zero]
    simpa only [← Matrix.mulVec_mulVec,
      dotProduct_mulVec _ _ (B *ᵥ u), star_eq_conjTranspose,
      vecMul_conjTranspose, star_star, dotProduct_star_self_eq_zero] using hquad
  have hk := congr_fun hBu ((Fintype.equivFin G.Vertex).symm k)
  simpa only [Matrix.mulVec, dotProduct, u, mul_one, Pi.zero_apply, B] using hk

theorem edgeForm_assignmentOfGram
    (X : GramMatrix G) (hX : X.PosSemidef) (e : G.Edge) :
    normSq
        (assignmentOfGram X hX (G.source e) -
          assignmentOfGram X hX (G.target e)) =
      edgeForm G X e := by
  rw [normSq, norm_sub_sq_real]
  change
    normSq (assignmentOfGram X hX (G.source e)) -
        2 * inner ℝ (assignmentOfGram X hX (G.source e))
          (assignmentOfGram X hX (G.target e)) +
      normSq (assignmentOfGram X hX (G.target e)) =
        edgeForm G X e
  rw [normSq_assignmentOfGram, normSq_assignmentOfGram,
    inner_assignmentOfGram]
  unfold edgeForm
  ring

end GramFactor
end SdpBounds
