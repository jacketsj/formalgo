import SdpBounds.Proofs.FiniteMinimax
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Gram matrices supplied by concrete vector assignments

This file is purely finite-dimensional.  It records, with all normalizations
visible, how a centered family of vectors becomes an element of the compact
Gram set used by the minimax argument.
-/

open scoped BigOperators RealInnerProductSpace

namespace SdpBounds
namespace GramWitness

open Multigraph
open FiniteMinimax

variable {G : Multigraph}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gramOf (f : G.Vertex → E) : GramMatrix G :=
  Matrix.gram ℝ f

@[simp] theorem gramOf_apply (f : G.Vertex → E) (i j : G.Vertex) :
    gramOf f i j = inner ℝ (f i) (f j) := rfl

theorem gramOf_posSemidef (f : G.Vertex → E) :
    (gramOf f).PosSemidef :=
  Matrix.posSemidef_gram ℝ f

theorem gramOf_centered (f : G.Vertex → E)
    (hcenter : ∑ v, f v = 0) :
    IsCentered G (gramOf f) := by
  intro i
  simp only [gramOf_apply, ← inner_sum, hcenter, inner_zero_right]

theorem gramTrace_gramOf (f : G.Vertex → E) :
    gramTrace G (gramOf f) = ∑ v, normSq (f v) := by
  simp only [gramTrace, gramOf_apply, normSq, real_inner_self_eq_norm_sq]

theorem edgeForm_gramOf (f : G.Vertex → E) (e : G.Edge) :
    edgeForm G (gramOf f) e =
      normSq (f (G.source e) - f (G.target e)) := by
  simp only [edgeForm, gramOf_apply, normSq, norm_sub_sq_real,
    real_inner_self_eq_norm_sq]
  ring

theorem payoff_gramOf (f : G.Vertex → E) (a : G.EdgeWeight) :
    payoff G (gramOf f) a = G.weightedEnergy a f := by
  simp only [payoff, Multigraph.weightedEnergy, edgeForm_gramOf]

theorem normSq_le_one_of_sum_eq_one (f : G.Vertex → E)
    (htrace : ∑ v, normSq (f v) = 1) (v : G.Vertex) :
    normSq (f v) ≤ 1 := by
  calc
    normSq (f v) ≤
        normSq (f v) + ∑ w ∈ (Finset.univ.erase v), normSq (f w) := by
      apply le_add_of_nonneg_right
      exact Finset.sum_nonneg fun w _ => sq_nonneg ‖f w‖
    _ = ∑ w, normSq (f w) := by
      rw [add_comm]
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    _ = 1 := htrace

theorem abs_gramOf_le_one (f : G.Vertex → E)
    (htrace : ∑ v, normSq (f v) = 1) (i j : G.Vertex) :
    |gramOf f i j| ≤ 1 := by
  have hiSq := normSq_le_one_of_sum_eq_one f htrace i
  have hjSq := normSq_le_one_of_sum_eq_one f htrace j
  have hi : ‖f i‖ ≤ 1 := by
    dsimp only [normSq] at hiSq
    nlinarith [norm_nonneg (f i)]
  have hj : ‖f j‖ ≤ 1 := by
    dsimp only [normSq] at hjSq
    nlinarith [norm_nonneg (f j)]
  refine (abs_real_inner_le_norm (f i) (f j)).trans ?_
  nlinarith [norm_nonneg (f i), norm_nonneg (f j)]

/-- A centered, trace-one, pointwise capped vector family gives exactly the
compact Gram witness used by `FiniteMinimax.exists_uniform_gram`. -/
theorem gramOf_mem_GramSet
    (ξ : ℝ) (f : G.Vertex → E)
    (hcenter : ∑ v, f v = 0)
    (htrace : ∑ v, normSq (f v) = 1)
    (hcap : ∀ v, normSq (f v) ≤ ξ / Fintype.card G.Vertex) :
    gramOf f ∈ GramSet G ξ := by
  exact ⟨gramOf_posSemidef f, gramOf_centered f hcenter,
    gramTrace_gramOf f |>.trans htrace, by
      simpa only [gramOf_apply, normSq, real_inner_self_eq_norm_sq] using hcap,
    abs_gramOf_le_one f htrace⟩

end GramWitness
end SdpBounds
