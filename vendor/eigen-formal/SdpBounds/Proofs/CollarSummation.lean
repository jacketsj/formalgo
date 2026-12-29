import SdpBounds.Proofs.RibbonBlueprint

/-!
# Exact summation of the vertex-square collar estimates

This file performs the finite bookkeeping behind equation (7) of the paper.
There are two collars for every edge, one for each dart.  The collars incident
with a fixed vertex are disjoint subsets of that vertex's square, so their
variance energies sum to at most the square variance energy.  The square
Poincaré estimate contributes a factor `2`, and the collar of length `1/4`
contributes a factor `4`; hence the global constant is exactly `8`.

All geometric and analytic content is exposed as local inequalities.  The
results below prove that those inequalities regroup into the edge expression
used by `SquareBandSummation`, with no multiplicity assumption.
-/

open scoped BigOperators

namespace SdpBounds
namespace CollarSummation

open Multigraph

variable {G : Multigraph}
variable {E : Type*} [NormedAddCommGroup E]

/-- Reversing a difference does not change its squared norm. -/
theorem normSq_sub_comm (x y : E) :
    normSq (x - y) = normSq (y - x) := by
  unfold normSq
  rw [show x - y = -(y - x) by abel, norm_neg]

/-- A finite sum over darts can be regrouped by their unique incident
vertex. -/
theorem sum_darts_eq_sum_at_vertex (f : G.Dart → ℝ) :
    (∑ d, f d) =
      ∑ v, ∑ d : {d : G.Dart // G.dartVertex d = v}, f d := by
  classical
  symm
  calc
    (∑ v, ∑ d : {d : G.Dart // G.dartVertex d = v}, f d) =
        ∑ v, ∑ d with G.dartVertex d = v, f d := by
      apply Finset.sum_congr rfl
      intro v _
      symm
      apply Finset.sum_subtype
      intro d
      simp
    _ = ∑ d, ∑ v with G.dartVertex d = v, f d := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = ∑ d, f d := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_filter]
      rw [Finset.sum_eq_single (G.dartVertex d)]
      · simp
      · intro v _ hv
        simp [Ne.symm hv]
      · simp

/-- The sum of the two endpoint terms of every edge is exactly the sum of
the corresponding dart terms. -/
theorem sum_edge_endpoint_terms_eq_sum_darts
    (w : G.EdgeWeight) (m : G.Vertex → E) (q : G.Dart → E) :
    (∑ e, w e *
        (normSq (m (G.source e) - q (e, false)) +
         normSq (q (e, true) - m (G.target e)))) =
      ∑ d : G.Dart,
        w d.1 * normSq (m (G.dartVertex d) - q d) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  change
    w e *
        (normSq (m (G.source e) - q (e, false)) +
         normSq (q (e, true) - m (G.target e))) =
      w e * normSq (m (G.target e) - q (e, true)) +
        w e * normSq (m (G.source e) - q (e, false))
  rw [normSq_sub_comm (q (e, true)) (m (G.target e))]
  ring

/-- Summing local collar inequalities over all darts and using disjointness
inside each vertex square gives the global square--collar estimate.  The
three hypotheses after `collarVariance` are, respectively:

* the length-`1/4` collar estimate (factor `4`);
* disjointness of the collars inside each vertex square;
* the square Poincaré estimate (factor `2`).
-/
theorem squareCollar_le_eight
    (w : G.EdgeWeight) (m : G.Vertex → E) (q : G.Dart → E)
    (collarVariance : G.Dart → ℝ)
    (squareVariance squareEnergy : G.Vertex → ℝ)
    (surfaceEnergy : ℝ)
    (hcollar : ∀ d,
      w d.1 * normSq (m (G.dartVertex d) - q d) ≤
        4 * collarVariance d)
    (hdisjoint : ∀ v,
      (∑ d : {d : G.Dart // G.dartVertex d = v},
        collarVariance d) ≤ squareVariance v)
    (hsquare : ∀ v, squareVariance v ≤ 2 * squareEnergy v)
    (henergy : (∑ v, squareEnergy v) ≤ surfaceEnergy) :
    (∑ e, w e *
        (normSq (m (G.source e) - q (e, false)) +
         normSq (q (e, true) - m (G.target e)))) ≤
      8 * surfaceEnergy := by
  rw [sum_edge_endpoint_terms_eq_sum_darts w m q]
  calc
    (∑ d : G.Dart,
        w d.1 * normSq (m (G.dartVertex d) - q d))
        ≤ ∑ d : G.Dart, 4 * collarVariance d :=
      Finset.sum_le_sum fun d _ => hcollar d
    _ = 4 * ∑ v,
        ∑ d : {d : G.Dart // G.dartVertex d = v},
          collarVariance d := by
      rw [← Finset.mul_sum, ← sum_darts_eq_sum_at_vertex collarVariance]
    _ ≤ 4 * ∑ v, squareVariance v := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun v _ => hdisjoint v
    _ ≤ 4 * ∑ v, 2 * squareEnergy v := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun v _ => hsquare v
    _ = 8 * ∑ v, squareEnergy v := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ 8 * surfaceEnergy :=
      mul_le_mul_of_nonneg_left henergy (by norm_num)

end CollarSummation
end SdpBounds
